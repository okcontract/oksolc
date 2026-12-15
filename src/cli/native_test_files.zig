// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

//! Project-local file writes and serialized objects are scoped to the fixture.
const std = @import("std");
const codec = @import("native_test_codec.zig");
const resources = @import("native_test_services.zig");
const Services = resources.Services;
const WorkerLease = resources.WorkerLease;

const File = union(enum) { contents: []const u8, directory, removed };
const Entry = struct { path: []const u8, file: File };
const Field = struct { group: []const u8, key: []const u8, json: []const u8 };

// The command's immutable file cache and the append-only fixture overlay own
// the bytes. Only the unread suffix belongs to the current invocation.
const Reader = struct {
    remaining: []const u8,

    fn next(self: *Reader) ![]const u8 {
        var line = self.remaining;
        if (std.mem.findScalar(u8, line, '\n')) |end| {
            self.remaining = line[end + 1 ..];
            line = std.mem.cutSuffix(u8, line[0..end], "\r") orelse line[0..end];
        } else self.remaining = "";
        // Invalid text consumes just that line, leaving later lines readable.
        if (!std.unicode.utf8ValidateSlice(line)) return error.InvalidTestTextFile;
        return line;
    }
};

pub const Files = struct {
    entries: std.ArrayList(Entry) = .empty,
    fields: std.ArrayList(Field) = .empty,
    readers: std.StringHashMapUnmanaged(Reader) = .empty,

    pub const Checkpoint = struct { files: usize, fields: usize };

    pub fn checkpoint(self: *const Files) Checkpoint {
        return .{ .files = self.entries.items.len, .fields = self.fields.items.len };
    }

    pub fn restore(self: *Files, allocator: std.mem.Allocator, mark: Checkpoint) void {
        self.resetReaders(allocator);
        for (self.entries.items[mark.files..]) |entry| {
            allocator.free(entry.path);
            if (entry.file == .contents) allocator.free(entry.file.contents);
        }
        self.entries.items.len = mark.files;
        for (self.fields.items[mark.fields..]) |field| {
            allocator.free(field.group);
            allocator.free(field.key);
            allocator.free(field.json);
        }
        self.fields.items.len = mark.fields;
    }

    pub fn deinit(self: *Files, allocator: std.mem.Allocator) void {
        self.restore(allocator, .{ .files = 0, .fields = 0 });
        self.entries.deinit(allocator);
        self.fields.deinit(allocator);
        self.readers.deinit(allocator);
    }

    pub fn read(self: *const Files, allocator: std.mem.Allocator, services: *Services, path: []const u8, lease: ?*const WorkerLease) ![]const u8 {
        const absolute = try services.projectPath(allocator, path);
        defer allocator.free(absolute);
        return self.readAt(services, absolute, lease);
    }

    fn readAt(self: *const Files, services: *Services, absolute: []const u8, lease: ?*const WorkerLease) ![]const u8 {
        if (self.lookup(absolute)) |file| return switch (file) {
            .contents => |contents| contents,
            .directory, .removed => error.TestFileNotFound,
        };
        return services.file(absolute, lease);
    }

    pub fn resetReaders(self: *Files, allocator: std.mem.Allocator) void {
        if (self.readers.count() == 0) return;
        var keys = self.readers.keyIterator();
        while (keys.next()) |key| allocator.free(key.*);
        self.readers.clearRetainingCapacity();
    }

    fn forgetReader(self: *Files, allocator: std.mem.Allocator, absolute: []const u8) void {
        if (self.readers.fetchRemove(absolute)) |removed| allocator.free(removed.key);
    }

    pub fn closeFile(self: *Files, allocator: std.mem.Allocator, services: *Services, path: []const u8) !void {
        const absolute = try services.projectPath(allocator, path);
        defer allocator.free(absolute);
        if (self.lookup(absolute) == null) try services.checkReadPath(absolute);
        self.forgetReader(allocator, absolute);
    }

    fn reader(self: *Files, allocator: std.mem.Allocator, services: *Services, path: []const u8, lease: ?*const WorkerLease) !*Reader {
        const absolute = try services.projectPath(allocator, path);
        errdefer allocator.free(absolute);
        if (self.readers.getPtr(absolute)) |open| {
            allocator.free(absolute);
            return open;
        }
        const contents = try self.readAt(services, absolute, lease);
        const entry = try self.readers.getOrPut(allocator, absolute);
        entry.value_ptr.* = .{ .remaining = contents };
        return entry.value_ptr;
    }

    pub fn readLine(self: *Files, allocator: std.mem.Allocator, services: *Services, path: []const u8, lease: ?*const WorkerLease) ![]const u8 {
        const open = try self.reader(allocator, services, path, lease);
        return open.next();
    }

    fn lookup(self: *const Files, path: []const u8) ?File {
        var index = self.entries.items.len;
        while (index != 0) {
            index -= 1;
            const entry = self.entries.items[index];
            if (std.mem.eql(u8, entry.path, path)) return entry.file;
        }
        return null;
    }

    fn put(self: *Files, allocator: std.mem.Allocator, services: *Services, path: []const u8, file: File) !void {
        const absolute = try services.projectPath(allocator, path);
        errdefer allocator.free(absolute);
        const owned: File = if (file == .contents) .{ .contents = try allocator.dupe(u8, file.contents) } else file;
        errdefer if (owned == .contents) allocator.free(owned.contents);
        try self.entries.append(allocator, .{ .path = absolute, .file = owned });
        if (file == .removed) self.forgetReader(allocator, absolute);
    }

    pub fn call(self: *Files, storage: std.mem.Allocator, services: *Services, selector: u32, args: codec.Arguments, allocator: std.mem.Allocator, output: *std.ArrayList(u8), lease: ?*const WorkerLease) !bool {
        switch (selector) {
            0x168b64d3 => { // createDir(string,bool)
                _ = try args.boolean(1);
                try self.put(storage, services, try args.dynamic(0), .directory);
            },
            0x897e0a97 => try self.put(storage, services, try args.dynamic(0), .{ .contents = try args.dynamic(1) }),
            0xf1afe04d => try self.put(storage, services, try args.dynamic(0), .removed),
            0xe23cd19f, 0x35d6ad46 => try self.writeJson(storage, services, args, selector == 0x35d6ad46, lease),
            0x129e9002, 0x972c6062, 0x1e356e1a, 0x2d812b44, 0x88da6d35, 0xac22e971 => {
                try self.serialize(storage, selector, args, allocator, output);
            },
            else => return false,
        }
        return true;
    }

    fn writeJson(self: *Files, allocator: std.mem.Allocator, services: *Services, args: codec.Arguments, at_key: bool, lease: ?*const WorkerLease) !void {
        var arena = std.heap.ArenaAllocator.init(allocator);
        defer arena.deinit();
        const scratch = arena.allocator();
        const path = try args.dynamic(1);
        const value = try parse(scratch, try args.dynamic(0));
        var document = if (at_key) try parse(scratch, try self.read(scratch, services, path, lease)) else value;
        if (at_key) {
            const key = try args.dynamic(2);
            const name = std.mem.trimStart(u8, key, "$.");
            if (name.len == 0 or std.mem.findAny(u8, name, ".[]") != null or document != .object)
                return error.InvalidTestJsonPath;
            try document.object.put(scratch, name, value);
        }
        try self.put(allocator, services, path, .{ .contents = try std.json.Stringify.valueAlloc(scratch, document, .{}) });
    }

    fn serialize(self: *Files, storage: std.mem.Allocator, selector: u32, args: codec.Arguments, allocator: std.mem.Allocator, output: *std.ArrayList(u8)) !void {
        var arena = std.heap.ArenaAllocator.init(allocator);
        defer arena.deinit();
        const scratch = arena.allocator();
        const value: std.json.Value = switch (selector) {
            0x129e9002 => .{ .number_string = try scratch.print("{d}", .{try args.number(2)}) },
            0x972c6062 => .{ .string = try scratch.print("0x{x:0>40}", .{try args.address(2)}) },
            0x2d812b44 => .{ .string = try scratch.print("0x{x:0>64}", .{try args.number(2)}) },
            0x88da6d35 => .{ .string = try args.dynamic(2) },
            0xac22e971 => .{ .bool = try args.boolean(2) },
            0x1e356e1a => addresses: {
                const words: codec.Arguments = .{ .data = try args.staticArray(2) };
                var list: std.json.Array = .init(scratch);
                for (0..words.data.len / 32) |index| {
                    try list.append(.{ .string = try scratch.print("0x{x:0>40}", .{try words.address(index)}) });
                }
                break :addresses .{ .array = list };
            },
            else => unreachable,
        };
        const group = try args.dynamic(0);
        const key = try args.dynamic(1);
        var object: std.json.Value = .{ .object = .empty };
        for (self.fields.items) |field| {
            if (std.mem.eql(u8, group, field.group)) try object.object.put(scratch, field.key, try parse(scratch, field.json));
        }
        try object.object.put(scratch, key, value);
        const document = try std.json.Stringify.valueAlloc(scratch, object, .{});
        const token = try std.json.Stringify.valueAlloc(scratch, value, .{});
        try codec.writeDynamic(allocator, output, document);
        const owned_group = try storage.dupe(u8, group);
        errdefer storage.free(owned_group);
        const owned_key = try storage.dupe(u8, key);
        errdefer storage.free(owned_key);
        const owned_token = try storage.dupe(u8, token);
        errdefer storage.free(owned_token);
        try self.fields.append(storage, .{ .group = owned_group, .key = owned_key, .json = owned_token });
    }
};

fn parse(allocator: std.mem.Allocator, data: []const u8) !std.json.Value {
    return std.json.parseFromSliceLeaky(std.json.Value, allocator, data, .{ .parse_numbers = false }) catch |err| switch (err) {
        error.OutOfMemory => err,
        else => error.InvalidTestJson,
    };
}

test "line readers release paths and borrowed fixture data on every exit" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, struct {
        fn run(allocator: std.mem.Allocator) !void {
            var services: Services = .{
                .arena = .init(allocator),
                .io = std.testing.io,
                .project_root = "/project",
                .read_paths = &.{},
                .context = undefined,
                .compile = undefined,
                .read = undefined,
            };
            defer services.deinit();
            var files: Files = .{};
            defer files.deinit(allocator);
            const mark = files.checkpoint();
            try files.put(allocator, &services, "a", .{ .contents = "one\r\n\xff\ntwo" });
            try std.testing.expectEqualStrings("one", try files.readLine(allocator, &services, "./a", null));
            if (files.readLine(allocator, &services, "a", null)) |_| {
                return error.TestExpectedError;
            } else |err| if (err != error.InvalidTestTextFile) return err;
            try std.testing.expectEqualStrings("two", try files.readLine(allocator, &services, "a", null));
            try files.closeFile(allocator, &services, "./a");
            try std.testing.expectEqualStrings("one", try files.readLine(allocator, &services, "a", null));
            files.restore(allocator, mark);
            try std.testing.expectEqual(0, files.readers.count());
        }
    }.run, .{});
}
