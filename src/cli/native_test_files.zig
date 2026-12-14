// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

//! Project-local file writes and serialized objects are scoped to the fixture.
const std = @import("std");
const codec = @import("native_test_codec.zig");
const resources = @import("native_test_services.zig");
const Services = resources.Services;
const WorkerLease = resources.WorkerLease;
const contained = @import("project_sources.zig").pathContainedBy;

const File = union(enum) { contents: []const u8, directory, removed };
const Entry = struct { path: []const u8, file: File };
const Field = struct { group: []const u8, key: []const u8, json: []const u8 };

pub const Files = struct {
    entries: std.ArrayList(Entry) = .empty,
    fields: std.ArrayList(Field) = .empty,

    pub const Checkpoint = struct { files: usize, fields: usize };

    pub fn checkpoint(self: *const Files) Checkpoint {
        return .{ .files = self.entries.items.len, .fields = self.fields.items.len };
    }

    pub fn restore(self: *Files, allocator: std.mem.Allocator, mark: Checkpoint) void {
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
    }

    pub fn read(self: *const Files, allocator: std.mem.Allocator, services: *Services, path: []const u8, lease: ?*const WorkerLease) ![]const u8 {
        const absolute = try absolutePath(allocator, services, path);
        defer allocator.free(absolute);
        if (self.lookup(absolute)) |file| return switch (file) {
            .contents => |contents| contents,
            .directory, .removed => error.TestFileNotFound,
        };
        return services.file(path, lease);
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
        const absolute = try absolutePath(allocator, services, path);
        errdefer allocator.free(absolute);
        const owned: File = if (file == .contents) .{ .contents = try allocator.dupe(u8, file.contents) } else file;
        errdefer if (owned == .contents) allocator.free(owned.contents);
        try self.entries.append(allocator, .{ .path = absolute, .file = owned });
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

fn absolutePath(allocator: std.mem.Allocator, services: *Services, path: []const u8) ![]const u8 {
    if (path.len == 0 or std.mem.findScalar(u8, path, 0) != null) return error.InvalidTestFilePath;
    const absolute = try std.Io.Dir.path.resolveAlloc(allocator, &.{ services.project_root, path });
    errdefer allocator.free(absolute);
    if (!contained(services.project_root, absolute)) return error.TestFileReadDenied;
    return absolute;
}
