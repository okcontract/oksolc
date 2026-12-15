// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

//! Resolve installed Solidity packages without invoking an external package
//! manager. All strings and indexes live in the command's discovery arena.
const std = @import("std");
const Input = @import("input.zig");

const Candidate = struct {
    name: []const u8,
    target: []const u8,
    owner: []const u8,

    fn lessThan(_: void, a: Candidate, b: Candidate) bool {
        const order = std.mem.order(u8, a.name, b.name);
        if (order != .eq) return order == .lt;
        const left = std.mem.countScalar(u8, a.target, '/');
        const right = std.mem.countScalar(u8, b.target, '/');
        if (left != right) return left < right;
        const src_a = std.mem.endsWith(u8, a.target, "/src");
        const src_b = std.mem.endsWith(u8, b.target, "/src");
        if (src_a != src_b) return src_a;
        return std.mem.lessThan(u8, a.target, b.target);
    }
};

pub const Discovery = struct {
    arena: std.mem.Allocator,
    io: std.Io,
    candidates: std.ArrayList(Candidate) = .empty,
    remaining: usize = 100_000,

    pub fn scan(self: *Discovery, directory: std.Io.Dir, path: []const u8) !void {
        try self.packages(directory, path, "", 0);
    }

    fn next(self: *Discovery, iterator: *std.Io.Dir.Iterator) !?std.Io.Dir.Entry {
        const entry = try iterator.next(self.io) orelse return null;
        if (self.remaining == 0) return error.SourceTreeTooLarge;
        self.remaining -= 1;
        return entry;
    }

    fn packages(self: *Discovery, directory: std.Io.Dir, path: []const u8, owner: []const u8, depth: usize) anyerror!void {
        if (depth >= 128) return error.SourceTreeTooDeep;
        const npm = std.mem.eql(u8, std.Io.Dir.path.basename(path), "node_modules");
        var iterator = directory.iterate();
        while (try self.next(&iterator)) |entry| {
            if (entry.kind != .directory or entry.name[0] == '.') continue;
            if (std.mem.findAny(u8, entry.name, ":=\\\r\n") != null) continue;
            var child = try directory.openDir(self.io, entry.name, .{ .iterate = true, .follow_symlinks = false });
            defer child.close(self.io);
            const root = if (path.len == 0) try self.arena.dupe(u8, entry.name) else try self.arena.print("{s}/{s}", .{ path, entry.name });
            const target = if (npm)
                (if (try self.hasSources(child, depth + 1)) root else continue)
            else
                try self.package(child, root, depth + 1) orelse continue;
            if (isReserved(entry.name)) continue;
            try self.candidates.append(self.arena, .{
                .name = std.Io.Dir.path.basename(root),
                .target = target,
                .owner = owner,
            });
        }
    }

    fn package(self: *Discovery, directory: std.Io.Dir, path: []const u8, depth: usize) !?[]const u8 {
        if (depth >= 128) return error.SourceTreeTooDeep;
        var src = false;
        var contracts = false;
        var other = false;
        var iterator = directory.iterate();
        while (try self.next(&iterator)) |entry| {
            if (entry.kind == .file and std.mem.endsWith(u8, entry.name, ".sol")) other = true;
            if (entry.kind != .directory or ignored(entry.name)) continue;
            const nested = isLibrary(entry.name);
            if (!nested and src) continue;
            var child = try directory.openDir(self.io, entry.name, .{ .iterate = true, .follow_symlinks = false });
            defer child.close(self.io);
            if (nested) {
                const root = try self.arena.print("{s}/{s}", .{ path, entry.name });
                try self.packages(child, root, path, depth + 1);
            } else if (std.mem.eql(u8, entry.name, "src")) {
                src = try self.hasSources(child, depth + 1);
            } else if (std.mem.eql(u8, entry.name, "contracts")) {
                contracts = try self.hasSources(child, depth + 1);
            } else if (!other) other = try self.hasSources(child, depth + 1);
        }
        if (src) return try self.arena.print("{s}/src", .{path});
        if (other) return path;
        if (contracts) return try self.arena.print("{s}/contracts", .{path});
        return null;
    }

    fn hasSources(self: *Discovery, directory: std.Io.Dir, depth: usize) !bool {
        if (depth >= 128) return error.SourceTreeTooDeep;
        var iterator = directory.iterate();
        while (try self.next(&iterator)) |entry| {
            if (entry.kind == .file and std.mem.endsWith(u8, entry.name, ".sol")) return true;
            if (entry.kind != .directory or ignored(entry.name) or isLibrary(entry.name)) continue;
            var child = try directory.openDir(self.io, entry.name, .{ .iterate = true, .follow_symlinks = false });
            defer child.close(self.io);
            if (try self.hasSources(child, depth + 1)) return true;
        }
        return false;
    }

    fn ignored(name: []const u8) bool {
        return name[0] == '.' or std.mem.eql(u8, name, "test") or std.mem.eql(u8, name, "tests");
    }

    fn isLibrary(name: []const u8) bool {
        return std.mem.eql(u8, name, "lib") or std.mem.eql(u8, name, "node_modules");
    }

    fn isReserved(name: []const u8) bool {
        return std.mem.eql(u8, name, "src") or std.mem.eql(u8, name, "contracts") or std.mem.eql(u8, name, "lib");
    }

    pub fn merge(self: *Discovery, explicit: ?[]const u8) !?[]const u8 {
        if (self.candidates.items.len == 0) return explicit;
        var seen: std.StringHashMapUnmanaged(void) = .empty;
        defer seen.deinit(self.arena);
        var output: std.ArrayList(u8) = .empty;
        errdefer output.deinit(self.arena);
        if (explicit) |file| {
            try output.appendSlice(self.arena, file);
            var lines = Input.RemappingLines.init(file);
            while (lines.next()) |line| {
                const key = std.mem.trimEnd(u8, std.mem.sliceTo(line, '='), "/");
                try seen.put(self.arena, key, {});
            }
        }

        // Choose the nearest package deterministically. Multiple installed
        // versions of a dependency also need package-local resolutions.
        const items = self.candidates.items;
        std.mem.sort(Candidate, items, {}, Candidate.lessThan);
        var at: usize = 0;
        while (at < items.len) {
            const best = items[at];
            const first = at;
            while (at < items.len and std.mem.eql(u8, best.name, items[at].name)) at += 1;
            if (seen.contains(best.name)) continue;
            if (!std.mem.eql(u8, best.target, items[at - 1].target)) {
                for (items[first..at]) |item| {
                    if (item.owner.len == 0) continue;
                    const scoped = try self.arena.print("{s}/:{s}", .{ item.owner, item.name });
                    if ((try seen.getOrPut(self.arena, scoped)).found_existing) continue;
                    try self.append(&output, scoped, item.target);
                }
            }
            try self.append(&output, best.name, best.target);
        }
        return output.items;
    }

    fn append(self: *Discovery, output: *std.ArrayList(u8), key: []const u8, target: []const u8) !void {
        if (output.items.len != 0 and output.items[output.items.len - 1] != '\n') try output.append(self.arena, '\n');
        try output.print(self.arena, "{s}/={s}/", .{ key, target });
    }
};

test "installed packages resolve deterministically and preserve explicit contexts" {
    var temp = std.testing.tmpDir(.{ .iterate = true });
    defer temp.cleanup();
    const io = std.testing.io;
    for ([_][]const u8{ "z/lib/b/src", "b/src", "a/contracts", "b/test", "empty/test" }) |dir| {
        try temp.dir.createDirPath(io, dir);
        const file = try std.Io.Dir.path.join(std.testing.allocator, &.{ dir, "Value.sol" });
        defer std.testing.allocator.free(file);
        try temp.dir.writeFile(io, .{ .sub_path = file, .data = "" });
    }
    try std.testing.checkAllAllocationFailures(std.testing.allocator, struct {
        fn run(gpa: std.mem.Allocator, root: std.Io.Dir) !void {
            var arena = std.heap.ArenaAllocator.init(gpa);
            defer arena.deinit();
            var discovery: Discovery = .{ .arena = arena.allocator(), .io = std.testing.io };
            var directory = try root.openDir(std.testing.io, ".", .{ .iterate = true });
            defer directory.close(std.testing.io);
            try discovery.scan(directory, "lib");
            try std.testing.expectEqualStrings("a/=lib/a/contracts/\nlib/z/:b/=lib/z/lib/b/src/\nb/=lib/b/src/", (try discovery.merge(null)).?);
            const explicit = "a/=elsewhere/\nlib/z/:b/=override/";
            try std.testing.expectEqualStrings(explicit ++ "\nb/=lib/b/src/", (try discovery.merge(explicit)).?);
            try std.testing.expectEqualStrings("b/=manual/\na/=lib/a/contracts/", (try discovery.merge("b/=manual/")).?);
        }
    }.run, .{temp.dir});
}
