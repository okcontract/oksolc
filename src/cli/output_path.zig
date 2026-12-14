// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

//! Open output directories one component at a time. Each lookup is relative
//! to an already opened directory, including when creating missing parents.
const std = @import("std");
const builtin = @import("builtin");
const Dir = std.Io.Dir;

pub const Destination = struct {
    parent: Dir,
    name: []const u8,
};

/// The caller closes parent. A null permissions value requires existing parents.
pub fn open(io: std.Io, path: []const u8, permissions: ?Dir.Permissions) !Destination {
    if (path.len == 0 or Dir.path.isSep(path[path.len - 1]) or std.mem.findScalar(u8, path, 0) != null)
        return error.InvalidOutputPath;
    const name = Dir.path.basename(path);
    if (name.len == 0 or std.mem.eql(u8, name, ".") or std.mem.eql(u8, name, ".."))
        return error.InvalidOutputPath;
    return .{
        .parent = try openDirectory(io, Dir.path.dirname(path) orelse ".", permissions),
        .name = name,
    };
}

pub fn openDirectory(io: std.Io, path: []const u8, permissions: ?Dir.Permissions) !Dir {
    var parts = Dir.path.componentIterator(path);
    const options: Dir.OpenOptions = .{ .follow_symlinks = false };
    var current = try Dir.cwd().openDir(io, parts.root() orelse ".", options);
    errdefer current.close(io);
    while (parts.next()) |part| {
        if (std.mem.eql(u8, part.name, ".")) continue;
        // Expand only the fixed macOS system aliases at the filesystem root.
        // Even here, open the physical components without following links.
        if (builtin.target.os.tag == .macos and (std.mem.eql(u8, part.path, "/tmp") or
            std.mem.eql(u8, part.path, "/var") or std.mem.eql(u8, part.path, "/etc")))
        {
            const private = try current.openDir(io, "private", options);
            current.close(io);
            current = private;
        }
        // Preserve explicit ".." components in order. Normalizing first could
        // skip a link that precedes them.
        const next = (if (permissions) |mode|
            current.createDirPathOpen(io, part.name, .{ .open_options = options, .permissions = mode })
        else
            current.openDir(io, part.name, options)) catch |err| switch (err) {
            error.NotDir, error.SymLinkLoop => return error.UnsafeOutputDirectory,
            else => return err,
        };
        current.close(io);
        current = next;
    }
    return current;
}
