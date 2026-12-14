// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

const std = @import("std");
const CommonIO = @import("common_io");

pub fn main(init: std.process.Init) !void {
    var args = try init.minimal.args.iterateAllocator(init.gpa);
    defer args.deinit();
    _ = args.next();
    if (args.next()) |mode| {
        if (std.mem.eql(u8, mode, "repeat")) {
            for (0..2) |_| {
                const byte = try CommonIO.readStandardInputChar(init.io) orelse return error.UnexpectedEof;
                try std.Io.File.stdout().writeStreamingAll(init.io, &.{byte});
            }
            try std.testing.expect(try CommonIO.readStandardInputChar(init.io) == null);
            return;
        }
        var vtable = init.io.vtable.*;
        vtable.operate = cancelRead;
        const io: std.Io = .{ .userdata = init.io.userdata, .vtable = &vtable };
        try std.testing.expectError(error.Canceled, CommonIO.readStandardInputChar(io));
        return;
    }
    if (try CommonIO.readStandardInputChar(init.io)) |byte|
        try std.Io.File.stdout().writeStreamingAll(init.io, &.{byte});
}

fn cancelRead(_: ?*anyopaque, op: std.Io.Operation) std.Io.Cancelable!std.Io.Operation.Result {
    const read = op.file_read_streaming;
    if (comptime @import("builtin").target.os.tag != .windows) {
        const mode = std.posix.tcgetattr(read.file.handle) catch return .{ .file_read_streaming = error.InputOutput };
        if (mode.lflag.ICANON or mode.lflag.ECHO) return .{ .file_read_streaming = error.InputOutput };
    }
    return error.Canceled;
}
