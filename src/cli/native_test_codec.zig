// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

const std = @import("std");

pub const Arguments = struct {
    data: []const u8,

    pub fn slot(self: Arguments, index: usize) !*const [32]u8 {
        if (index >= self.data.len / 32) return error.InvalidCheatcodeArguments;
        return self.data[index * 32 ..][0..32];
    }

    pub fn number(self: Arguments, index: usize) !u256 {
        return std.mem.readInt(u256, try self.slot(index), .big);
    }

    pub fn address(self: Arguments, index: usize) !u160 {
        const value = try self.number(index);
        return std.math.cast(u160, value) orelse error.InvalidCheatcodeArguments;
    }

    pub fn boolean(self: Arguments, index: usize) !bool {
        const value = try self.number(index);
        if (value > 1) return error.InvalidCheatcodeArguments;
        return value != 0;
    }

    pub fn tail(self: Arguments, index: usize) ![]const u8 {
        const offset = try self.number(index);
        if (offset < (index + 1) * 32 or offset % 32 != 0 or offset > self.data.len - 32) return error.InvalidCheatcodeArguments;
        return self.data[@intCast(offset)..];
    }

    pub fn dynamic(self: Arguments, index: usize) ![]const u8 {
        const body = try self.tail(index);
        const length = std.mem.readInt(u256, body[0..32], .big);
        if (length > body.len - 32) return error.InvalidCheatcodeArguments;
        return body[32..][0..@intCast(length)];
    }

    pub fn staticArray(self: Arguments, index: usize) ![]const u8 {
        const body = try self.tail(index);
        const length = std.mem.readInt(u256, body[0..32], .big);
        if (length > (body.len - 32) / 32) return error.InvalidCheatcodeArguments;
        return body[32..][0 .. @as(usize, @intCast(length)) * 32];
    }
};

pub fn writeWords(allocator: std.mem.Allocator, output: *std.ArrayList(u8), values: []const u256) !void {
    for (values) |value| {
        const slot = try output.addManyAsSlice(allocator, 32);
        std.mem.writeInt(u256, slot[0..32], value, .big);
    }
}

pub fn writeDynamic(allocator: std.mem.Allocator, output: *std.ArrayList(u8), value: []const u8) !void {
    @memcpy(try reserveDynamic(allocator, output, value.len, std.math.maxInt(usize)), value);
}

pub fn writeCheatcodeError(allocator: std.mem.Allocator, output: *std.ArrayList(u8), message: []const u8) !void {
    output.clearRetainingCapacity();
    try output.appendSlice(allocator, &.{ 0xee, 0xaa, 0x9e, 0x6f });
    try writeDynamic(allocator, output, message);
}

pub fn writeSplit(allocator: std.mem.Allocator, output: *std.ArrayList(u8), input: []const u8, delimiter: []const u8, limit: usize) !void {
    const utf8 = std.unicode.Utf8View.init(input) catch return error.InvalidCheatcodeArguments;
    if (!std.unicode.utf8ValidateSlice(delimiter)) return error.InvalidCheatcodeArguments;
    const count = if (delimiter.len == 0)
        (std.unicode.utf8CountCodepoints(input) catch return error.InvalidCheatcodeArguments) + 2
    else
        std.mem.count(u8, input, delimiter) + 1;
    // Each element has an offset and a length, even when its contents are empty.
    if (count > (limit -| output.items.len -| 64) / 64) return error.TestHostOutputTooLarge;
    try writeWords(allocator, output, &.{ 32, count });
    const table = output.items.len;
    var offset = table;
    try output.resize(allocator, table + count * 32);
    if (delimiter.len == 0) {
        try writeStringElement(allocator, output, table, &offset, "", limit);
        var characters = utf8.iterator();
        while (characters.nextCodepointSlice()) |character|
            try writeStringElement(allocator, output, table, &offset, character, limit);
        try writeStringElement(allocator, output, table, &offset, "", limit);
    } else {
        var segments = std.mem.splitSequence(u8, input, delimiter);
        while (segments.next()) |segment|
            try writeStringElement(allocator, output, table, &offset, segment, limit);
    }
}

fn writeStringElement(allocator: std.mem.Allocator, output: *std.ArrayList(u8), table: usize, offset: *usize, text: []const u8, limit: usize) !void {
    std.mem.writeInt(u256, output.items[offset.*..][0..32], output.items.len - table, .big);
    offset.* += 32;
    const element = try reservePadded(allocator, output, text.len, 32, limit);
    std.mem.writeInt(u256, element[0..32], text.len, .big);
    @memcpy(element[32..], text);
}

/// Reserve a dynamic ABI result, writing the header and zero padding.
/// The caller fills the returned payload before exposing the result.
pub fn reserveDynamic(allocator: std.mem.Allocator, output: *std.ArrayList(u8), length: usize, limit: usize) ![]u8 {
    const buffer = try reservePadded(allocator, output, length, 64, limit);
    std.mem.writeInt(u256, buffer[0..32], 32, .big);
    std.mem.writeInt(u256, buffer[32..64], length, .big);
    return buffer[64..];
}

pub fn writePadded(allocator: std.mem.Allocator, output: *std.ArrayList(u8), value: []const u8) std.mem.Allocator.Error!void {
    const buffer = reservePadded(allocator, output, value.len, 0, std.math.maxInt(usize)) catch return error.OutOfMemory;
    @memcpy(buffer, value);
}

fn reservePadded(allocator: std.mem.Allocator, output: *std.ArrayList(u8), length: usize, header_size: usize, limit: usize) ![]u8 {
    const rounded = std.math.add(usize, length, 31) catch return error.TestHostOutputTooLarge;
    const padded = rounded & ~@as(usize, 31);
    const size = std.math.add(usize, header_size, padded) catch return error.TestHostOutputTooLarge;
    if (size > limit -| output.items.len) return error.TestHostOutputTooLarge;
    const buffer = try output.addManyAsSlice(allocator, size);
    const end = header_size + length;
    @memset(buffer[end..], 0);
    return buffer[0..end];
}
