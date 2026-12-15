// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

//! Lossless representation of compiler responses dominated by bytecode. Store
//! lowercase hex as bytes. Deployed code is often the suffix of creation code.
const std = @import("std");
pub const max_size: u32 = 512 * 1024 * 1024;
const min_field_len = 256;
const suffix_flag: u32 = 1 << 31;
const marker = "\"object\":\"";

const Field = struct { start: u32, len: u32, suffix: bool };

pub fn encode(allocator: std.mem.Allocator, input: []const u8) !?[]u8 {
    if (input.len > max_size) return null;
    var fields: std.ArrayList(Field) = .empty;
    defer fields.deinit(allocator);
    var size = input.len + 8;
    var cursor: usize = 0;
    var previous: []const u8 = "";
    while (std.mem.findPos(u8, input, cursor, marker)) |key| {
        const start = key + marker.len;
        const end = std.mem.findScalarPos(u8, input, start, '"') orelse break;
        const value = input[start..end];
        cursor = end + 1;
        if (value.len < min_field_len or value.len % 2 != 0) continue;
        for (value) |c| switch (c) {
            '0'...'9', 'a'...'f' => {},
            else => break,
        } else {
            const suffix = std.mem.endsWith(u8, previous, value);
            try fields.append(allocator, .{ .start = @intCast(start), .len = @intCast(value.len), .suffix = suffix });
            size = size - value.len + 8 + (if (suffix) 0 else value.len / 2);
            previous = value;
        }
    }
    // Ordinary JSON, including an incompressible object, can still use DEFLATE.
    if (size > input.len / 3) return null;
    const result = try allocator.alloc(u8, size);
    errdefer allocator.free(result);
    var output = std.Io.Writer.fixed(result);
    try output.writeInt(u32, @intCast(input.len), .little);
    try output.writeInt(u32, @intCast(fields.items.len), .little);
    cursor = 0;
    for (fields.items) |field| {
        try output.writeInt(u32, @intCast(field.start - cursor), .little);
        try output.writeAll(input[cursor..field.start]);
        try output.writeInt(u32, field.len | (if (field.suffix) suffix_flag else 0), .little);
        cursor = @as(usize, field.start) + field.len;
        if (!field.suffix) {
            const bytes = try output.writableSlice(field.len / 2);
            _ = try std.fmt.hexToBytes(bytes, input[field.start..cursor]);
        }
    }
    try output.writeAll(input[cursor..]);
    std.debug.assert(output.end == result.len);
    return result;
}

const hex_pairs = pairs: {
    var table: [256][2]u8 = undefined;
    const digits = "0123456789abcdef";
    for (&table, 0..) |*pair, byte| pair.* = .{ digits[byte >> 4], digits[byte & 15] };
    break :pairs table;
};

pub fn decode(allocator: std.mem.Allocator, encoded: []const u8) ![]u8 {
    var reader = std.Io.Reader.fixed(encoded);
    const size = try reader.takeInt(u32, .little);
    if (size > max_size) return error.ArtifactTooLarge;
    const count = try reader.takeInt(u32, .little);
    if (count == 0 or count > size / min_field_len or count > reader.bufferedLen() / 8) return error.Corrupt;
    const result = try allocator.alloc(u8, size);
    errdefer allocator.free(result);
    var cursor: usize = 0;
    var prior: []const u8 = "";
    for (0..count) |_| {
        const prefix = try reader.takeInt(u32, .little);
        if (prefix > result.len - cursor) return error.Corrupt;
        @memcpy(result[cursor..][0..prefix], try reader.take(prefix));
        cursor += prefix;
        const tag = try reader.takeInt(u32, .little);
        const len = tag & ~suffix_flag;
        if (len < min_field_len or len % 2 != 0 or len > result.len - cursor) return error.Corrupt;
        const field = result[cursor..][0..len];
        if (tag & suffix_flag != 0) {
            if (len > prior.len) return error.Corrupt;
            @memcpy(field, prior[prior.len - len ..]);
        } else {
            for (try reader.take(len / 2), 0..) |byte, i| field[2 * i ..][0..2].* = hex_pairs[byte];
        }
        prior = field;
        cursor += len;
    }
    if (reader.bufferedLen() != result.len - cursor) return error.Corrupt;
    @memcpy(result[cursor..], reader.buffered());
    return result;
}

test "bytecode response round trips literals, lower hex and a creation code suffix" {
    const a = std.testing.allocator;
    const runtime = comptime blk: {
        var data: [640]u8 = undefined;
        for (&data, 0..) |*byte, i| byte.* = "01abcdef"[i % 8];
        break :blk data;
    };
    const source = "{\"object\":\"" ++ @as([128]u8, @splat('6')) ++ runtime ++ "\",\"deployed\":{\"object\":\"" ++ runtime ++ "\"},\"link\":{\"object\":\"Unlinked\"}}";
    const encoded = (try encode(a, source)).?;
    defer a.free(encoded);
    const decoded = try decode(a, encoded);
    defer a.free(decoded);
    try std.testing.expectEqualStrings(source, decoded);
    try std.testing.expect((try encode(a, "ordinary data")) == null);
    try std.testing.expectError(error.Corrupt, decode(a, encoded[0 .. encoded.len - 1]));
    // A suffix must refer to a complete preceding field.
    const first_tag = 12 + marker.len + 1;
    encoded[first_tag + 3] |= 0x80;
    try std.testing.expectError(error.Corrupt, decode(a, encoded));
}
