// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

const std = @import("std");
const flate = std.compress.flate;

const limit = @import("native_test_bytecode_cache.zig").max_size;

/// Store the original response when deflate would make it larger.
pub fn encodeAlloc(allocator: std.mem.Allocator, input: []const u8) !?[]u8 {
    if (input.len > limit) return error.ArtifactTooLarge;
    if (input.len < flate.max_window_len) return null;
    const input_len: u32 = @intCast(input.len);
    const window = try allocator.alloc(u8, flate.max_window_len);
    defer allocator.free(window);
    const compressor = try allocator.create(flate.Compress);
    defer allocator.destroy(compressor);

    var output = try std.Io.Writer.Allocating.initCapacity(allocator, 4096);
    defer output.deinit();
    var header: [@sizeOf(u32)]u8 = undefined;
    std.mem.writeInt(u32, &header, input_len, .big);
    try output.writer.writeAll(&header);
    compressor.* = try flate.Compress.init(&output.writer, window, .raw, .fastest);
    try compressor.writer.writeAll(input);
    try compressor.finish();
    if (output.written().len >= input.len) return null;
    return try output.toOwnedSlice();
}

pub fn decodeAlloc(allocator: std.mem.Allocator, encoded: []const u8) (std.mem.Allocator.Error || error{ Corrupt, ArtifactTooLarge })![]u8 {
    if (encoded.len <= @sizeOf(u32)) return error.Corrupt;
    const size = std.mem.readInt(u32, encoded[0..@sizeOf(u32)], .big);
    if (size > limit) return error.ArtifactTooLarge;
    if (size < flate.max_window_len) return error.Corrupt;
    var input = std.Io.Reader.fixed(encoded[@sizeOf(u32)..]);
    const window = try allocator.alloc(u8, flate.max_window_len);
    defer allocator.free(window);
    var decoder = flate.Decompress.init(&input, .raw, window);
    const result = try allocator.alloc(u8, size);
    errdefer allocator.free(result);
    decoder.reader.readSliceAll(result) catch return error.Corrupt;
    if (decoder.reader.takeByte()) |_| {
        return error.Corrupt;
    } else |err| switch (err) {
        error.EndOfStream => {},
        else => return error.Corrupt,
    }
    if (input.bufferedLen() != 0) return error.Corrupt;
    return result;
}

test "oversized test response is declined before decode allocation" {
    var encoded: [5]u8 = @splat(0);
    std.mem.writeInt(u32, encoded[0..4], limit + 1, .big);
    try std.testing.expectError(error.ArtifactTooLarge, decodeAlloc(std.testing.failing_allocator, &encoded));
}

test "test response compression preserves bytes and checks the expanded length" {
    const allocator = std.testing.allocator;
    const raw = try allocator.alloc(u8, 96 * 1024);
    defer allocator.free(raw);
    for (raw, 0..) |*value, index| value.* = @truncate(index *% 41);
    const encoded = (try encodeAlloc(allocator, raw)).?;
    defer allocator.free(encoded);
    const decoded = try decodeAlloc(allocator, encoded);
    defer allocator.free(decoded);
    try std.testing.expectEqualSlices(u8, raw, decoded);
    try std.testing.expectEqual(@as(?[]u8, null), try encodeAlloc(allocator, "small"));
    try std.testing.expectError(error.Corrupt, decodeAlloc(allocator, encoded[0 .. encoded.len / 2]));
    std.mem.writeInt(u32, encoded[0..4], @intCast(raw.len - 1), .big);
    try std.testing.expectError(error.Corrupt, decodeAlloc(allocator, encoded));
}
