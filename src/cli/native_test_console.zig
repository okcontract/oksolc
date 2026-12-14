// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

const std = @import("std");

pub const Arg = enum { string, unsigned, signed, address, boolean, bytes, fixed };
pub const Format = struct {
    selector: u32,
    types: [4]Arg = @splat(.unsigned),
    len: u3 = 0,
    fixed_len: u8 = 0,
};

pub fn find(selector: u32) ?Format {
    const index = std.sort.binarySearch(Format, &formats, selector, struct {
        fn compare(key: u32, entry: Format) std.math.Order {
            return std.math.order(key, entry.selector);
        }
    }.compare) orelse return null;
    return formats[index];
}

fn typeName(buffer: []u8, arg: Arg, fixed_len: u8, legacy: bool) []const u8 {
    return switch (arg) {
        .string => "string",
        .unsigned => if (legacy) "uint" else "uint256",
        .signed => if (legacy) "int" else "int256",
        .address => "address",
        .boolean => "bool",
        .bytes => "bytes",
        .fixed => std.mem.print(buffer, "bytes{d}", .{fixed_len}) catch @compileError("Console ABI type exceeds its buffer"),
    };
}

fn selectorFor(name: []const u8, format: Format, legacy: bool) u32 {
    var signature: [96]u8 = undefined;
    @memcpy(signature[0..name.len], name);
    signature[name.len] = '(';
    var length = name.len + 1;
    for (format.types[0..format.len], 0..) |argument, index| {
        if (index != 0) {
            signature[length] = ',';
            length += 1;
        }
        var buffer: [8]u8 = undefined;
        const type_name = typeName(&buffer, argument, format.fixed_len, legacy);
        @memcpy(signature[length..][0..type_name.len], type_name);
        length += type_name.len;
    }
    signature[length] = ')';
    var hash: [32]u8 = undefined;
    std.crypto.hash.sha3.Keccak256.hash(signature[0 .. length + 1], &hash, .{});
    return std.mem.readInt(u32, hash[0..4], .big);
}

const formats = compileFormats();

fn compileFormats() [636]Format {
    @setEvalBranchQuota(35_000_000);
    const general = [_]Arg{ .unsigned, .string, .boolean, .address };
    var result: [636]Format = undefined;
    var index: usize = 0;
    // Forge's log overloads support up to four arguments in any combination
    // of these four ABI types. Named overloads handle the remaining types.
    for (0..5) |len| {
        for (0..(@as(usize, 1) << @intCast(len * 2))) |encoded| {
            var format: Format = .{ .selector = 0, .len = @intCast(len) };
            for (0..len) |argument| format.types[argument] = general[(encoded >> @intCast(argument * 2)) & 3];
            format.selector = selectorFor("log", format, false);
            result[index] = format;
            index += 1;
            // Older forge-std versions hash the raw spelling "uint".
            if (std.mem.findScalar(Arg, format.types[0..len], .unsigned) != null) {
                format.selector = selectorFor("log", format, true);
                result[index] = format;
                index += 1;
            }
        }
    }
    for ([_][]const u8{ "logUint", "logInt", "logString", "logBool", "logAddress", "logBytes", "log" }, [_]Arg{ .unsigned, .signed, .string, .boolean, .address, .bytes, .signed }) |name, argument| {
        var format: Format = .{ .selector = 0, .len = 1 };
        format.types[0] = argument;
        format.selector = selectorFor(name, format, false);
        result[index] = format;
        index += 1;
    }
    for ([_]Arg{ .signed, .bytes }) |argument| {
        var format: Format = .{ .selector = 0, .len = 1 };
        format.types[0] = argument;
        format.selector = selectorFor("log", format, true);
        result[index] = format;
        index += 1;
    }
    for ([_]bool{ false, true }) |legacy| {
        var format: Format = .{ .selector = 0, .len = 2, .types = .{ .string, .signed, .unsigned, .unsigned } };
        format.selector = selectorFor("log", format, legacy);
        result[index] = format;
        index += 1;
    }
    for (1..33) |len| {
        var format: Format = .{ .selector = 0, .len = 1, .fixed_len = @intCast(len) };
        format.types[0] = .fixed;
        var buffer: [12]u8 = undefined;
        const name = std.mem.print(&buffer, "logBytes{d}", .{len}) catch @compileError("Console function name exceeds its buffer");
        format.selector = selectorFor(name, format, false);
        result[index] = format;
        index += 1;
        format.selector = selectorFor("log", format, true);
        result[index] = format;
        index += 1;
    }
    std.debug.assert(index == result.len);
    std.mem.sort(Format, &result, {}, struct {
        fn lessThan(_: void, left: Format, right: Format) bool {
            return left.selector < right.selector;
        }
    }.lessThan);
    for (result[0 .. result.len - 1], result[1..]) |left, right| std.debug.assert(left.selector != right.selector);
    return result;
}

test "console recognizes a string and signed integer" {
    const format = find(0x3ca6268e) orelse return error.MissingConsoleFormat;
    try std.testing.expectEqualSlices(Arg, &.{ .string, .signed }, format.types[0..format.len]);
}
