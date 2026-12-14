// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

//! Decode local JSON fixtures into Solidity return values.
const std = @import("std");
const codec = @import("native_test_codec.zig");
const Arguments = codec.Arguments;
const Value = std.json.Value;

pub const Fixtures = struct {
    arena: std.heap.ArenaAllocator,
    input: ?[]const u8 = null,
    root: Value = .null,

    pub fn deinit(self: *Fixtures) void {
        self.arena.deinit();
    }

    fn document(self: *Fixtures, input: []const u8) !Value {
        if (self.input) |last| if (std.mem.eql(u8, last, input)) return self.root;
        self.input = null;
        _ = self.arena.reset(.retain_capacity);
        const allocator = self.arena.allocator();
        const owned = try allocator.dupe(u8, input);
        const root = std.json.parseFromSliceLeaky(Value, allocator, owned, .{ .parse_numbers = false }) catch |err| switch (err) {
            error.OutOfMemory => return err,
            else => return error.InvalidTestJson,
        };
        self.input = owned;
        self.root = root;
        return root;
    }

    pub fn call(self: *Fixtures, selector: u32, args: Arguments, allocator: std.mem.Allocator, output: *std.ArrayList(u8)) !bool {
        if (selector == signature("parseUint(string)")) {
            try codec.writeWords(allocator, output, &.{try unsigned(try args.dynamic(0))});
            return true;
        }
        const operation = query(selector) orelse return false;
        const root = try self.document(try args.dynamic(0));
        const path = if (operation.root) "$" else try args.dynamic(1);
        const selected = try select(root, path);
        if (operation.kind == .exists) {
            try codec.writeWords(allocator, output, &.{@intFromBool(selected != null)});
            return true;
        }
        if (selected == null and operation.kind == .guess) {
            try codec.writeDynamic(allocator, output, &.{});
            return true;
        }
        const value = selected orelse return error.MissingTestJsonValue;
        var arena = std.heap.ArenaAllocator.init(allocator);
        defer arena.deinit();
        const scratch = arena.allocator();
        const converted = switch (operation.kind) {
            .guess => try infer(scratch, value, 0),
            .typed => try structured(scratch, value, try args.dynamic(if (operation.root) 1 else 2), operation.array),
            .exists => unreachable,
            else => try coerce(scratch, value, operation.kind, operation.array),
        };
        if (operation.kind == .guess or operation.kind == .typed) {
            var encoded: std.ArrayList(u8) = .empty;
            try sequence(scratch, &encoded, &.{converted});
            try codec.writeDynamic(allocator, output, encoded.items);
        } else {
            try sequence(allocator, output, &.{converted});
        }
        return true;
    }
};

const Kind = enum { string, bytes, bytes32, address, boolean, uint, int, exists, guess, typed };
const Query = struct { kind: Kind, array: bool = false, root: bool = false };

fn signature(comptime text: []const u8) u32 {
    return comptime result: {
        @setEvalBranchQuota(300_000);
        var hash: [32]u8 = undefined;
        std.crypto.hash.sha3.Keccak256.hash(text, &hash, .{});
        break :result std.mem.readInt(u32, hash[0..4], .big);
    };
}

fn query(selector: u32) ?Query {
    @setEvalBranchQuota(300_000);
    switch (selector) {
        signature("keyExistsJson(string,string)"), signature("keyExists(string,string)") => return .{ .kind = .exists },
        signature("parseJson(string)") => return .{ .kind = .guess, .root = true },
        signature("parseJson(string,string)") => return .{ .kind = .guess },
        signature("parseJsonType(string,string)") => return .{ .kind = .typed, .root = true },
        signature("parseJsonType(string,string,string)") => return .{ .kind = .typed },
        signature("parseJsonTypeArray(string,string,string)") => return .{ .kind = .typed, .array = true },
        else => {},
    }
    inline for (.{ "String", "Bytes", "Bytes32", "Address", "Bool", "Uint", "Int" }, [_]Kind{ .string, .bytes, .bytes32, .address, .boolean, .uint, .int }) |suffix, kind| {
        if (selector == signature("parseJson" ++ suffix ++ "(string,string)")) return .{ .kind = kind };
        if (selector == signature("parseJson" ++ suffix ++ "Array(string,string)")) return .{ .kind = kind, .array = true };
    }
    return null;
}

fn select(root: Value, path: []const u8) !?Value {
    var rest = if (std.mem.startsWith(u8, path, "$")) path[1..] else path;
    if (std.mem.eql(u8, rest, ".")) return root;
    var value = root;
    while (rest.len != 0) {
        switch (rest[0]) {
            '.' => {
                rest = rest[1..];
                const end = std.mem.findAny(u8, rest, ".[") orelse rest.len;
                if (end == 0) return error.InvalidTestJsonPath;
                value = lookup(value, rest[0..end]) orelse return null;
                rest = rest[end..];
            },
            '[' => {
                if (rest.len < 3) return error.InvalidTestJsonPath;
                const quote = rest[1];
                if (quote == '\'' or quote == '"') {
                    const end = std.mem.findScalarPos(u8, rest, 2, quote) orelse return error.InvalidTestJsonPath;
                    if (end + 1 >= rest.len or rest[end + 1] != ']') return error.InvalidTestJsonPath;
                    value = lookup(value, rest[2..end]) orelse return null;
                    rest = rest[end + 2 ..];
                } else {
                    const end = std.mem.findScalar(u8, rest, ']') orelse return error.InvalidTestJsonPath;
                    const index = std.fmt.parseInt(usize, rest[1..end], 10) catch return error.InvalidTestJsonPath;
                    if (value != .array or index >= value.array.items.len) return null;
                    value = value.array.items[index];
                    rest = rest[end + 1 ..];
                }
            },
            else => return error.InvalidTestJsonPath,
        }
    }
    return value;
}

fn lookup(value: Value, key: []const u8) ?Value {
    return if (value == .object) value.object.get(key) else null;
}

const Abi = union(enum) {
    word: u256,
    blob: []const u8,
    list: []const Abi,
    tuple: []const Abi,

    fn staticLength(self: Abi) ?usize {
        switch (self) {
            .word => return 32,
            .blob, .list => return null,
            .tuple => |fields| {
                var length: usize = 0;
                for (fields) |field| length += field.staticLength() orelse return null;
                return length;
            },
        }
    }

    fn writeStatic(self: Abi, buffer: []u8) void {
        switch (self) {
            .word => |word| std.mem.writeInt(u256, buffer[0..32], word, .big),
            .tuple => |fields| {
                var cursor: usize = 0;
                for (fields) |field| {
                    const size = field.staticLength().?;
                    field.writeStatic(buffer[cursor..][0..size]);
                    cursor += size;
                }
            },
            else => unreachable,
        }
    }

    fn writeDynamic(self: Abi, allocator: std.mem.Allocator, output: *std.ArrayList(u8)) error{OutOfMemory}!void {
        switch (self) {
            .word => unreachable,
            .blob => |bytes| {
                try codec.writeWords(allocator, output, &.{bytes.len});
                try codec.writePadded(allocator, output, bytes);
            },
            .list => |items| {
                try codec.writeWords(allocator, output, &.{items.len});
                try sequence(allocator, output, items);
            },
            .tuple => |fields| try sequence(allocator, output, fields),
        }
    }
};

fn sequence(allocator: std.mem.Allocator, output: *std.ArrayList(u8), fields: []const Abi) error{OutOfMemory}!void {
    const start = output.items.len;
    var size: usize = 0;
    for (fields) |field| size += field.staticLength() orelse 32;
    try output.resize(allocator, start + size);
    var cursor = start;
    for (fields) |field| {
        if (field.staticLength()) |length| {
            field.writeStatic(output.items[cursor..][0..length]);
            cursor += length;
        } else {
            std.mem.writeInt(u256, output.items[cursor..][0..32], output.items.len - start, .big);
            try field.writeDynamic(allocator, output);
            cursor += 32;
        }
    }
}

fn unsigned(input: []const u8) !u256 {
    return std.fmt.parseInt(u256, input, 0) catch error.InvalidTestJsonValue;
}

fn signed(input: []const u8) !u256 {
    const n = std.fmt.parseInt(i256, input, 0) catch return error.InvalidTestJsonValue;
    return @bitCast(n);
}

fn numberText(value: Value) ![]const u8 {
    return switch (value) {
        .string, .number_string => |text| text,
        else => error.InvalidTestJsonValue,
    };
}

fn hex(allocator: std.mem.Allocator, text: []const u8) ![]const u8 {
    const data = if (std.mem.startsWith(u8, text, "0x")) text[2..] else text;
    const bytes = try allocator.alloc(u8, (data.len + 1) / 2);
    if (data.len % 2 != 0) {
        bytes[0] = std.fmt.charToDigit(data[0], 16) catch return error.InvalidTestJsonValue;
        _ = std.fmt.hexToBytes(bytes[1..], data[1..]) catch return error.InvalidTestJsonValue;
    } else {
        _ = std.fmt.hexToBytes(bytes, data) catch return error.InvalidTestJsonValue;
    }
    return bytes;
}

fn byteWord(bytes: []const u8, left_aligned: bool) u256 {
    var slot: [32]u8 = @splat(0);
    const offset = if (left_aligned) 0 else slot.len - bytes.len;
    @memcpy(slot[offset..][0..bytes.len], bytes);
    return std.mem.readInt(u256, &slot, .big);
}

fn coerce(allocator: std.mem.Allocator, value: Value, kind: Kind, is_array: bool) error{ OutOfMemory, InvalidTestJsonValue }!Abi {
    if (is_array) {
        if (value != .array) return error.InvalidTestJsonValue;
        const items = try allocator.alloc(Abi, value.array.items.len);
        for (items, value.array.items) |*item, json| item.* = try coerce(allocator, json, kind, false);
        return .{ .list = items };
    }
    return switch (kind) {
        .string => if (value == .string) .{ .blob = value.string } else error.InvalidTestJsonValue,
        .uint => .{ .word = try unsigned(try numberText(value)) },
        .int => .{ .word = try signed(try numberText(value)) },
        .boolean => .{ .word = @intFromBool(switch (value) {
            .bool => |b| b,
            .string => |s| if (std.mem.eql(u8, s, "true")) true else if (std.mem.eql(u8, s, "false")) false else return error.InvalidTestJsonValue,
            else => return error.InvalidTestJsonValue,
        }) },
        .bytes, .bytes32, .address => decoded: {
            if (value != .string) return error.InvalidTestJsonValue;
            const bytes = try hex(allocator, value.string);
            if (kind == .bytes) break :decoded .{ .blob = bytes };
            if (kind == .address and bytes.len != 20 or bytes.len > 32) return error.InvalidTestJsonValue;
            break :decoded .{ .word = byteWord(bytes, kind == .bytes32) };
        },
        else => unreachable,
    };
}

fn infer(allocator: std.mem.Allocator, value: Value, depth: u8) error{ OutOfMemory, InvalidTestJsonValue }!Abi {
    if (depth == 64) return error.InvalidTestJsonValue;
    return switch (value) {
        .null => .{ .word = 0 },
        .bool => |b| .{ .word = @intFromBool(b) },
        .number_string => |text| .{ .word = unsigned(text) catch try signed(text) },
        .string => |text| inferred: {
            if (std.mem.startsWith(u8, text, "0x")) {
                const decoded: ?[]const u8 = hex(allocator, text) catch |err| switch (err) {
                    error.InvalidTestJsonValue => null,
                    error.OutOfMemory => return err,
                };
                if (decoded) |bytes| break :inferred switch (bytes.len) {
                    20, 32 => .{ .word = byteWord(bytes, false) },
                    else => .{ .blob = bytes },
                };
            }
            if (std.fmt.parseInt(i256, text, 10) catch null) |n| {
                if (std.math.cast(i64, n) == null) break :inferred .{ .word = @bitCast(n) };
            }
            if (std.fmt.parseInt(u256, text, 10) catch null) |n| {
                if (std.math.cast(u64, n) == null) break :inferred .{ .word = n };
            }
            break :inferred .{ .blob = text };
        },
        .array => |array| array: {
            const items = try allocator.alloc(Abi, array.items.len);
            for (items, array.items) |*item, json| item.* = try infer(allocator, json, depth + 1);
            break :array .{ .list = items };
        },
        .object => |map| object: {
            const keys = try allocator.dupe([]const u8, map.keys());
            std.mem.sort([]const u8, keys, {}, struct {
                fn lessThan(_: void, lhs: []const u8, rhs: []const u8) bool {
                    return std.mem.order(u8, lhs, rhs) == .lt;
                }
            }.lessThan);
            const fields = try allocator.alloc(Abi, keys.len);
            for (keys, fields) |key, *field| field.* = try infer(allocator, map.get(key).?, depth + 1);
            break :object .{ .tuple = fields };
        },
        else => error.InvalidTestJsonValue,
    };
}

const Field = struct { name: []const u8, kind: Kind, array: bool };

fn structured(allocator: std.mem.Allocator, value: Value, description: []const u8, is_array: bool) !Abi {
    const start = std.mem.findScalar(u8, description, '(') orelse return error.InvalidTestJsonType;
    if (start == 0 or !std.mem.endsWith(u8, description, ")")) return error.InvalidTestJsonType;
    var parts = std.mem.splitScalar(u8, description[start + 1 .. description.len - 1], ',');
    var fields: std.ArrayList(Field) = .empty;
    defer fields.deinit(allocator);
    while (parts.next()) |part| {
        var tokens = std.mem.tokenizeAny(u8, part, " \t\r\n");
        const type_name = tokens.next() orelse return error.InvalidTestJsonType;
        const field_name = tokens.next() orelse return error.InvalidTestJsonType;
        if (tokens.next() != null) return error.InvalidTestJsonType;
        const array = std.mem.endsWith(u8, type_name, "[]");
        const base = if (array) type_name[0 .. type_name.len - 2] else type_name;
        const kind = if (std.mem.eql(u8, base, "uint256")) .uint else if (std.mem.eql(u8, base, "int256")) .int else if (std.mem.eql(u8, base, "bool")) .boolean else std.meta.stringToEnum(Kind, base) orelse return error.InvalidTestJsonType;
        switch (kind) {
            .uint, .int, .boolean, .string, .address, .bytes, .bytes32 => {},
            else => return error.InvalidTestJsonType,
        }
        try fields.append(allocator, .{ .name = field_name, .kind = kind, .array = array });
    }
    if (!is_array) return convertFields(allocator, value, fields.items);
    if (value != .array) return error.InvalidTestJsonValue;
    const items = try allocator.alloc(Abi, value.array.items.len);
    for (items, value.array.items) |*item, json| item.* = try convertFields(allocator, json, fields.items);
    return .{ .list = items };
}

fn convertFields(allocator: std.mem.Allocator, value: Value, fields: []const Field) !Abi {
    if (value != .object or value.object.count() != fields.len) return error.InvalidTestJsonValue;
    const items = try allocator.alloc(Abi, fields.len);
    for (fields, items) |field, *item| {
        const json = value.object.get(field.name) orelse return error.InvalidTestJsonValue;
        item.* = try coerce(allocator, json, field.kind, field.array);
    }
    return .{ .tuple = items };
}

test "fixture values resolve dotted, indexed and quoted keys and encode dynamic tuples" {
    var fixtures: Fixtures = .{ .arena = .init(std.testing.allocator) };
    defer fixtures.deinit();
    const root = try fixtures.document("{\"a.b\":{\"list\":[{\"n\":7,\"body\":\"0x0102\"}]}}");
    const row = (try select(root, "$['a.b'].list[0]")).?;
    try std.testing.expect((try select(root, "$['a.b'].list[1]")) == null);
    try std.testing.expect(query(signature("parseJsonBytes(string,string)")).?.kind == .bytes);
    var output: std.ArrayList(u8) = .empty;
    defer output.deinit(std.testing.allocator);
    const value = try infer(fixtures.arena.allocator(), row, 0);
    try sequence(std.testing.allocator, &output, &.{value});
    const args: Arguments = .{ .data = output.items };
    try std.testing.expectEqual(@as(u256, 32), try args.number(0));
    const tuple: Arguments = .{ .data = try args.tail(0) };
    try std.testing.expectEqual(@as(u256, 7), try tuple.number(1));
    try std.testing.expectEqualSlices(u8, &.{ 1, 2 }, try tuple.dynamic(0));
}
