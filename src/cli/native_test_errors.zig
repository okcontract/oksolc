// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

const std = @import("std");
const abi = @import("native_test_abi.zig");
const artifacts = @import("native_test_artifacts.zig");
const Parameter = abi.Parameter;

pub const Definition = struct {
    signature: []const u8,
    entry: abi.Entry,

    pub fn formatRevert(self: Definition, allocator: std.mem.Allocator, payload: []const u8) ![]const u8 {
        // Keep diagnostics bounded even when a contract returns a large array.
        if (payload.len > 16 * 1024) return allocator.print("reverted with {s} ({} bytes)", .{ self.signature, payload.len });
        var text: std.Io.Writer.Allocating = .init(allocator);
        defer text.deinit();
        const writer = &text.writer;
        try writer.print("{s}(", .{self.entry.name});
        var decoder: Decoder = .{ .writer = writer };
        const consumed = decoder.sequence(self.entry.inputs, null, self.entry.inputs.len, payload) catch |err| switch (err) {
            error.InvalidAbi => return allocator.print("reverted with {s} (invalid error data)", .{self.signature}),
            error.WriteFailed => return error.OutOfMemory,
        };
        if (consumed != payload.len) return allocator.print("reverted with {s} (invalid error data)", .{self.signature});
        try writer.writeByte(')');
        return text.toOwnedSlice();
    }
};

// A null entry denotes a collision between distinct canonical signatures.
pub const Index = std.AutoHashMapUnmanaged(u32, ?Definition);

pub fn indexCatalog(arena: std.mem.Allocator, catalog: artifacts.Catalog) !Index {
    var index: Index = .empty;
    errdefer index.deinit(arena);
    var signature: std.Io.Writer.Allocating = .init(arena);
    defer signature.deinit();
    for (catalog.records) |record| for (record.artifact.abi) |entry| {
        if (!std.mem.eql(u8, entry.type, "error")) continue;
        signature.writer.end = 0;
        try signature.writer.writeAll(entry.name);
        try signatureTypes(&signature.writer, entry.inputs);
        const bytes = signature.written();
        var hash: [32]u8 = undefined;
        std.crypto.hash.sha3.Keccak256.hash(bytes, &hash, .{});
        const existing = try index.getOrPut(arena, std.mem.readInt(u32, hash[0..4], .big));
        if (!existing.found_existing) {
            existing.value_ptr.* = .{ .entry = entry, .signature = try arena.dupe(u8, bytes) };
        } else if (existing.value_ptr.*) |previous| {
            if (!std.mem.eql(u8, bytes, previous.signature)) existing.value_ptr.* = null;
        }
    };
    return index;
}

fn signatureTypes(writer: *std.Io.Writer, inputs: []const Parameter) std.Io.Writer.Error!void {
    try writer.writeByte('(');
    for (inputs, 0..) |input, i| {
        if (i != 0) try writer.writeByte(',');
        if (std.mem.cutPrefix(u8, input.type, "tuple")) |suffix| {
            try signatureTypes(writer, input.components);
            try writer.writeAll(suffix);
        } else try writer.writeAll(input.type);
    }
    try writer.writeByte(')');
}

const Error = error{ InvalidAbi, WriteFailed };

fn word(data: []const u8) Error!u256 {
    if (data.len < 32) return error.InvalidAbi;
    return std.mem.readInt(u256, data[0..32], .big);
}

const Array = struct { child: Parameter, len: ?usize };

fn arrayType(param: Parameter) Error!?Array {
    if (!std.mem.endsWith(u8, param.type, "]")) return null;
    const bracket = std.mem.findScalarLast(u8, param.type, '[') orelse return error.InvalidAbi;
    const digits = param.type[bracket + 1 .. param.type.len - 1];
    var child = param;
    child.type = param.type[0..bracket];
    return .{ .child = child, .len = if (digits.len == 0) null else std.fmt.parseInt(usize, digits, 10) catch return error.InvalidAbi };
}

fn staticSize(param: Parameter) Error!?usize {
    if (try arrayType(param)) |array| {
        const count = array.len orelse return null;
        const size = try staticSize(array.child) orelse return null;
        return std.math.mul(usize, size, count) catch error.InvalidAbi;
    }
    if (std.mem.eql(u8, param.type, "tuple")) {
        var total: usize = 0;
        for (param.components) |item| total = std.math.add(usize, total, try staticSize(item) orelse return null) catch return error.InvalidAbi;
        return total;
    }
    return if (std.mem.eql(u8, param.type, "bytes") or std.mem.eql(u8, param.type, "string")) null else 32;
}

const Decoder = struct {
    writer: *std.Io.Writer,
    remaining_values: usize = 4096,

    // Solidity emits canonical ABI tails in parameter order. Validate each
    // offset before following it so overlapping tails cannot expand the output.
    fn sequence(self: *Decoder, params: []const Parameter, repeated: ?Parameter, count: usize, data: []const u8) Error!usize {
        if (count > self.remaining_values) return error.InvalidAbi;
        self.remaining_values -= count;
        var tail: usize = 0;
        for (0..count) |i| {
            const size = try staticSize(repeated orelse params[i]) orelse 32;
            if (size > data.len - tail) return error.InvalidAbi;
            tail += size;
        }
        var head: usize = 0;
        for (0..count) |i| {
            if (i != 0) try self.writer.writeAll(", ");
            const param = repeated orelse params[i];
            if (try staticSize(param)) |size| {
                if (try self.value(param, data[head..][0..size]) != size) return error.InvalidAbi;
                head += size;
            } else {
                if (try word(data[head..]) != tail) return error.InvalidAbi;
                tail += try self.value(param, data[tail..]);
                head += 32;
            }
        }
        return tail;
    }

    fn value(self: *Decoder, param: Parameter, data: []const u8) Error!usize {
        if (try arrayType(param)) |array| {
            const count = array.len orelse std.math.cast(usize, try word(data)) orelse return error.InvalidAbi;
            const prefix: usize = if (array.len == null) 32 else 0;
            try self.writer.writeByte('[');
            const used = try self.sequence(&.{}, array.child, count, data[prefix..]);
            try self.writer.writeByte(']');
            return prefix + used;
        }
        const name = param.type;
        if (std.mem.eql(u8, name, "tuple")) {
            try self.writer.writeByte('(');
            const used = try self.sequence(param.components, null, param.components.len, data);
            try self.writer.writeByte(')');
            return used;
        }
        const n = try word(data);
        if (std.mem.eql(u8, name, "bytes") or std.mem.eql(u8, name, "string")) {
            if (n > data.len - 32) return error.InvalidAbi;
            const len: usize = @intCast(n);
            const end = 32 + std.mem.alignForward(usize, len, 32);
            if (end > data.len or !std.mem.allEqual(u8, data[32 + len .. end], 0)) return error.InvalidAbi;
            const bytes = data[32..][0..len];
            if (std.mem.eql(u8, name, "string") and std.unicode.utf8ValidateSlice(bytes)) {
                try std.json.Stringify.value(bytes, .{}, self.writer);
            } else try self.writer.print("0x{x}", .{bytes});
            return end;
        }
        if (std.mem.eql(u8, name, "address")) {
            if (n > std.math.maxInt(u160)) return error.InvalidAbi;
            try self.writer.print("0x{x:0>40}", .{n});
        } else if (std.mem.eql(u8, name, "bool")) {
            if (n > 1) return error.InvalidAbi;
            try self.writer.writeAll(if (n == 0) "false" else "true");
        } else if (std.mem.startsWith(u8, name, "uint") or std.mem.startsWith(u8, name, "int")) {
            const signed = name[0] == 'i';
            const bits = std.fmt.parseInt(u16, name[if (signed) @as(usize, 3) else 4..], 10) catch return error.InvalidAbi;
            if (bits == 0 or bits > 256 or bits % 8 != 0) return error.InvalidAbi;
            if (signed) {
                const number: i256 = @bitCast(n);
                const shift: u8 = @intCast(256 - bits);
                if ((number << shift) >> shift != number) return error.InvalidAbi;
                try self.writer.print("{d}", .{number});
            } else {
                if (bits < 256 and n >> @as(u8, @intCast(bits)) != 0) return error.InvalidAbi;
                try self.writer.print("{d}", .{n});
            }
        } else {
            const len: usize = if (std.mem.eql(u8, name, "function")) 24 else if (std.mem.cutPrefix(u8, name, "bytes")) |digits|
                std.fmt.parseInt(usize, digits, 10) catch return error.InvalidAbi
            else
                return error.InvalidAbi;
            if (len == 0 or len > 32 or !std.mem.allEqual(u8, data[len..32], 0)) return error.InvalidAbi;
            try self.writer.print("0x{x}", .{data[0..len]});
        }
        return 32;
    }
};

test "decode scalar custom errors and validate the argument widths" {
    const def: Definition = .{
        .signature = "Denied(address,int8,bool,bytes2)",
        .entry = .{ .type = "error", .name = "Denied", .inputs = &.{
            .{ .type = "address" }, .{ .type = "int8" }, .{ .type = "bool" }, .{ .type = "bytes2" },
        } },
    };
    var data: [128]u8 = @splat(0);
    data[31] = 0xef;
    @memset(data[32..64], 0xff);
    data[95] = 1;
    @memcpy(data[96..98], &[_]u8{ 0xab, 0xcd });
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    try std.testing.expectEqualStrings("Denied(0x00000000000000000000000000000000000000ef, -1, true, 0xabcd)", try def.formatRevert(arena.allocator(), &data));
    data[32] = 0;
    try std.testing.expectEqualStrings("reverted with Denied(address,int8,bool,bytes2) (invalid error data)", try def.formatRevert(arena.allocator(), &data));
}

test "decode canonical dynamic tuple arrays and reject overlapping tails" {
    const def: Definition = .{
        .signature = "Batch((uint256,string)[])",
        .entry = .{ .type = "error", .name = "Batch", .inputs = &.{.{ .type = "tuple[]", .components = &.{ .{ .type = "uint256" }, .{ .type = "string" } } }} },
    };
    var data: [7 * 32]u8 = @splat(0);
    for ([_]u8{ 32, 1, 32, 7, 64, 3 }, 0..) |n, i| data[(i + 1) * 32 - 1] = n;
    @memcpy(data[192..195], "a\nb");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    try std.testing.expectEqualStrings("Batch([(7, \"a\\nb\")])", try def.formatRevert(arena.allocator(), &data));
    data[95] = 0;
    try std.testing.expectEqualStrings("reverted with Batch((uint256,string)[]) (invalid error data)", try def.formatRevert(arena.allocator(), &data));
}

test "shared ABI errors resolve once and colliding signatures stay ambiguous" {
    const first: artifacts.Artifact = .{ .abi = &.{
        .{ .type = "error", .name = "burn", .inputs = &.{.{ .type = "uint256" }} },
        .{ .type = "error", .name = "PolicyThresholdUnsatisfiable", .inputs = &.{ .{ .type = "bytes32" }, .{ .type = "uint256" }, .{ .type = "uint256" } } },
    } };
    const other: artifacts.Artifact = .{ .abi = &.{
        .{ .type = "error", .name = "collate_propagate_storage", .inputs = &.{.{ .type = "bytes16" }} },
    } };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const index = try indexCatalog(arena.allocator(), .{ .records = &.{
        .{ .source = "A.sol", .name = "A", .artifact = &first },
        .{ .source = "B.sol", .name = "B", .artifact = &first },
        .{ .source = "C.sol", .name = "C", .artifact = &other },
    } });
    try std.testing.expectEqual(@as(u32, 2), index.count());
    try std.testing.expect(index.get(0x42966c68).? == null);
    try std.testing.expectEqualStrings("PolicyThresholdUnsatisfiable(bytes32,uint256,uint256)", index.get(0x97c8f386).?.?.signature);
}
