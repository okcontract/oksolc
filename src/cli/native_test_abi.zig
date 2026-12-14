// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

//! ABI type lookup and bounded calldata generation for local Solidity tests.
const std = @import("std");

pub const Parameter = struct {
    type: []const u8,
    internalType: []const u8 = "",
    components: []const Parameter = &.{},

    fn isEnum(self: Parameter) bool {
        return std.mem.startsWith(u8, self.internalType, "enum ");
    }

    fn consume(self: Parameter, signature: *[]const u8) bool {
        if (!std.mem.startsWith(u8, self.type, "tuple")) return consumePrefix(signature, self.type);
        if (!consumePrefix(signature, "(")) return false;
        for (self.components, 0..) |component, index| {
            if (index != 0 and !consumePrefix(signature, ",")) return false;
            if (!component.consume(signature)) return false;
        }
        return consumePrefix(signature, ")") and consumePrefix(signature, self.type["tuple".len..]);
    }
};

pub fn sameInputTypes(left: []const Parameter, right: []const Parameter) bool {
    if (left.len != right.len) return false;
    for (left, right) |a, b| {
        if (!std.mem.eql(u8, a.type, b.type) or a.isEnum() != b.isEnum()) return false;
        if (!sameInputTypes(a.components, b.components)) return false;
    }
    return true;
}

pub const Entry = struct {
    type: []const u8,
    name: []const u8 = "",
    inputs: []const Parameter = &.{},
    outputs: []const Parameter = &.{},
    stateMutability: []const u8 = "",

    pub fn isMutable(self: Entry) bool {
        return !std.mem.eql(u8, self.stateMutability, "view") and !std.mem.eql(u8, self.stateMutability, "pure");
    }

    pub fn matches(self: Entry, signature: []const u8) bool {
        if (!std.mem.eql(u8, self.type, "function")) return false;
        var rest = signature;
        if (!consumePrefix(&rest, self.name) or !consumePrefix(&rest, "(")) return false;
        for (self.inputs, 0..) |input, index| {
            if (index != 0 and !consumePrefix(&rest, ",")) return false;
            if (!input.consume(&rest)) return false;
        }
        return std.mem.eql(u8, rest, ")");
    }
};

pub fn method(entries: []const Entry, signature: []const u8) ?Entry {
    for (entries) |entry| if (entry.matches(signature)) return entry;
    return null;
}

pub const isInvariant = @import("solidity").standard_json.NativeTestSelection.isInvariant;

fn consumePrefix(value: *[]const u8, prefix: []const u8) bool {
    if (!std.mem.startsWith(u8, value.*, prefix)) return false;
    value.* = value.*[prefix.len..];
    return true;
}

const max_calldata_len = 256 * 1024;
const max_depth = 32;

pub const Shape = struct {
    layout: Layout,
    /// Static values occupy this many inline bytes. Dynamic values use an
    /// offset in the enclosing head and own their body in the tail.
    static_len: ?usize = 32,
    min_len: usize = 32,

    const Layout = union(enum) {
        number: struct { bits: u16, signed: bool = false },
        address,
        boolean,
        fixed_bytes: usize,
        bytes,
        string,
        tuple: []const Shape,
        array: struct { element: *const Shape, len: ?usize },
    };
};

pub const Plan = struct {
    shape: Shape,

    pub const Sample = struct {
        index: u64,
        consecutive_rejects: u32 = 0,

        fn numberBits(self: Sample) u16 {
            return switch (self.index % 8) {
                1 => 8,
                2 => 16,
                3 => 32,
                4 => 64,
                // Keep full-width samples in circulation as we probe small
                // values for tests constrained by vm.assume.
                5, 7 => if (self.consecutive_rejects >= 8) 4 else 256,
                else => 256,
            };
        }
    };

    /// Shapes live in the caller's arena and can be reused across trials.
    pub fn init(arena: std.mem.Allocator, parameters: []const Parameter) !Plan {
        const shape = try tuple(arena, parameters, 0);
        if (shape.min_len > max_calldata_len - 4) return error.FuzzCalldataTooLarge;
        return .{ .shape = shape };
    }

    pub fn calldata(self: Plan, allocator: std.mem.Allocator, selector: [4]u8, random: std.Random, sample: Sample) ![]u8 {
        var output: std.ArrayList(u8) = if (self.shape.static_len) |size|
            try .initCapacity(allocator, selector.len + size)
        else
            .empty;
        errdefer output.deinit(allocator);
        try output.appendSlice(allocator, &selector);
        // Alternate bounded, whole-input samples with the full-width mix.
        // Independent full-width words rarely give valid inputs when a test
        // must add several amounts without overflowing.
        var generator: Generator = .{
            .allocator = allocator,
            .random = random,
            .zero = sample.index == 0,
            .number_bits = sample.numberBits(),
            .remaining = (max_calldata_len - selector.len - self.shape.min_len) / 32 * 32,
        };
        try generator.value(&output, self.shape);
        return output.toOwnedSlice(allocator);
    }
};

pub fn selectorBytes(hex: []const u8) ![4]u8 {
    if (hex.len != 8) return error.InvalidMethodSelector;
    var result: [4]u8 = undefined;
    _ = try std.fmt.hexToBytes(&result, hex);
    return result;
}

pub fn hexData(allocator: std.mem.Allocator, data: []const u8) ![]u8 {
    const digits = "0123456789abcdef";
    const result = try allocator.alloc(u8, 2 + data.len * 2);
    @memcpy(result[0..2], "0x");
    for (data, 0..) |byte, index| {
        result[2 + index * 2] = digits[byte >> 4];
        result[3 + index * 2] = digits[byte & 0xf];
    }
    return result;
}

/// Each test or invariant gets a reproducible stream independent of selection
/// order and of the tests that ran before it.
pub fn streamSeed(seed: u64, source: []const u8, contract: []const u8, signature: []const u8) u64 {
    var hash = std.hash.Wyhash.init(seed);
    for ([_][]const u8{ source, contract, signature }) |part| {
        hash.update(part);
        hash.update(&.{0});
    }
    return hash.final();
}

fn tuple(arena: std.mem.Allocator, parameters: []const Parameter, depth: usize) error{
    OutOfMemory,
    UnsupportedAbiType,
    FuzzCalldataTooLarge,
}!Shape {
    const members = try arena.alloc(Shape, parameters.len);
    var static_len: ?usize = 0;
    var min_len: usize = 0;
    for (parameters, members) |parameter, *member| {
        member.* = try shapeFor(arena, parameter, depth + 1);
        min_len +|= member.min_len +| @as(usize, if (member.static_len == null) 32 else 0);
        static_len = if (static_len != null and member.static_len != null) static_len.? +| member.static_len.? else null;
    }
    return .{ .layout = .{ .tuple = members }, .static_len = static_len, .min_len = min_len };
}

fn shapeFor(arena: std.mem.Allocator, parameter: Parameter, depth: usize) error{
    OutOfMemory,
    UnsupportedAbiType,
    FuzzCalldataTooLarge,
}!Shape {
    if (depth > max_depth) return error.UnsupportedAbiType;
    const name = parameter.type;
    if (std.mem.endsWith(u8, name, "]")) {
        const bracket = std.mem.findScalarLast(u8, name, '[') orelse return error.UnsupportedAbiType;
        const digits = name[bracket + 1 .. name.len - 1];
        const len: ?usize = if (digits.len == 0) null else std.fmt.parseInt(usize, digits, 10) catch return error.UnsupportedAbiType;
        if (len == 0) return error.UnsupportedAbiType;
        var item = parameter;
        item.type = name[0..bracket];
        const element = try arena.create(Shape);
        element.* = try shapeFor(arena, item, depth + 1);
        const count = len orelse 0;
        const min_len = count *| (element.min_len +| @as(usize, if (element.static_len == null) 32 else 0));
        return .{
            .layout = .{ .array = .{ .element = element, .len = len } },
            .static_len = if (len != null and element.static_len != null) count *| element.static_len.? else null,
            .min_len = min_len +| @as(usize, if (len == null) 32 else 0),
        };
    }
    if (std.mem.eql(u8, name, "tuple")) return tuple(arena, parameter.components, depth);
    // The ABI carries an enum's integer width but omits its member count.
    if (parameter.isEnum()) return error.UnsupportedAbiType;
    if (std.mem.eql(u8, name, "address")) return .{ .layout = .address };
    if (std.mem.eql(u8, name, "bool")) return .{ .layout = .boolean };
    if (std.mem.eql(u8, name, "function")) return .{ .layout = .{ .fixed_bytes = 24 } };
    if (std.mem.eql(u8, name, "bytes") or std.mem.eql(u8, name, "string")) return .{
        .layout = if (name[0] == 'b') .bytes else .string,
        .static_len = null,
    };
    if (std.mem.startsWith(u8, name, "bytes")) {
        const count = std.fmt.parseInt(usize, name["bytes".len..], 10) catch return error.UnsupportedAbiType;
        if (count == 0 or count > 32) return error.UnsupportedAbiType;
        return .{ .layout = .{ .fixed_bytes = count } };
    }
    const signed = std.mem.startsWith(u8, name, "int");
    if (signed or std.mem.startsWith(u8, name, "uint")) {
        const prefix_len: usize = if (signed) 3 else 4;
        const digits = name[prefix_len..];
        const width = if (digits.len == 0) 256 else std.fmt.parseInt(u16, digits, 10) catch return error.UnsupportedAbiType;
        if (width == 0 or width > 256 or width % 8 != 0) return error.UnsupportedAbiType;
        return .{ .layout = .{ .number = .{ .bits = width, .signed = signed } } };
    }
    return error.UnsupportedAbiType;
}

const Generator = struct {
    allocator: std.mem.Allocator,
    random: std.Random,
    zero: bool,
    number_bits: u16,
    // The plan has already reserved each head and the shortest legal tails.
    // Nested arrays and byte strings share the remaining encoding budget.
    remaining: usize,

    fn length(self: Generator, limit: usize, small: usize) usize {
        if (self.zero or limit == 0) return 0;
        const bound = switch (self.random.uintLessThan(u8, 8)) {
            0 => limit,
            1, 2 => @min(limit, small * 8),
            else => @min(limit, small),
        };
        return self.random.uintAtMost(usize, bound);
    }

    fn integer(self: Generator, bits: u16, signed: bool) u256 {
        if (self.zero) return 0;
        const mask = if (bits == 256) std.math.maxInt(u256) else (@as(u256, 1) << @as(u8, @intCast(bits))) - 1;
        const high_bit = @as(u256, 1) << @as(u8, @intCast(bits - 1));
        const raw: u256 = switch (self.random.uintLessThan(u8, 12)) {
            0 => 0,
            1 => 1,
            2 => mask,
            3 => high_bit,
            4 => high_bit - 1,
            5 => self.random.int(u8),
            6 => self.random.int(u32),
            else => self.random.int(u256),
        };
        const truncated = raw & mask;
        return if (signed and truncated & high_bit != 0) truncated | ~mask else truncated;
    }

    fn word(self: Generator, output: *std.ArrayList(u8), number: u256) !void {
        const bytes = try output.addManyAsSlice(self.allocator, 32);
        std.mem.writeInt(u256, bytes[0..32], number, .big);
    }

    fn sequence(self: *Generator, output: *std.ArrayList(u8), members: []const Shape, repeated: ?Shape, count: usize) std.mem.Allocator.Error!void {
        var head_len: usize = 0;
        for (0..count) |index| {
            const item = repeated orelse members[index];
            head_len += item.static_len orelse 32;
        }
        // The entire head precedes every dynamic body. Offsets are relative
        // to this head, including for the elements of a dynamic array.
        var tail: std.ArrayList(u8) = .empty;
        defer tail.deinit(self.allocator);
        for (0..count) |index| {
            const item = repeated orelse members[index];
            if (item.static_len != null) {
                try self.value(output, item);
            } else {
                try self.word(output, head_len + tail.items.len);
                try self.value(&tail, item);
            }
        }
        try output.appendSlice(self.allocator, tail.items);
    }

    fn value(self: *Generator, output: *std.ArrayList(u8), shape: Shape) std.mem.Allocator.Error!void {
        switch (shape.layout) {
            .number => |number| try self.word(output, self.integer(@min(number.bits, self.number_bits), number.signed)),
            .address => try self.word(output, self.integer(160, false)),
            .boolean => try self.word(output, @intFromBool(!self.zero and self.random.boolean())),
            .fixed_bytes => |len| {
                const bytes = try output.addManyAsSlice(self.allocator, 32);
                @memset(bytes, 0);
                if (!self.zero) self.random.bytes(bytes[0..len]);
            },
            .bytes, .string => {
                const len = self.length(@min(self.remaining, 8192), 96);
                const padded = std.mem.alignForward(usize, len, 32);
                self.remaining -= padded;
                try self.word(output, len);
                const bytes = try output.addManyAsSlice(self.allocator, padded);
                @memset(bytes[len..], 0);
                if (shape.layout == .string) {
                    for (bytes[0..len]) |*byte| byte.* = ' ' + self.random.uintLessThan(u8, 95);
                } else {
                    self.random.bytes(bytes[0..len]);
                }
            },
            .tuple => |members| try self.sequence(output, members, null, members.len),
            .array => |array| {
                const len = array.len orelse dynamic: {
                    const stride = array.element.min_len +| @as(usize, if (array.element.static_len == null) 32 else 0);
                    const count = self.length(@min(1024, self.remaining / @max(1, stride)), 8);
                    self.remaining -= count * stride;
                    try self.word(output, count);
                    break :dynamic count;
                };
                try self.sequence(output, &.{}, array.element.*, len);
            },
        }
    }
};

test "dynamic fuzz inputs reach longer lengths and share the calldata budget" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const plan = try Plan.init(arena.allocator(), &.{ .{ .type = "uint256[]" }, .{ .type = "bytes" }, .{ .type = "bytes[][]" } });
    var rng = std.Random.DefaultPrng.init(0);
    var longest_array: usize = 0;
    var longest_bytes: usize = 0;
    for (0..128) |index| {
        const data = try plan.calldata(std.testing.allocator, @splat(0), rng.random(), .{ .index = index });
        defer std.testing.allocator.free(data);
        try std.testing.expect(data.len <= max_calldata_len);
        const args = data[4..];
        const a: usize = @intCast(std.mem.readInt(u256, args[0..32], .big));
        const b: usize = @intCast(std.mem.readInt(u256, args[32..64], .big));
        const c: usize = @intCast(std.mem.readInt(u256, args[64..96], .big));
        const count: usize = @intCast(std.mem.readInt(u256, args[a..][0..32], .big));
        const len: usize = @intCast(std.mem.readInt(u256, args[b..][0..32], .big));
        try std.testing.expectEqual(a + 32 + count * 32, b);
        try std.testing.expectEqual(b + 32 + std.mem.alignForward(usize, len, 32), c);
        longest_array = @max(longest_array, count);
        longest_bytes = @max(longest_bytes, len);
    }
    try std.testing.expect(longest_array > 400);
    try std.testing.expect(longest_bytes > 4096);
}
