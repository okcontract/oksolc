// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

//! Translate Solidity invariant target declarations into callable ABI plans.
const std = @import("std");
const evm = @import("okevm");
const abi = @import("native_test_abi.zig");
const artifacts = @import("native_test_artifacts.zig");

pub const Options = struct {
    runs: u32 = 256,
    depth: u32 = 500,
    fail_on_revert: bool = false,
};

pub const Getter = enum {
    targetContracts,
    excludeContracts,
    targetSenders,
    excludeSenders,
    targetSelectors,
    excludeSelectors,
    targetArtifacts,
    excludeArtifacts,
    targetArtifactSelectors,
    targetInterfaces,

    pub fn signature(comptime self: Getter) []const u8 {
        return @tagName(self) ++ "()";
    }
};

const Selector = [4]u8;
const AtAddress = struct { address: u160, selectors: []const Selector };
const ForArtifact = struct { name: []const u8, selectors: []const Selector };
const Interface = struct { address: u160, artifacts: []const []const u8 };

pub const Filters = struct {
    targets: []const u160 = &.{},
    excluded_targets: []const u160 = &.{},
    senders: []const u160 = &.{},
    excluded_senders: []const u160 = &.{},
    selectors: []const AtAddress = &.{},
    excluded_selectors: []const AtAddress = &.{},
    artifact_names: []const []const u8 = &.{},
    excluded_artifacts: []const []const u8 = &.{},
    artifact_selectors: []const ForArtifact = &.{},
    interfaces: []const Interface = &.{},

    pub fn read(self: *Filters, arena: std.mem.Allocator, getter: Getter, output: []const u8) !void {
        const vector = try (Words{ .data = output }).reference(0, 32);
        switch (getter) {
            .targetContracts => self.targets = try vector.addresses(arena),
            .excludeContracts => self.excluded_targets = try vector.addresses(arena),
            .targetSenders => self.senders = try vector.addresses(arena),
            .excludeSenders => self.excluded_senders = try vector.addresses(arena),
            .targetSelectors => self.selectors = try vector.addressSelectors(arena),
            .excludeSelectors => self.excluded_selectors = try vector.addressSelectors(arena),
            .targetArtifacts => self.artifact_names = try vector.strings(arena),
            .excludeArtifacts => self.excluded_artifacts = try vector.strings(arena),
            .targetArtifactSelectors => {
                const elements = try vector.elements();
                const entries = try arena.alloc(ForArtifact, elements.len);
                for (entries, 0..) |*entry, index| {
                    const tuple = try elements.words.reference(index, elements.len * 32);
                    entry.* = .{
                        .name = try (try tuple.reference(0, 64)).string(arena),
                        .selectors = try (try tuple.reference(1, 64)).selectors(arena),
                    };
                }
                self.artifact_selectors = entries;
            },
            .targetInterfaces => {
                const elements = try vector.elements();
                const entries = try arena.alloc(Interface, elements.len);
                for (entries, 0..) |*entry, index| {
                    const tuple = try elements.words.reference(index, elements.len * 32);
                    entry.* = .{
                        .address = try tuple.address(0),
                        .artifacts = try (try tuple.reference(1, 64)).strings(arena),
                    };
                }
                self.interfaces = entries;
            },
        }
    }

    fn artifactListed(record: artifacts.Record, names: []const []const u8) bool {
        for (names) |name| if (record.matches(name)) return true;
        return false;
    }

    fn includes(self: Filters, suite: u160, address: u160, record: artifacts.Record, selector: Selector, explicit_interface: bool) bool {
        var has_explicit = false;
        for (self.selectors) |selection| {
            if (selection.address != address) continue;
            has_explicit = true;
            if (contains(Selector, selection.selectors, selector)) return true;
        }
        if (has_explicit) return false;
        if (explicit_interface) return true;
        for (self.excluded_selectors) |selection|
            if (selection.address == address and contains(Selector, selection.selectors, selector)) return false;
        var artifact_with_selectors = false;
        for (self.artifact_selectors) |selection| {
            if (!record.matches(selection.name)) continue;
            artifact_with_selectors = true;
            if (contains(Selector, selection.selectors, selector)) return true;
        }
        if (artifact_with_selectors) return false;
        if (contains(u160, self.excluded_targets, address) or artifactListed(record, self.excluded_artifacts)) return false;
        if (contains(u160, self.targets, address) or artifactListed(record, self.artifact_names)) return true;
        return address != suite and self.targets.len == 0 and self.artifact_names.len == 0 and self.artifact_selectors.len == 0;
    }

    pub fn plan(self: Filters, arena: std.mem.Allocator, world: *evm.World, catalog: artifacts.Catalog, suite: u160) !Campaign {
        for (self.targets) |address| {
            if (world.getCode(address).len == 0) return error.UnknownInvariantTarget;
        }
        for (self.selectors) |selection| {
            if (world.getCode(selection.address).len == 0) return error.UnknownInvariantTarget;
        }
        for (self.artifact_names) |name| _ = try catalog.lookup(name);
        for (self.artifact_selectors) |selection| _ = try catalog.lookup(selection.name);

        var calls: std.ArrayList(Action) = .empty;
        errdefer calls.deinit(arena);
        var methods: std.ArrayList(Method) = .empty;
        defer methods.deinit(arena);
        var alternate: std.ArrayList(Method) = .empty;
        defer alternate.deinit(arena);
        var accounts = world.accounts.iterator();
        while (accounts.next()) |account| {
            const target = account.key_ptr.*;
            const code = world.getCode(target);
            if (code.len == 0 or self.hasInterface(target)) continue;
            var deployments = catalog.deployed(code);
            const record = deployments.next() orelse {
                if (contains(u160, self.targets, target)) return error.UnknownInvariantTarget;
                for (self.selectors) |selection| {
                    if (selection.address == target) return error.UnknownInvariantTarget;
                }
                continue;
            };
            try self.selectMethods(arena, &methods, suite, target, record, false);
            // Bytecode without metadata can match more than one artifact.
            // Resolve the address only if the filtered actions agree.
            if (deployments.next()) |second| {
                std.mem.sort(Method, methods.items, {}, Method.lessThan);
                var candidate = second;
                while (true) {
                    try self.selectMethods(arena, &alternate, suite, target, candidate, false);
                    std.mem.sort(Method, alternate.items, {}, Method.lessThan);
                    if (!Method.sameActions(methods.items, alternate.items)) return error.AmbiguousInvariantTarget;
                    candidate = deployments.next() orelse break;
                }
            }
            for (methods.items) |method| try calls.append(arena, try method.action(arena, target));
        }
        for (self.interfaces) |entry| {
            if (world.getCode(entry.address).len == 0) return error.UnknownInvariantTarget;
            for (entry.artifacts) |name| {
                const record = try catalog.lookup(name);
                try self.selectMethods(arena, &methods, suite, entry.address, record, true);
                for (methods.items) |method| {
                    if (!hasAction(calls.items, entry.address, method.selector))
                        try calls.append(arena, try method.action(arena, entry.address));
                }
            }
        }
        if (calls.items.len == 0) return error.NoInvariantTargets;
        for (self.selectors) |selection| {
            for (selection.selectors) |selector| {
                if (!hasAction(calls.items, selection.address, selector)) return error.UnknownInvariantSelector;
            }
        }
        std.mem.sort(Action, calls.items, {}, Action.lessThan);
        var senders: std.ArrayList(u160) = .empty;
        errdefer senders.deinit(arena);
        for (self.senders) |address| {
            if (!contains(u160, self.excluded_senders, address)) try senders.append(arena, address);
        }
        if (self.senders.len != 0 and senders.items.len == 0) return error.NoInvariantSenders;
        return .{ .actions = calls.items, .senders = senders.items, .excluded_senders = self.excluded_senders };
    }

    fn hasInterface(self: Filters, target: u160) bool {
        for (self.interfaces) |entry| if (entry.address == target) return true;
        return false;
    }

    fn selectMethods(self: Filters, arena: std.mem.Allocator, selected: *std.ArrayList(Method), suite: u160, target: u160, record: artifacts.Record, explicit_interface: bool) !void {
        selected.clearRetainingCapacity();
        var methods = record.artifact.evm.methodIdentifiers.map.iterator();
        while (methods.next()) |method| {
            const signature = method.key_ptr.*;
            const selector = try abi.selectorBytes(method.value_ptr.*);
            if (!self.includes(suite, target, record, selector, explicit_interface)) continue;
            const entry = abi.method(record.artifact.abi, signature) orelse return error.InvalidInvariantAbi;
            if (!entry.isMutable()) continue;
            if (target == suite and (std.mem.startsWith(u8, entry.name, "test") or
                abi.isInvariant(entry.name) or
                std.mem.eql(u8, entry.name, "setUp") or std.mem.eql(u8, entry.name, "afterInvariant"))) continue;
            try selected.append(arena, .{ .selector = selector, .inputs = entry.inputs });
        }
    }
};

const Method = struct {
    selector: Selector,
    inputs: []const abi.Parameter,

    fn lessThan(_: void, left: Method, right: Method) bool {
        return std.mem.order(u8, &left.selector, &right.selector) == .lt;
    }

    fn sameActions(left: []const Method, right: []const Method) bool {
        if (left.len != right.len) return false;
        for (left, right) |a, b| {
            if (!std.mem.eql(u8, &a.selector, &b.selector) or !abi.sameInputTypes(a.inputs, b.inputs)) return false;
        }
        return true;
    }

    fn action(self: Method, arena: std.mem.Allocator, target: u160) !Action {
        return .{ .target = target, .selector = self.selector, .inputs = try abi.Plan.init(arena, self.inputs) };
    }
};

fn hasAction(calls: []const Action, target: u160, selector: Selector) bool {
    for (calls) |call| {
        if (call.target == target and std.mem.eql(u8, &call.selector, &selector)) return true;
    }
    return false;
}

pub const Action = struct {
    target: u160,
    selector: Selector,
    inputs: abi.Plan,

    fn lessThan(_: void, left: Action, right: Action) bool {
        if (left.target != right.target) return left.target < right.target;
        return std.mem.order(u8, &left.selector, &right.selector) == .lt;
    }
};

pub const Campaign = struct {
    actions: []const Action,
    senders: []const u160,
    excluded_senders: []const u160,

    pub fn sender(self: Campaign, random: std.Random) u160 {
        if (self.senders.len != 0) return self.senders[random.uintLessThan(usize, self.senders.len)];
        while (true) {
            const candidate = random.int(u160);
            if (!contains(u160, self.excluded_senders, candidate)) return candidate;
        }
    }
};

fn contains(comptime T: type, list: []const T, value: T) bool {
    for (list) |item| if (std.meta.eql(item, value)) return true;
    return false;
}

/// Returned offsets are checked before taking a slice. Arrays of dynamic
/// tuples and strings use the head after the length word as their offset base.
const Words = struct {
    data: []const u8,
    const Invalid = error{InvalidInvariantTargetData};
    const Vector = struct { words: Words, len: usize };

    fn slot(self: Words, index: usize) Invalid!*const [32]u8 {
        if (index >= self.data.len / 32) return error.InvalidInvariantTargetData;
        return self.data[index * 32 ..][0..32];
    }

    fn number(self: Words, index: usize) Invalid!u256 {
        return std.mem.readInt(u256, try self.slot(index), .big);
    }

    fn address(self: Words, index: usize) Invalid!u160 {
        return std.math.cast(u160, try self.number(index)) orelse error.InvalidInvariantTargetData;
    }

    fn reference(self: Words, index: usize, min_offset: usize) Invalid!Words {
        const offset = try self.number(index);
        if (offset < min_offset or offset % 32 != 0 or offset > self.data.len - 32)
            return error.InvalidInvariantTargetData;
        return .{ .data = self.data[@intCast(offset)..] };
    }

    fn elements(self: Words) Invalid!Vector {
        const count = try self.number(0);
        const words = self.data[32..];
        if (count > words.len / 32) return error.InvalidInvariantTargetData;
        return .{ .words = .{ .data = words }, .len = @intCast(count) };
    }

    fn addresses(self: Words, arena: std.mem.Allocator) ![]const u160 {
        const vector = try self.elements();
        const result = try arena.alloc(u160, vector.len);
        for (result, 0..) |*entry, index| entry.* = try vector.words.address(index);
        return result;
    }

    fn selectors(self: Words, arena: std.mem.Allocator) ![]const Selector {
        const vector = try self.elements();
        const result = try arena.alloc(Selector, vector.len);
        for (result, 0..) |*entry, index| {
            const item = try vector.words.slot(index);
            if (!std.mem.allEqual(u8, item[4..], 0)) return error.InvalidInvariantTargetData;
            entry.* = item[0..4].*;
        }
        return result;
    }

    fn string(self: Words, arena: std.mem.Allocator) ![]const u8 {
        const len = try self.number(0);
        if (len > self.data.len - 32) return error.InvalidInvariantTargetData;
        return arena.dupe(u8, self.data[32..][0..@intCast(len)]);
    }

    fn strings(self: Words, arena: std.mem.Allocator) ![]const []const u8 {
        const vector = try self.elements();
        const result = try arena.alloc([]const u8, vector.len);
        for (result, 0..) |*entry, index|
            entry.* = try (try vector.words.reference(index, vector.len * 32)).string(arena);
        return result;
    }

    fn addressSelectors(self: Words, arena: std.mem.Allocator) ![]const AtAddress {
        const vector = try self.elements();
        const result = try arena.alloc(AtAddress, vector.len);
        for (result, 0..) |*entry, index| {
            const tuple = try vector.words.reference(index, vector.len * 32);
            entry.* = .{
                .address = try tuple.address(0),
                .selectors = try (try tuple.reference(1, 64)).selectors(arena),
            };
        }
        return result;
    }
};
