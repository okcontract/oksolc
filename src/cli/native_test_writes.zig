// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

//! Forge keeps balance and nonce cheatcodes across ordinary call reverts.
//! Replay them in the parent journal so discarding the test still undoes them.
const std = @import("std");
const evm = @import("okevm");
const A = std.mem.Allocator;

const Field = enum { balance, nonce };
const Key = struct {
    address: u160,
    field: Field,
    source: ?*anyopaque,
    created: bool,

    fn read(self: Key, world: *evm.World) u256 {
        return switch (self.field) {
            .balance => world.getBalance(self.address),
            .nonce => world.getNonce(self.address),
        };
    }

    fn write(self: Key, tx: *evm.Transaction, value: u256) !void {
        switch (self.field) {
            .balance => try tx.setBalance(self.address, value),
            .nonce => try tx.setNonce(self.address, @intCast(value)),
        }
    }
};

const Change = struct {
    // Sum the cheatcode deltas before clamping. Ordinary transfers and
    // CREATE nonce increments between writes must still roll back.
    amount: i512,
    value: u256,
    absolute: bool = false,

    fn init(before: u256, after: u256) Change {
        return .{ .amount = @as(i512, after) - before, .value = after };
    }

    fn replay(self: *Change, tx: *evm.Transaction, key: Key) !void {
        const before = key.read(tx.world);
        const base: i512 = if (self.absolute) 0 else before;
        const limit: u256 = if (key.field == .balance) std.math.maxInt(u256) else std.math.maxInt(u64);
        const after: u256 = @intCast(@min(limit, @max(0, base + self.amount)));
        try key.write(tx, after);
        // A further enclosing revert must retain any saturation here.
        self.value = after;
        self.amount = if (self.absolute) after else @as(i512, after) - before;
    }
};

const Frame = struct {
    changes: std.AutoHashMapUnmanaged(Key, Change) = .empty,
    restored: bool = false,

    fn clear(self: *Frame) void {
        if (self.changes.count() != 0) self.changes.clearRetainingCapacity();
        self.restored = false;
    }

    fn record(self: *Frame, a: A, key: Key, change: Change) !void {
        const entry = try self.changes.getOrPut(a, key);
        if (self.restored) {
            // The state that supplied the previous value will itself be
            // replaced on rollback of the snapshot restore.
            entry.value_ptr.* = .{ .amount = change.value, .value = change.value, .absolute = true };
        } else if (!entry.found_existing or change.absolute) {
            entry.value_ptr.* = change;
        } else {
            entry.value_ptr.amount += change.amount;
            entry.value_ptr.value = change.value;
        }
    }
};

fn source(world: *const evm.World) ?*anyopaque {
    return if (world.remote) |remote| remote.source.context else null;
}

pub const Writes = struct {
    frames: std.ArrayList(Frame) = .empty,
    transaction: ?*evm.Transaction = null,

    pub fn deinit(self: *Writes, a: A) void {
        for (self.frames.items) |*frame| frame.changes.deinit(a);
        self.frames.deinit(a);
    }

    pub fn reset(self: *Writes) void {
        // A host error can unwind the executor without any completion hooks.
        if (self.transaction == null) return;
        for (self.frames.items) |*frame| frame.clear();
        self.transaction = null;
    }

    // The cheatcode runs one frame below its caller. Root writes already
    // live in the test journal and never need replay.
    fn caller(self: *Writes, tx: *evm.Transaction, depth: u16) !?*Frame {
        if (depth <= 1) return null;
        self.transaction = tx;
        while (self.frames.items.len < depth - 1) try self.frames.append(tx.allocator, .{});
        return &self.frames.items[depth - 2];
    }

    pub fn set(self: *Writes, tx: *evm.Transaction, depth: u16, address: u160, field: Field, value: u256) !void {
        const key: Key = .{
            .address = address,
            .field = field,
            .source = source(tx.world),
            .created = field == .nonce and tx.created.contains(address),
        };
        if (try self.caller(tx, depth)) |frame|
            try frame.record(tx.allocator, key, .init(key.read(tx.world), value));
        try key.write(tx, value);
    }

    pub fn noteRestore(self: *Writes, tx: *evm.Transaction, depth: u16) !void {
        if (try self.caller(tx, depth)) |frame| frame.restored = true;
    }

    pub fn complete(self: *Writes, depth: u16, status: evm.Status) !void {
        const tx = self.transaction orelse return;
        if (depth == 0 or depth > self.frames.items.len) return;
        if (depth == 1) self.transaction = null;
        const frame = &self.frames.items[depth - 1];
        defer frame.clear();
        if (depth == 1 and status == .success) return;
        const parent = if (depth > 1) &self.frames.items[depth - 2] else null;
        var changes = frame.changes.iterator();
        while (changes.next()) |entry| {
            const key = entry.key_ptr.*;
            if (status != .success) {
                if (key.source != source(tx.world)) continue;
                if (key.created and !tx.created.contains(key.address)) continue;
                try entry.value_ptr.replay(tx, key);
            }
            // The parent may revert even after a successful child. A sibling
            // at the same depth must never replay this child's writes.
            if (parent) |outer| try outer.record(tx.allocator, key, entry.value_ptr.*);
        }
        if (status == .success and frame.restored) {
            if (parent) |outer| outer.restored = true;
        }
    }
};
