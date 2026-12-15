// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

//! Forge keeps deal, nonce and signed transaction writes across call reverts.
//! Replay them in the parent journal so discarding the trial still undoes them.
const std = @import("std");
const evm = @import("okevm");
const A = std.mem.Allocator;

const Field = enum { balance, nonce };
const Replay = enum { delta, set, absolute };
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
    // Sum the persistent deltas before clamping. Ordinary transfers and
    // CREATE nonce increments between writes must still roll back.
    amount: i512,
    absolute: bool = false,
    has_signed_delta: bool = false,
    // A successful child may be promoted into a caller that restored a
    // snapshot. Keep the last assignment plus only the signed deltas since.
    set_value: ?i512 = null,

    fn init(before: u256, after: u256, mode: Replay) Change {
        return .{
            .amount = if (mode == .absolute) after else @as(i512, after) - before,
            .absolute = mode == .absolute,
            .has_signed_delta = mode == .delta,
            .set_value = if (mode == .set) after else null,
        };
    }

    fn projected(self: *const Change, before: u256) i512 {
        return if (self.absolute) self.amount else self.amount + before;
    }

    fn replay(self: *Change, tx: *evm.Transaction, key: Key) !void {
        const before = key.read(tx.world);
        const limit: u256 = if (key.field == .balance) std.math.maxInt(u256) else std.math.maxInt(u64);
        const after: u256 = @intCast(@min(limit, @max(0, self.projected(before))));
        try key.write(tx, after);
        // A further enclosing revert must retain any saturation here.
        if (self.set_value != null) self.set_value = if (self.absolute) null else after;
        self.amount = if (self.absolute) after else @as(i512, after) - before;
    }
};

// Replay code and storage replacements in order, especially a storage wipe
// followed by constructor writes.
const Edit = struct {
    address: u160,
    source: ?*anyopaque,
    value: Value,

    const Value = union(enum) {
        code: []const u8,
        wipe,
        storage: struct { slot: u256, value: u256 },
    };

    fn apply(self: Edit, tx: *evm.Transaction) !void {
        switch (self.value) {
            .code => |bytes| try tx.setCode(self.address, bytes),
            .wipe => {
                try tx.touch(self.address);
                try tx.clearStorage(self.address);
            },
            .storage => |write| try tx.setStorage(self.address, write.slot, write.value),
        }
    }
};

const Frame = struct {
    changes: std.AutoHashMapUnmanaged(Key, Change) = .empty,
    edits: std.ArrayList(Edit) = .empty,
    restored: bool = false,

    fn clear(self: *Frame, a: A) void {
        if (self.changes.count() != 0) self.changes.clearRetainingCapacity();
        for (self.edits.items) |edit| if (edit.value == .code) a.free(edit.value.code);
        self.edits.clearRetainingCapacity();
        self.restored = false;
    }

    fn record(self: *Frame, a: A, key: Key, change: Change) !void {
        const entry = try self.changes.getOrPut(a, key);
        if (self.restored and change.set_value != null) {
            // Undoing the restore reinstates the caller's state. Only a
            // cheatcode assignment replaces its balance or nonce.
            entry.value_ptr.* = .{ .amount = change.set_value.?, .absolute = true, .has_signed_delta = change.has_signed_delta };
        } else if (!entry.found_existing or change.absolute) {
            entry.value_ptr.* = change;
        } else {
            entry.value_ptr.amount += change.amount;
            entry.value_ptr.has_signed_delta = entry.value_ptr.has_signed_delta or change.has_signed_delta;
            if (change.set_value) |value| {
                entry.value_ptr.set_value = value;
            } else if (entry.value_ptr.set_value) |*value| {
                value.* += change.amount;
            }
        }
    }

    // Reinstating the caller can remove funding or fill a recipient's balance.
    // Check both sides before any write. Clamping just one signed delta would
    // create or destroy value, and the completed call cannot be retried here.
    fn checkBalances(self: *const Frame, world: *evm.World) !void {
        var changes = self.changes.iterator();
        while (changes.next()) |entry| {
            const key = entry.key_ptr.*;
            if (key.field != .balance or !entry.value_ptr.has_signed_delta or key.source != source(world)) continue;
            const balance = entry.value_ptr.projected(key.read(world));
            try world.requireAvailable();
            if (balance < 0) return error.SignedReplayInsufficientBalance;
            if (balance > std.math.maxInt(u256)) return error.SignedReplayBalanceOverflow;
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
        for (self.frames.items) |*frame| {
            frame.clear(a);
            frame.changes.deinit(a);
            frame.edits.deinit(a);
        }
        self.frames.deinit(a);
    }

    pub fn reset(self: *Writes, a: A) void {
        // A host error can unwind the executor without any completion hooks.
        if (self.transaction == null) return;
        for (self.frames.items) |*frame| frame.clear(a);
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
        try self.assign(tx, depth, address, field, value, .set);
    }

    fn assign(self: *Writes, tx: *evm.Transaction, depth: u16, address: u160, field: Field, value: u256, mode: Replay) !void {
        const key: Key = .{
            .address = address,
            .field = field,
            .source = source(tx.world),
            .created = mode != .absolute and field == .nonce and tx.created.contains(address),
        };
        if (try self.caller(tx, depth)) |frame|
            try frame.record(tx.allocator, key, .init(key.read(tx.world), value, mode));
        try key.write(tx, value);
    }

    fn edit(self: *Writes, tx: *evm.Transaction, depth: u16, address: u160, value: Edit.Value) !void {
        var entry: Edit = .{ .address = address, .source = source(tx.world), .value = value };
        if (try self.caller(tx, depth)) |frame| {
            try frame.edits.ensureUnusedCapacity(tx.allocator, 1);
            // The staged world goes away before the caller finishes.
            if (value == .code) entry.value.code = try tx.allocator.dupe(u8, value.code);
            frame.edits.appendAssumeCapacity(entry);
        }
        try entry.apply(tx);
    }

    /// Only merge the fields changed by this signed transaction. Replaying a
    /// copy of the entire world would resurrect the enclosing call's writes.
    pub fn merge(self: *Writes, tx: *evm.Transaction, depth: u16, nested: *const evm.Transaction) !void {
        try tx.retainTestAccesses(nested);
        var accounts = nested.touched.keyIterator();
        while (accounts.next()) |key| {
            const address = key.*;
            const after = nested.world.accounts.getPtr(address);
            const before = tx.world.findAccount(address);
            try tx.world.requireAvailable();
            if (before == null and after == null) continue;
            const created = nested.created.contains(address);
            const balance = if (after) |account| account.balance else 0;
            const nonce = if (after) |account| account.nonce else 0;
            const code = if (after) |account| account.code.bytes else &.{};
            const changed_balance = balance != (if (before) |account| account.balance else 0);
            const changed_nonce = nonce != (if (before) |account| account.nonce else 0);
            const changed_code = !std.mem.eql(u8, code, if (before) |account| account.code.bytes else &.{});
            try tx.touch(address);
            // Even a deleted account only funds the amount it actually sent.
            if (changed_balance)
                try self.assign(tx, depth, address, .balance, balance, .delta);
            if (created or after == null or changed_nonce)
                try self.assign(tx, depth, address, .nonce, nonce, if (created or after == null) .absolute else .delta);
            if (changed_code) try self.edit(tx, depth, address, .{ .code = code });
            if (created or after == null) try self.edit(tx, depth, address, .wipe);
            // Constructor storage starts at zero and has no originals map.
            if (created and after != null) {
                try tx.markCreated(address);
                var slots = after.?.storage.iterator();
                while (slots.next()) |slot|
                    try self.edit(tx, depth, address, .{ .storage = .{ .slot = slot.key_ptr.*, .value = slot.value_ptr.* } });
            }
        }
        // Commit drops cleared slots. Originals also cover them, and may
        // include reverted writes whose final value did not change.
        var originals = nested.originals.iterator();
        while (originals.next()) |original| {
            const key = original.key_ptr.*;
            if (nested.created.contains(key.address)) continue;
            const account = nested.world.accounts.getPtr(key.address) orelse continue;
            const value = account.storage.get(key.slot) orelse 0;
            if (original.value_ptr.* != value)
                try self.edit(tx, depth, key.address, .{ .storage = .{ .slot = key.slot, .value = value } });
        }
    }

    pub fn noteRestore(self: *Writes, tx: *evm.Transaction, depth: u16) !void {
        if (try self.caller(tx, depth)) |frame| frame.restored = true;
    }

    pub fn complete(self: *Writes, depth: u16, status: evm.Status) !void {
        const tx = self.transaction orelse return;
        if (depth == 0 or depth > self.frames.items.len) return;
        if (depth == 1) self.transaction = null;
        const frame = &self.frames.items[depth - 1];
        defer frame.clear(tx.allocator);
        if (depth == 1 and status == .success) return;
        const parent = if (depth > 1) &self.frames.items[depth - 2] else null;
        if (status != .success) try frame.checkBalances(tx.world);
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
        for (frame.edits.items) |*entry| {
            if (status != .success) {
                if (entry.source != source(tx.world)) continue;
                try entry.apply(tx);
            }
            if (parent) |outer| {
                try outer.edits.append(tx.allocator, entry.*);
                // Transfer ownership to the parent before clearing the child.
                if (entry.value == .code) entry.value.code = &.{};
            }
        }
        if (status == .success and frame.restored) {
            if (parent) |outer| outer.restored = true;
        }
    }
};

fn mergeWithAllocator(a: A) !void {
    const sender = 0x100;
    const target = 0x200;
    var live = evm.World.init(a);
    defer live.deinit();
    try live.setBalance(sender, 100);
    try live.setCode(target, "old");
    try live.setStorage(target, 1, 7);
    var tx = try evm.Transaction.init(&live, .{ .sender = 0x300, .recipient = 0x400 });
    defer tx.deinit();
    var writes: Writes = .{};
    defer writes.deinit(a);
    const parent = try tx.checkpoint();
    try tx.transfer(sender, target, 20);
    try tx.setStorage(target, 2, 9);
    const child = try tx.checkpoint();
    {
        var staged = try live.copyAccounts(a);
        defer staged.deinit();
        var nested = try evm.Transaction.init(&staged, .{ .sender = sender, .recipient = target });
        defer nested.deinit();
        try nested.incrementNonce(sender);
        try nested.transfer(sender, target, 3);
        try nested.setCode(target, "new");
        try nested.setStorage(target, 1, 0);
        try nested.setStorage(target, 3, 42);
        try nested.commit();
        try writes.merge(&tx, 3, &nested);
    }
    try tx.commitCheckpoint(child);
    try writes.complete(2, .success);
    try tx.revertCheckpoint(parent);
    try writes.complete(1, .revert);
    try std.testing.expectEqual(1, live.getNonce(sender));
    try std.testing.expectEqual(97, live.getBalance(sender));
    try std.testing.expectEqual(3, live.getBalance(target));
    try std.testing.expectEqualStrings("new", live.getCode(target));
    try std.testing.expectEqual(0, live.getStorage(target, 1));
    try std.testing.expectEqual(0, live.getStorage(target, 2));
    try std.testing.expectEqual(42, live.getStorage(target, 3));
    tx.abort();
    try std.testing.expectEqual(0, live.getNonce(sender));
    try std.testing.expectEqual(100, live.getBalance(sender));
    try std.testing.expectEqual(0, live.getBalance(target));
    try std.testing.expectEqualStrings("old", live.getCode(target));
    try std.testing.expectEqual(7, live.getStorage(target, 1));
    try std.testing.expectEqual(0, live.getStorage(target, 3));
}

test "signed writes outlive staging and enclosing reverts with allocation failures" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, mergeWithAllocator, .{});
}

test "an impossible payment rejects the whole replay before changing the caller" {
    const a = std.testing.allocator;
    const sender = 0x100;
    const target = 0x200;
    const Scenario = enum { unfunded, overflow, deleted_payer };
    for (std.enums.values(Scenario)) |scenario| {
        const payer: u160 = if (scenario == .deleted_payer) 0x500 else sender;
        var live = evm.World.init(a);
        defer live.deinit();
        const funds: u256 = if (scenario == .overflow) 1 else 0;
        const balance: u256 = if (scenario == .overflow) std.math.maxInt(u256) else 0;
        try live.setBalance(payer, funds);
        try live.setBalance(target, balance);
        var tx = try evm.Transaction.init(&live, .{ .sender = 0x300, .recipient = 0x400 });
        defer tx.deinit();
        var writes: Writes = .{};
        defer writes.deinit(a);
        const parent = try tx.checkpoint();
        try tx.setBalance(payer, 1);
        try tx.setBalance(target, 0);
        try writes.noteRestore(&tx, 2);

        var staged = try live.copyAccounts(a);
        defer staged.deinit();
        var nested = try evm.Transaction.init(&staged, .{ .sender = sender, .recipient = target, .fork = .shanghai });
        defer nested.deinit();
        try nested.incrementNonce(sender);
        try nested.transfer(payer, target, 1);
        if (scenario == .deleted_payer) try nested.markSelfdestructed(payer);
        try nested.setStorage(target, 1, 42);
        try nested.commit();
        if (scenario == .deleted_payer) try std.testing.expect(!staged.exists(payer));
        try writes.merge(&tx, 3, &nested);
        try writes.complete(2, .success);
        try tx.revertCheckpoint(parent);
        const expected = if (scenario == .overflow) error.SignedReplayBalanceOverflow else error.SignedReplayInsufficientBalance;
        try std.testing.expectError(expected, writes.complete(1, .revert));
        try std.testing.expectEqual(funds, live.getBalance(payer));
        try std.testing.expectEqual(balance, live.getBalance(target));
        try std.testing.expectEqual(0, live.getNonce(sender));
        try std.testing.expectEqual(0, live.getStorage(target, 1));
    }
}
