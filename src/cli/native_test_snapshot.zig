// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.
const std = @import("std");
const evm = @import("okevm");

const A = std.mem.Allocator;
const Account = evm.state.Account;
const Accounts = std.AutoHashMap(u160, Account);
const Code = evm.state.Code;
const State = evm.transaction.TestState;

const Edit = union(enum) {
    account: struct { address: u160, value: ?Account },
    header: struct { address: u160, balance: u256, nonce: u64, revision: u64 },
    code: struct { address: u160, value: Code },
    slot: struct { address: u160, key: u256, value: ?u256 },

    fn exchange(self: *Edit, accounts: *Accounts) void {
        switch (self.*) {
            .account => |*v| {
                const prior = accounts.fetchRemove(v.address);
                if (v.value) |account| accounts.putAssumeCapacity(v.address, account);
                v.value = if (prior) |entry| entry.value else null;
            },
            .header => |*v| {
                const account = accounts.getPtr(v.address).?;
                std.mem.swap(u256, &account.balance, &v.balance);
                std.mem.swap(u64, &account.nonce, &v.nonce);
                std.mem.swap(u64, &account.storage_revision, &v.revision);
            },
            .code => |*v| std.mem.swap(Code, &accounts.getPtr(v.address).?.code, &v.value),
            .slot => |*v| {
                const slots = &accounts.getPtr(v.address).?.storage;
                const prior = slots.fetchRemove(v.key);
                if (v.value) |value| slots.putAssumeCapacity(v.key, value);
                v.value = if (prior) |entry| entry.value else null;
            },
        }
    }
};

/// A fork read may populate accounts and slots without an EVM write journal
/// entry. Remember which keys were present so those reads cannot leak across
/// a reverted snapshot or into a different fork. One mask covers 64 slots.
const ForkKeys = struct {
    addresses: std.AutoHashMapUnmanaged(u160, void) = .empty,
    pages: @FieldType(evm.state.RemoteOverlay, "loaded_pages") = .empty,

    fn capture(self: *ForkKeys, a: A, accounts: *const Accounts) !void {
        try self.addresses.ensureTotalCapacity(a, accounts.count());
        var entries = accounts.iterator();
        while (entries.next()) |entry| {
            const addr = entry.key_ptr.*;
            self.addresses.putAssumeCapacity(addr, {});
            var slots = entry.value_ptr.storage.keyIterator();
            while (slots.next()) |slot| {
                const page = try self.pages.getOrPut(a, .{ .owner = addr, .index = slot.* >> 6 });
                if (!page.found_existing) page.value_ptr.* = 0;
                page.value_ptr.* |= @as(u64, 1) << @truncate(slot.*);
            }
        }
    }

    fn discardReads(self: *const ForkKeys, world: *evm.World) void {
        const remote = &world.remote.?;
        var roots = remote.roots.keyIterator();
        while (roots.next()) |addr| {
            if (!self.addresses.contains(addr.*)) {
                if (world.accounts.fetchRemove(addr.*)) |entry| {
                    var account = entry.value;
                    account.deinit(world.allocator);
                }
            }
        }
        var pages = remote.loaded_pages.iterator();
        while (pages.next()) |entry| {
            const key = entry.key_ptr.*;
            const account = world.accounts.getPtr(key.owner) orelse continue;
            var extra = entry.value_ptr.* & ~(self.pages.get(key) orelse @as(u64, 0));
            while (extra != 0) : (extra &= extra - 1) {
                _ = account.storage.remove((key.index << 6) | @ctz(extra));
            }
        }
    }

    fn deinit(self: *ForkKeys, a: A) void {
        self.addresses.deinit(a);
        self.pages.deinit(a);
    }
};

const Patch = struct {
    world: *evm.World,
    accounts: Accounts,
    edits: std.ArrayList(Edit) = .empty,
    installed: bool = false,
    fork_keys: ?ForkKeys = null,

    fn deinit(self: *Patch, a: A) void {
        for (self.edits.items) |*edit| switch (edit.*) {
            .account => |*v| if (v.value) |*account| account.deinit(a),
            .code => |*v| v.value.deinit(a),
            else => {},
        };
        self.edits.deinit(a);
        if (self.fork_keys) |*keys| keys.deinit(a);
        std.debug.assert(self.accounts.count() == 0);
        self.accounts.deinit();
        a.destroy(self);
    }

    fn prepare(self: *Patch, a: A, desired: *const Accounts) !void {
        const live = &self.world.accounts;
        var old_keys = live.keyIterator();
        while (old_keys.next()) |key| {
            if (!desired.contains(key.*)) try self.edits.append(a, .{ .account = .{ .address = key.*, .value = null } });
        }
        var added: u32 = 0;
        var entries = desired.iterator();
        while (entries.next()) |entry| {
            const addr = entry.key_ptr.*;
            const wanted = entry.value_ptr;
            const current = live.getPtr(addr) orelse {
                try self.edits.ensureUnusedCapacity(a, 1);
                var account = Account.init(a);
                errdefer account.deinit(a);
                account.balance = wanted.balance;
                account.nonce = wanted.nonce;
                account.storage_revision = wanted.storage_revision;
                account.code = try Code.init(a, wanted.code.bytes);
                account.storage = try wanted.storage.cloneWithAllocator(a);
                self.edits.appendAssumeCapacity(.{ .account = .{ .address = addr, .value = account } });
                added += 1;
                continue;
            };
            if (current.balance != wanted.balance or current.nonce != wanted.nonce or current.storage_revision != wanted.storage_revision)
                try self.edits.append(a, .{ .header = .{ .address = addr, .balance = wanted.balance, .nonce = wanted.nonce, .revision = wanted.storage_revision } });
            if (!std.mem.eql(u8, current.code.bytes, wanted.code.bytes)) {
                try self.edits.ensureUnusedCapacity(a, 1);
                self.edits.appendAssumeCapacity(.{ .code = .{ .address = addr, .value = try Code.init(a, wanted.code.bytes) } });
            }
            var old_slots = current.storage.keyIterator();
            while (old_slots.next()) |key| {
                if (!wanted.storage.contains(key.*)) try self.edits.append(a, .{ .slot = .{ .address = addr, .key = key.*, .value = null } });
            }
            var added_slots: u32 = 0;
            var slots = wanted.storage.iterator();
            while (slots.next()) |slot| {
                const prior = current.storage.get(slot.key_ptr.*);
                if (prior == slot.value_ptr.*) continue;
                if (prior == null) added_slots += 1;
                try self.edits.append(a, .{ .slot = .{ .address = addr, .key = slot.key_ptr.*, .value = slot.value_ptr.* } });
            }
            try current.storage.ensureUnusedCapacity(added_slots);
        }
        try live.ensureUnusedCapacity(added);
    }

    // The engine exchanges all state, including the account table, when its
    // metadata journal entry unwinds. Carry the table across that entry so
    // ordinary EVM writes on either side still see the right account objects.
    fn beforeMetadata(context: *anyopaque, a: A, reverted: bool) void {
        const self: *Patch = @ptrCast(@alignCast(context));
        if (self.installed and !reverted) return;
        if (self.installed) std.mem.swap(Accounts, &self.world.accounts, &self.accounts);
        self.deinit(a);
    }

    fn afterMetadata(context: *anyopaque, a: A, reverted: bool) void {
        const self: *Patch = @ptrCast(@alignCast(context));
        if (!reverted) return self.deinit(a);
        if (self.fork_keys) |*keys| keys.discardReads(self.world);
        for (self.edits.items) |*edit| edit.exchange(&self.world.accounts);
        std.mem.swap(Accounts, &self.world.accounts, &self.accounts);
    }
};

/// A snapshot taken midway through an invocation owns a separate world.
/// Commit its pending account changes exactly once, using the engine's
/// SELFDESTRUCT and empty-account rules. Warm accesses survive the boundary.
pub fn finish(saved: *State, rules: evm.profile.Rules) !void {
    const active = if (saved.active) |*value| value else return;
    var pending = try evm.Transaction.init(&saved.world, .{
        .sender = 0,
        .recipient = null,
        .fork = rules.fork,
        .profile = rules.profile,
    });
    defer pending.deinit();
    inline for (.{ "originals", "transient", "test_loaded_addresses", "touched", "created", "selfdestructed" }) |name| {
        std.mem.swap(@TypeOf(@field(pending, name)), &@field(pending, name), &@field(active, name));
    }
    try pending.commit();
    active.refund = 0;
}

/// Keep only changed accounts, fields and slots in the enclosing EVM journal.
/// The saved snapshot remains reusable and owns its original state.
pub fn restore(tx: *evm.Transaction, saved: *const State, callers: []const u160) !void {
    const a = tx.allocator;
    var metadata = saved.*;
    metadata.world.accounts = Accounts.init(a);
    if (metadata.active) |*active| active.scope = tx.test_scope;
    var replacement = try metadata.clone(a);
    defer replacement.deinit();
    // A setup snapshot or an isolated child's snapshot can lack the active
    // callers. They remain loaded regardless of their saved warmth.
    if (replacement.active) |*active| {
        for (callers) |address| try active.test_loaded_addresses.put(address, {});
    }

    const patch = try a.create(Patch);
    patch.* = .{ .world = tx.world, .accounts = Accounts.init(a) };
    var owned = true;
    errdefer if (owned) patch.deinit(a);
    if (saved.world.remote != null) {
        patch.fork_keys = .{};
        try patch.fork_keys.?.capture(a, &saved.world.accounts);
    }
    try patch.prepare(a, &saved.world.accounts);
    try tx.undo.ensureUnusedCapacity(a, 3);
    try tx.recordTestHostUndo(.{ .context = patch, .finish = Patch.beforeMetadata });
    owned = false;
    {
        std.mem.swap(Accounts, &tx.world.accounts, &patch.accounts);
        defer std.mem.swap(Accounts, &tx.world.accounts, &patch.accounts);
        // Foundry restores storage while the enclosing execution retains its
        // metered work, including refunds earned since the snapshot.
        const refund = tx.refund;
        try tx.replaceTestState(&replacement);
        tx.refund = refund;
    }
    for (patch.edits.items) |*edit| edit.exchange(&tx.world.accounts);
    patch.installed = true;
    // The two preceding journal entries leave one reserved slot in this active transaction.
    tx.undo.appendAssumeCapacity(.{ .test_host = .{ .context = patch, .finish = Patch.afterMetadata } });
}

test "inheriting a snapshot finalizes its own accounts under the captured fork rules" {
    const a = std.testing.allocator;
    for ([_]evm.Spec{ .shanghai, .cancun }) |fork| {
        var saved: State = .{ .world = .init(a), .active = .init(a) };
        defer saved.deinit();
        const active = &saved.active.?;
        const created = 0x100;
        const existing = 0x101;
        const empty = 0x102;
        for ([_]u160{ created, existing }) |address| {
            try saved.world.setCode(address, "code");
            try saved.world.setStorage(address, 1, 42);
            try saved.world.complete_storage.put(address, {});
            try active.selfdestructed.put(address, {});
        }
        try active.created.put(created, {});
        try saved.world.setStorage(empty, 1, 42);
        try active.touched.put(empty, {});
        try active.warm_addresses.put(existing, {});
        try active.transient.put(.{ .address = existing, .slot = 1 }, 42);

        try finish(&saved, .{ .fork = fork });
        try std.testing.expect(!saved.world.accounts.contains(created));
        try std.testing.expect(!saved.world.complete_storage.contains(created));
        try std.testing.expect(!saved.world.accounts.contains(empty));
        try std.testing.expectEqual(fork == .cancun, saved.world.accounts.contains(existing));
        try std.testing.expectEqual(fork == .cancun, saved.world.complete_storage.contains(existing));
        try std.testing.expect(active.warm_addresses.contains(existing));
        try std.testing.expectEqual(0, active.transient.count());
        try std.testing.expectEqual(0, active.selfdestructed.count());
        try std.testing.expectEqual(0, active.created.count());
        try std.testing.expectEqual(0, active.touched.count());
    }
}

test "an inherited snapshot keeps only the running recipient loaded and preserves saved warmth" {
    const a = std.testing.allocator;
    const setup = 0x100;
    var saved: State = .{ .world = .init(a), .active = .init(a) };
    defer saved.deinit();
    try saved.active.?.test_loaded_addresses.put(setup, {});
    try saved.active.?.warm_addresses.put(setup, {});
    try finish(&saved, .{ .fork = .cancun });

    var world = evm.World.init(a);
    defer world.deinit();
    for ([_]u160{ 0x200, 0x300 }) |recipient| {
        var tx = try evm.Transaction.init(&world, .{
            .sender = 1,
            .recipient = recipient,
            .warmth = .test_harness,
        });
        defer tx.deinit();
        const mark = try tx.checkpoint();
        try restore(&tx, &saved, &.{recipient});
        try std.testing.expectEqual(1, tx.test_loaded_addresses.count());
        try std.testing.expect(tx.test_loaded_addresses.contains(recipient));
        try std.testing.expect(!tx.isWarmAccount(recipient));
        try std.testing.expect(tx.isWarmAccount(setup));
        try std.testing.expectEqual(0, saved.active.?.test_loaded_addresses.count());
        try tx.revertCheckpoint(mark);
        try std.testing.expect(tx.isWarmAccount(recipient));
        try std.testing.expect(!tx.isWarmAccount(setup));
    }
}

test "unwinding a fork snapshot discards reads hydrated on that fork" {
    const Source = struct {
        fn account(ctx: *anyopaque, a: A, _: u160) anyerror!?evm.state.RemoteAccount {
            const value: *const u64 = @ptrCast(@alignCast(ctx));
            return .{ .balance = value.*, .nonce = 0, .storage_root = @splat(1), .code = try a.dupe(u8, &.{}) };
        }
        fn slot(ctx: *anyopaque, _: A, _: u160, _: u256, _: [32]u8) anyerror!u256 {
            const value: *const u64 = @ptrCast(@alignCast(ctx));
            return value.*;
        }
        fn blockHash(_: *anyopaque, _: u256) anyerror!u256 {
            return error.UnexpectedBlockRead;
        }
        fn world(a: A, value: *u64) evm.World {
            var result = evm.World.init(a);
            result.remote = .{ .source = .{ .context = value, .account = account, .slot = slot, .block_hash = blockHash } };
            return result;
        }
    };
    const a = std.testing.allocator;
    var first: u64 = 11;
    var second: u64 = 22;
    var live = Source.world(a, &first);
    defer live.deinit();
    var saved: State = .{ .world = Source.world(a, &second), .active = .init(a) };
    defer saved.deinit();
    try std.testing.expectEqual(11, live.getStorage(1, 1));
    try std.testing.expectEqual(22, saved.world.getStorage(1, 2));
    var tx = try evm.Transaction.init(&live, .{ .sender = 1, .recipient = 1 });
    defer tx.deinit();
    const mark = try tx.checkpoint();
    try restore(&tx, &saved, &.{1});
    try std.testing.expectEqual(22, live.getStorage(1, 67));
    try std.testing.expectEqual(22, live.getBalance(9));
    try tx.revertCheckpoint(mark);
    try std.testing.expect(!live.accounts.contains(9));
    try std.testing.expect(!live.accounts.getPtr(1).?.storage.contains(67));
    try std.testing.expectEqual(11, live.getStorage(1, 67));
    try std.testing.expectEqual(11, live.getBalance(9));
    try live.requireAvailable();
    try tx.commit();
}

fn restoreWithAllocator(a: A) !void {
    var live = evm.World.init(a);
    defer live.deinit();
    try live.setCode(1, "old");
    try live.setStorage(1, 1, 10);
    try live.setBalance(2, 10);
    var saved: State = .{ .world = .init(a), .active = .init(a) };
    defer saved.deinit();
    try saved.world.setCode(1, "new");
    try saved.world.setStorage(1, 2, 20);
    try saved.world.setStorage(3, 3, 30);
    var tx = try evm.Transaction.init(&live, .{ .sender = 1, .recipient = 1 });
    defer tx.deinit();
    const mark = try tx.checkpoint();
    restore(&tx, &saved, &.{1}) catch |err| {
        try tx.revertCheckpoint(mark);
        try std.testing.expectEqualStrings("old", live.getCode(1));
        try std.testing.expectEqual(10, live.getBalance(2));
        try std.testing.expect(!live.accounts.contains(3));
        return err;
    };
    try tx.commitCheckpoint(mark);
    try tx.commit();
    try std.testing.expectEqualStrings("new", live.getCode(1));
    try std.testing.expectEqual(30, live.getStorage(3, 3));
    try std.testing.expect(!live.accounts.contains(2));
}

test "snapshot restore retains the call refund and an enclosing revert unwinds it" {
    var world = evm.World.init(std.testing.allocator);
    defer world.deinit();
    var tx = try evm.Transaction.init(&world, .{ .sender = 1, .recipient = 2 });
    defer tx.deinit();
    var saved = try tx.snapshotTestState();
    defer saved.deinit();
    const mark = try tx.checkpoint();
    try tx.addRefund(4800);
    try restore(&tx, &saved, &.{2});
    try std.testing.expectEqual(4800, tx.refund);
    try tx.revertCheckpoint(mark);
    try std.testing.expectEqual(0, tx.refund);
}

test "snapshot preparation releases partial allocations and preserves prior state on failure" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, restoreWithAllocator, .{});
}
