// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.
const std = @import("std");
const evm = @import("okevm");
const A = std.mem.Allocator;
const Environment = evm.TestHost.Environment;
const State = evm.transaction.TestState;
const public_rpc = @import("native_test_public_rpc.zig");
const Context = @import("native_test_context.zig").Context;

const BlockContext = struct {
    env: Environment,
    hash_head: ?usize = null,
};

const Parked = struct {
    state: State,
    block: BlockContext = .{ .env = .{} },
};

const Working = struct {
    base: ?usize,
    slots: std.AutoHashMapUnmanaged(usize, *Parked) = .empty,

    fn slot(self: *Working, a: A, id: usize) !*Parked {
        if (self.slots.get(id)) |parked| return parked;
        const parked = try a.create(Parked);
        errdefer a.destroy(parked);
        parked.* = .{ .state = .{ .world = .init(a), .active = .init(a) } };
        try self.slots.put(a, id, parked);
        return parked;
    }

    fn deinit(self: *Working, a: A) void {
        var slots = self.slots.valueIterator();
        while (slots.next()) |parked| {
            parked.*.state.deinit();
            a.destroy(parked.*);
        }
        self.slots.deinit(a);
        a.destroy(self);
    }
};

pub const Forks = struct {
    rpc_access: public_rpc.Access = .{},
    sources: std.ArrayList(*public_rpc.Source) = .empty,
    revisions: std.ArrayList(Revision) = .empty,
    working: ?*Working = null,
    workspaces: std.ArrayList(*Working) = .empty,
    invocation: u64 = 0,
    restored: ?Restored = null,
    suite: u160 = 0,
    ethereum_fork: evm.Spec = .bpo2,
    state_access: evm.rpc_fork.StateAccess = .proofs,

    const Restored = struct {
        tx: *evm.Transaction,
        depth: u16,
        fork: ?usize,
        revision: ?usize,
        block: BlockContext,
        isolated: bool,
    };

    const Revision = struct { id: usize, previous: ?usize, invocation: u64, state: State, block: BlockContext };
    pub const Mark = struct { sources: usize = 0, revisions: usize = 0 };
    pub fn mark(self: *const Forks) Mark {
        return .{ .sources = self.sources.items.len, .revisions = self.revisions.items.len };
    }
    pub fn restore(self: *Forks, a: A, m: Mark) void {
        for (self.revisions.items[m.revisions..]) |*r| r.state.deinit();
        self.revisions.shrinkRetainingCapacity(m.revisions);
        for (self.sources.items[m.sources..]) |f| {
            f.deinit();
            a.destroy(f);
        }
        self.sources.shrinkRetainingCapacity(m.sources);
    }
    pub fn deinit(self: *Forks, a: A) void {
        self.finishInvocation(a);
        self.restore(a, .{});
        self.sources.deinit(a);
        self.revisions.deinit(a);
        self.workspaces.deinit(a);
    }

    pub fn finishInvocation(self: *Forks, a: A) void {
        for (self.workspaces.items) |working| working.deinit(a);
        self.workspaces.clearRetainingCapacity();
        self.restored = null;
        self.working = null;
    }
    pub fn create(self: *Forks, a: A, io: std.Io, url: []const u8, n: ?u64) !usize {
        try self.sources.ensureUnusedCapacity(a, 1);
        const f = try a.create(public_rpc.Source);
        errdefer a.destroy(f);
        try f.open(a, io, self.rpc_access, url, n, self.state_access);
        const id = self.sources.items.len;
        self.sources.appendAssumeCapacity(f);
        return id;
    }
    pub fn active(self: *const Forks, world: *const evm.World) ?usize {
        const remote = world.remote orelse return null;
        for (self.sources.items, 0..) |entry, i| if (remote.source.context == @as(*anyopaque, @ptrCast(entry))) return i;
        return null;
    }

    fn workspace(self: *Forks, a: A, base: ?usize) !*Working {
        if (self.working) |working| return working;
        const working = try a.create(Working);
        errdefer a.destroy(working);
        working.* = .{ .base = base };
        try self.workspaces.append(a, working);
        self.working = working;
        return working;
    }

    fn revision(self: *const Forks, base: ?usize, id: usize) ?*const Revision {
        var cursor = base;
        while (cursor) |i| {
            const rev = &self.revisions.items[i];
            if (rev.id == id) return rev;
            cursor = rev.previous;
        }
        return null;
    }

    fn forkEnvironment(self: *const Forks, source: *const evm.rpc_fork.Fork) !Environment {
        const profile: evm.profile.Profile = switch (source.chain_id) {
            10 => .optimism_karst,
            8453 => .base_denim,
            42161 => .arbitrum_elara,
            else => .ethereum,
        };
        const fork: evm.Spec = if (profile == .ethereum) self.ethereum_fork else .osaka;
        var env: Environment = .{
            .chain_id = source.chain_id,
            .block_gas_limit = source.gas_limit,
            .blob_base_fee = if (profile == .ethereum) try evm.header.blobBaseFeeAt(source.excess_blob_gas, fork) else 1,
            .block_number = source.number,
            .timestamp = source.timestamp,
            .coinbase = source.coinbase,
            .prev_randao = source.randao,
            .base_fee = source.base_fee,
            .rules = .{ .fork = fork, .profile = profile },
        };
        if (profile == .arbitrum_elara) {
            const header = try evm.arb_header.decode(source.header_rlp);
            const info = header.info() orelse return error.InvalidArbitrumContext;
            if (info.version != 61) return error.InvalidArbitrumState;
            env.block_number = info.l1_block_number;
            env.prev_randao = 1;
            env.arbitrum = .{ .block_number = source.number, .block_base_fee = source.base_fee };
        }
        return env;
    }

    fn load(self: *Forks, a: A, working: *Working, parked: *Parked, id: usize) !void {
        const saved = self.revision(working.base, id);
        const source = self.sources.items[id];
        const block = if (saved) |rev| rev.block else BlockContext{ .env = try self.forkEnvironment(&source.anchor) };
        if (saved) |rev| {
            const state: State = if (rev.invocation == self.invocation)
                try rev.state.clone(a)
            else
                .{ .world = try rev.state.world.copyAccounts(a), .active = .init(a) };
            parked.state.deinit();
            parked.state = state;
        } else {
            var world = evm.World.init(a);
            errdefer world.deinit();
            world.remote = .{ .source = source.source() };
            if (block.env.arbitrum != null) {
                const native = evm.arb_native;
                const nonce = world.getNonce(native.state_address);
                const version = world.getStorage(native.state_address, native.version_slot);
                const l1_number = world.getStorage(native.state_address, native.l1_number_slot);
                try world.requireAvailable();
                if (nonce != 1 or version != 61 or l1_number != block.env.block_number) return error.InvalidArbitrumState;
            }
            parked.state.world.deinit();
            parked.state.world = world;
        }
        parked.block = block;
    }

    const BlockUndo = struct {
        fixture: *Context,
        from: *Parked,
        before: BlockContext,

        fn finish(opaque_state: *anyopaque, a: A, reverted: bool) void {
            const undo: *BlockUndo = @ptrCast(@alignCast(opaque_state));
            if (reverted) {
                const block = undo.from.block;
                undo.fixture.environment = block.env;
                undo.fixture.block_hash_head = block.hash_head;
                undo.from.block = undo.before;
            }
            a.destroy(undo);
        }
    };

    pub fn select(self: *Forks, a: A, id: usize, tx: *evm.Transaction, fixture: *Context, persistent: []const u160) !void {
        if (id >= self.sources.items.len) return error.UnknownForkId;
        const current = self.active(tx.world);
        if (current == id) return;
        const base = if (tx.world.remote) |remote| remote.test_revision else null;
        const working = try self.workspace(a, base);
        const from = try working.slot(a, current orelse std.math.maxInt(usize));
        const to = try working.slot(a, id);
        if (to.state.world.remote == null) try self.load(a, working, to, id);

        const undo = try tx.allocator.create(BlockUndo);
        const previous = from.block;
        undo.* = .{ .fixture = fixture, .from = from, .before = previous };
        tx.recordTestHostUndo(.{ .context = undo, .finish = BlockUndo.finish }) catch |err| {
            tx.allocator.destroy(undo);
            return err;
        };
        from.block = .{ .env = fixture.environment, .hash_head = fixture.block_hash_head };
        try tx.exchangeTestState(&from.state, &to.state, persistent);
        fixture.environment = to.block.env;
        fixture.environment.gas_price = from.block.env.gas_price;
        fixture.environment.gas_price_overridden = from.block.env.gas_price_overridden;
        fixture.block_hash_head = to.block.hash_head;
    }

    /// Save inactive forks only at explicit snapshots or successful message
    /// boundaries. The live fork's snapshot carries the resulting history head.
    pub fn capture(self: *Forks, a: A, world: *const evm.World) !?usize {
        const remote = world.remote orelse return null;
        const working = self.working orelse return remote.test_revision;
        var head = working.base;
        const previous = self.mark();
        errdefer self.restore(a, previous);
        try self.revisions.ensureUnusedCapacity(a, working.slots.count());
        var slots = working.slots.iterator();
        while (slots.next()) |entry| {
            const parked = entry.value_ptr.*;
            if (parked.state.world.remote == null) continue;
            const index = self.revisions.items.len;
            self.revisions.appendAssumeCapacity(.{
                .id = entry.key_ptr.*,
                .previous = head,
                .invocation = self.invocation,
                .state = try parked.state.clone(a),
                .block = parked.block,
            });
            head = index;
        }
        return head;
    }

    pub fn noteRestore(self: *Forks, tx: *evm.Transaction, depth: u16, fixture: *Context) void {
        self.restored = if (depth > 1) .{
            .tx = tx,
            .depth = depth - 1,
            .fork = self.active(tx.world),
            .revision = if (tx.world.remote) |remote| remote.test_revision else null,
            .block = .{ .env = fixture.environment, .hash_head = fixture.block_hash_head },
            .isolated = tx.test_scope.frame != 0,
        } else null;
    }

    // A successful snapshot restore selects the backend even if a caller later
    // reverts. Its account journal still unwinds to the state at call entry.
    pub fn completeRestore(self: *Forks, fixture: *Context, depth: u16, status: evm.Status) !void {
        const saved = self.restored orelse return;
        if (depth > saved.depth) return;
        self.restored.?.depth = depth -| 1;
        if (status == .success) return;
        const tx = saved.tx;
        const current = self.active(tx.world);
        if (current == saved.fork) return;
        const a = tx.allocator;
        try self.restoreSnapshot(tx);
        const working = try self.workspace(a, saved.revision);
        if (saved.isolated) {
            if (current) |id| {
                const prior = try working.slot(a, id);
                var copy = try tx.snapshotTestState();
                std.mem.swap(State, &copy, &prior.state);
                copy.deinit();
                prior.block = .{ .env = fixture.environment, .hash_head = fixture.block_hash_head };
            }
        }
        // Keep the caller's known accounts and slot values. Storage proofs for
        // subsequent misses must use roots from the newly selected block.
        var next = try tx.snapshotTestState();
        defer next.deinit();
        var backend = evm.World.init(a);
        defer backend.deinit();
        if (saved.fork) |id| {
            backend.remote = .{ .source = self.sources.items[id].source(), .test_revision = saved.revision };
            if (next.world.remote) |*old| {
                var owners = old.roots.keyIterator();
                while (owners.next()) |owner| {
                    if (!next.world.accounts.contains(owner.*) or next.world.complete_storage.contains(owner.*)) continue;
                    _ = backend.getBalance(owner.*);
                    try backend.requireAvailable();
                }
                std.mem.swap(@TypeOf(old.loaded_pages), &old.loaded_pages, &backend.remote.?.loaded_pages);
            }
        }
        std.mem.swap(@TypeOf(backend.remote), &backend.remote, &next.world.remote);
        try tx.replaceTestState(&next);
        fixture.environment = saved.block.env;
        fixture.block_hash_head = saved.block.hash_head;
    }

    const WorkingUndo = struct {
        forks: *Forks,
        previous: ?*Working,

        fn finish(opaque_state: *anyopaque, a: A, reverted: bool) void {
            const undo: *WorkingUndo = @ptrCast(@alignCast(opaque_state));
            if (reverted) undo.forks.working = undo.previous;
            a.destroy(undo);
        }
    };

    pub fn restoreSnapshot(self: *Forks, tx: *evm.Transaction) !void {
        const undo = try tx.allocator.create(WorkingUndo);
        errdefer tx.allocator.destroy(undo);
        undo.* = .{ .forks = self, .previous = self.working };
        try tx.recordTestHostUndo(.{ .context = undo, .finish = WorkingUndo.finish });
        self.working = null;
    }
};
