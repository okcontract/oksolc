// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

const std = @import("std");
const terminal = @import("terminal.zig");
const evm = @import("okevm");
const abi = @import("native_test_abi.zig");
const fixture = @import("native_test_context.zig");
const snapshot_state = @import("native_test_snapshot.zig");
const events = @import("native_test_events.zig");
const console_calls = @import("native_test_console.zig");
const codec = @import("native_test_codec.zig");
const Arguments = codec.Arguments;
const writeWords = codec.writeWords;
const writeDynamic = codec.writeDynamic;
const writeCheatcodeError = codec.writeCheatcodeError;
const writePadded = codec.writePadded;
const Mocks = @import("native_test_mocks.zig").Mocks;
const Files = @import("native_test_files.zig").Files;
const Forks = @import("native_test_forks.zig").Forks;

const cheatcodes: u160 = 0x7109709ecfa91a80626ff3989d68f67f5b1dd12d;
const failure_slot = @as(u256, std.mem.readInt(u48, "failed", .big)) << (26 * 8); // bytes32("failed")
const console: u160 = 0x636f6e736f6c652e6c6f67;
const addresses: []const u160 = &.{ cheatcodes, console };
const create2_deployer: u160 = 0x4e59b44847b379578588920ca78fbf26c0b4956c;
const create2_deployer_code = code: {
    // Runtime of the deterministic deployment proxy seeded in Foundry worlds.
    const hex = "7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe03601600081602082378035828234f58015156039578182fd5b8082525050506014600cf3";
    var bytes: [hex.len / 2]u8 = undefined;
    _ = std.fmt.hexToBytes(&bytes, hex) catch @compileError("Invalid deterministic deployment proxy bytecode");
    break :code bytes;
};

pub const Host = struct {
    io: ?std.Io = null,
    rpc_endpoints: @import("native_test_config.zig").Settings.Endpoints = .empty,

    forks: Forks = .{},
    allocator: std.mem.Allocator,
    fixture: fixture.Context,
    json_fixtures: @import("native_test_json.zig").Fixtures,
    code_size_limit: ?usize = null,
    max_generated_output_bytes: usize,
    variables: []const []const u8 = &.{},
    log_io: ?std.Io = null,
    allow_internal_expect_revert: bool = false,
    legacy_assertions: bool = false,
    assertion_failure: ?union(enum) {
        marker,
        revert_expectation: []const u8,
    } = null,
    services: ?*@import("native_test_services.zig").Services = null,
    resource_lease: ?*const @import("native_test_services.zig").WorkerLease = null,
    last_selector: ?u32 = null,
    skip_reason: ?[]const u8 = null,
    expected_revert: ?ExpectedRevert = null,
    pranks: std.ArrayList(Prank) = .empty,
    expected_events: events.Expectations = .{},
    expected_calls: events.Calls = .{},
    writes: @import("native_test_writes.zig").Writes = .{},
    mocks: Mocks = .{},
    files: Files = .{},
    callers: std.ArrayList(u160) = .empty,
    snapshots: std.ArrayList(?*Snapshot) = .empty,
    snapshot_deletions: std.ArrayList(usize) = .empty,
    last_call_gas: ?evm.TestHost.Gas = null,
    last_frame_gas: ?evm.TestHost.Gas = null,
    recorded_logs: ?usize = null,
    storage: std.ArrayList(StorageAccess) = .empty,
    assume_call_depth: ?u16 = null,
    gas_paused: bool = false,
    random: std.Random.DefaultPrng = .init(0),

    const StorageAccess = struct { address: u160, slot: u256, write: bool };
    const Snapshot = struct {
        state: evm.transaction.TestState,
        invocation: u64,
        environment: evm.TestHost.Environment,
        block_hash_head: ?usize,
    };

    const ExpectedRevert = struct {
        depth: u16,
        data: ?[]const u8,
        partial: bool,
    };

    const CallerMode = enum(u8) {
        none = 0,
        recurrent_broadcast = 2,
        prank = 3,
        recurrent_prank = 4,
    };

    const Prank = struct {
        depth: u16,
        owner: u160,
        sender: u160,
        origin: ?u160,
        repeated: bool,
        used: bool = false,
        broadcast: bool = false,
    };

    pub const FixtureCheckpoint = struct {
        forks: Forks.Mark,
        context: fixture.Context.Checkpoint,
        prank: ?Prank,
        mocks: Mocks.Checkpoint,
        files: Files.Checkpoint,
        snapshots: usize,
        snapshot_deletions: usize,
        gas_paused: bool,
    };

    pub fn checkpoint(self: *const Host) FixtureCheckpoint {
        // Only the root scope can survive between messages.
        std.debug.assert(self.pranks.items.len <= 1);
        return .{
            .context = self.fixture.checkpoint(),
            .forks = self.forks.mark(),
            .prank = self.pranks.last(),
            .mocks = self.mocks.checkpoint(),
            .files = self.files.checkpoint(),
            .snapshots = self.snapshots.items.len,
            .snapshot_deletions = self.snapshot_deletions.items.len,
            .gas_paused = self.gas_paused,
        };
    }

    pub fn restore(self: *Host, mark: FixtureCheckpoint) void {
        self.forks.restore(self.allocator, mark.forks);
        self.fixture.restore(self.allocator, mark.context);
        self.mocks.restore(self.allocator, mark.mocks);
        self.files.restore(self.allocator, mark.files);
        self.dropSnapshots(mark.snapshots);
        self.snapshot_deletions.items.len = mark.snapshot_deletions;
        self.gas_paused = mark.gas_paused;
        self.pranks.clearRetainingCapacity();
        if (mark.prank) |prank| self.pranks.appendAssumeCapacity(prank);
    }

    pub fn interface(self: *Host) evm.TestHost {
        return .{
            .addresses = addresses,
            .context = self,
            .environment = &self.fixture.environment,
            .code_size_limit = self.code_size_limit,
            .pause_gas = &self.gas_paused,
            .block_hashes = .{ .context = &self.fixture, .get = fixture.Context.blockHash },
            .etched_delegations = true,
            .call = dispatch,
            .before_call = beforeCall,
            .after_call = afterCall,
        };
    }

    pub fn deinit(self: *Host) void {
        self.forks.deinit(self.allocator);
        self.reset();
        self.fixture.deinit(self.allocator);
        self.json_fixtures.deinit();
        self.expected_events.deinit(self.allocator);
        self.expected_calls.deinit(self.allocator);
        self.writes.deinit(self.allocator);
        self.mocks.deinit(self.allocator);
        self.files.deinit(self.allocator);
        self.callers.deinit(self.allocator);
        self.dropSnapshots(0);
        self.snapshots.deinit(self.allocator);
        self.snapshot_deletions.deinit(self.allocator);
        self.storage.deinit(self.allocator);
        self.pranks.deinit(self.allocator);
    }

    pub fn reset(self: *Host) void {
        self.last_selector = null;
        self.files.resetReaders(self.allocator);
        if (self.assertion_failure) |failure| {
            if (failure == .revert_expectation) self.allocator.free(failure.revert_expectation);
        }
        self.assertion_failure = null;
        if (self.skip_reason) |reason| self.allocator.free(reason);
        self.skip_reason = null;
        self.clearRevert();
        self.expected_events.reset();
        self.expected_calls.reset(self.allocator);
        self.writes.reset(self.allocator);
        self.last_call_gas = null;
        self.last_frame_gas = null;
        self.recorded_logs = null;
        self.callers.clearRetainingCapacity();
        self.storage.clearRetainingCapacity();
        self.assume_call_depth = null;
    }

    fn clearRevert(self: *Host) void {
        if (self.expected_revert) |expected| {
            if (expected.data) |data| self.allocator.free(data);
            self.expected_revert = null;
        }
    }

    // Only a successful saved invocation can pass snapshots to another one.
    // Include inactive forks captured alongside the active world.
    pub fn finishSnapshots(self: *Host, mark: FixtureCheckpoint, rules: evm.profile.Rules) !void {
        for (self.snapshots.items[mark.snapshots..]) |slot| {
            const snapshot = slot orelse continue;
            try snapshot_state.finish(&snapshot.state, snapshot.environment.rules orelse rules);
        }
        for (self.forks.revisions.items[mark.forks.revisions..]) |*revision| {
            try snapshot_state.finish(&revision.state, revision.block.env.rules orelse rules);
        }
    }

    fn dropSnapshots(self: *Host, from: usize) void {
        for (self.snapshots.items[from..]) |slot| if (slot) |snapshot| self.destroySnapshot(snapshot);
        self.snapshots.items.len = from;
    }

    fn destroySnapshot(self: *Host, snapshot: *Snapshot) void {
        snapshot.state.deinit();
        self.allocator.destroy(snapshot);
    }

    pub fn seed(world: *evm.World) !void {
        // Solidity external calls can inspect code size before calling.
        // The executor intercepts calls to these addresses in test worlds.
        for (addresses) |address| try world.setCode(address, &.{0x00});
        try world.setCode(create2_deployer, &create2_deployer_code);
        try world.setNonce(create2_deployer, 1);
    }

    // forge-std's fail() can return normally. Read the final storage value
    // while the trial is live, including just before a snapshot replaces it.
    pub fn captureFailure(self: *Host, world: *evm.World) void {
        if (self.assertion_failure == null and world.getStorage(cheatcodes, failure_slot) != 0)
            self.assertion_failure = .marker;
    }

    // A legacy failed() getter may read the flag with vm.load. Keep this
    // probe separate from the test's expectations, mocks and return buffer.
    fn assertionLoad(_: ?*anyopaque, tx: *evm.Transaction, request: evm.TestHost.Request, allocator: std.mem.Allocator, output: *std.ArrayList(u8)) !void {
        if (request.data.len != 68 or std.mem.readInt(u32, request.data[0..4], .big) != 0x667f9d70)
            return error.TestHostReverted;
        const args: Arguments = .{ .data = request.data[4..] };
        const address = args.address(0) catch return error.TestHostReverted;
        try writeWords(allocator, output, &.{tx.world.getStorage(address, try args.number(1))});
    }

    pub fn checkLegacyAssertions(self: *Host, tx: *evm.Transaction, config: evm.Config, caller: u160, gas_limit: u64) !void {
        if (self.assertion_failure != null or !self.legacy_assertions) return;
        var probe = evm.Executor.initWithTestHost(self.allocator, config, .{
            .addresses = &.{cheatcodes},
            .environment = &self.fixture.environment,
            .call = assertionLoad,
        });
        defer probe.deinit();
        const mark = try tx.checkpoint();
        const result = probe.run(tx, .{
            .caller = caller,
            .to = self.forks.suite,
            .data = &.{ 0xba, 0x41, 0x4f, 0xa6 }, // failed()
            .gas_limit = gas_limit,
            .static = true,
        });
        try tx.revertCheckpoint(mark);
        const checked = try result;
        if (checked.status == .success and checked.output.len >= 32 and
            std.mem.readInt(u256, checked.output[0..32], .big) == 1)
            self.assertion_failure = .marker;
    }

    fn dispatch(
        context: ?*anyopaque,
        tx: *evm.Transaction,
        request: evm.TestHost.Request,
        allocator: std.mem.Allocator,
        output: *std.ArrayList(u8),
    ) !void {
        const self: *Host = @ptrCast(@alignCast(context.?));
        const data = request.data;
        self.last_selector = if (data.len >= 4) std.mem.readInt(u32, data[0..4], .big) else null;
        const selector = self.last_selector orelse return error.InvalidCheatcodeArguments;
        const args: Arguments = .{ .data = data[4..] };
        if (request.address == console) return consoleLog(self.log_io, selector, args);
        if (try assertCall(selector, args)) return;
        const env = &self.fixture.environment;
        switch (selector) {
            0x2f103f22 => return writeWords(allocator, output, &.{self.forks.active(tx.world) orelse return error.NoActiveFork}),
            0x2c667606 => { // getRawBlockHeader(uint256)
                const id = self.forks.active(tx.world) orelse return error.NoActiveFork;
                const number = std.math.cast(u64, try args.number(0)) orelse return error.InvalidCheatcodeArguments;
                const encoded = try self.forks.sources.items[id].rawHeader(allocator, number);
                defer allocator.free(encoded);
                return writeDynamic(allocator, output, encoded);
            },
            0x8bb75533 => return codec.writeSplit(allocator, output, try args.dynamic(0), try args.dynamic(1), self.max_generated_output_bytes), // split(string,string)
            0x31ba3498, 0x6ba3ba2b, 0x98680034, 0x71ee464d, 0x9ebf6827 => {
                if (request.static) return error.InvalidCheatcodeArguments;
                const id = if (selector == 0x9ebf6827)
                    std.math.cast(usize, try args.number(0)) orelse return error.UnknownForkId
                else id: {
                    const raw = try args.dynamic(0);
                    var scratch = std.heap.ArenaAllocator.init(self.allocator);
                    defer scratch.deinit();
                    const url = try self.forkUrl(scratch.allocator(), raw);
                    const height: ?u64 = if (selector == 0x6ba3ba2b or selector == 0x71ee464d)
                        std.math.cast(u64, try args.number(1)) orelse return error.InvalidCheatcodeArguments
                    else
                        null;
                    break :id try self.forks.create(self.allocator, self.io orelse return error.MissingForkIo, url, height);
                };
                if (selector != 0x9ebf6827) try writeWords(allocator, output, &.{id});
                if (selector != 0x31ba3498 and selector != 0x6ba3ba2b)
                    try self.forks.select(self.allocator, id, tx, &self.fixture, &.{ 0x1804c8ab1f12e6bbf3894d4083f33e07309d1f38, cheatcodes, console, create2_deployer, self.forks.suite });
                return;
            },
            0xdd82d13e, 0xc42a80a7 => { // skip(bool) and skip(bool,string)
                if (!(try args.boolean(0))) return;
                if (selector == 0xc42a80a7) {
                    const reason = try args.dynamic(1);
                    if (!std.unicode.utf8ValidateSlice(reason)) return error.InvalidCheatcodeArguments;
                    self.skip_reason = try self.allocator.dupe(u8, reason);
                }
                return error.TestSkipped;
            },
            0xd930a0e6 => { // projectRoot()
                const resources = self.services orelse return error.MissingTestProject;
                return writeDynamic(allocator, output, resources.project_root);
            },
            0xd323826a => { // computeCreate2Address(bytes32,bytes32,address)
                const address = evm.address.create2FromHash(try args.address(2), try args.number(0), (try args.slot(1)).*);
                return writeWords(allocator, output, &.{address});
            },
            0xa7ed3885 => return writeRlp(args, allocator, output), // toRlp(bytes[])
            0x9cd23835, 0x9711715a => { // snapshotState() and snapshot()
                if (request.static) return error.StaticCheatcodeMutation;
                try writeWords(allocator, output, &.{self.snapshots.items.len});
                try self.snapshots.ensureUnusedCapacity(self.allocator, 1);
                const snapshot = try self.allocator.create(Snapshot);
                errdefer self.allocator.destroy(snapshot);
                var state = try tx.snapshotTestState();
                errdefer state.deinit();
                // The EIP-161 touch of address 3 lives outside the undo journal.
                if (tx.ripemd_touched) try state.active.?.touched.put(3, {});
                if (state.world.remote) |*remote| remote.test_revision = try self.forks.capture(self.allocator, tx.world);
                snapshot.* = .{
                    .state = state,
                    .invocation = self.forks.invocation,
                    .environment = env.*,
                    .block_hash_head = self.fixture.block_hash_head,
                };
                self.snapshots.appendAssumeCapacity(snapshot);
                return;
            },
            0xc2527405, 0x44d7f0a4, 0x3a1985dc => { // revertToState and revertToStateAndDelete
                if (request.static) return error.StaticCheatcodeMutation;
                const index = std.math.cast(usize, try args.number(0)) orelse return writeWords(allocator, output, &.{0});
                if (index >= self.snapshots.items.len) return writeWords(allocator, output, &.{0});
                if (std.mem.findScalar(usize, self.snapshot_deletions.items, index) != null)
                    return writeWords(allocator, output, &.{0});
                const snapshot = self.snapshots.items[index] orelse return writeWords(allocator, output, &.{0});
                const deleting = selector == 0x3a1985dc;
                const inherited = snapshot.invocation != self.forks.invocation;
                if (deleting and inherited) try self.snapshot_deletions.ensureUnusedCapacity(self.allocator, 1);
                try writeWords(allocator, output, &.{1});
                const changes_fork = self.forks.active(tx.world) != self.forks.active(&snapshot.state.world);
                self.captureFailure(tx.world);
                try self.fixture.journalSnapshotBlock(tx, changes_fork, snapshot.block_hash_head);
                try self.forks.restoreSnapshot(tx);
                const callers = try self.activeCallers(request.depth, request.caller);
                try snapshot_state.restore(tx, &snapshot.state, callers);
                try self.writes.noteRestore(tx, request.depth);
                env.* = snapshot.environment;
                self.fixture.block_hash_head = snapshot.block_hash_head;
                if (changes_fork or self.forks.restored != null)
                    self.forks.noteRestore(tx, request.depth, &self.fixture);
                if (deleting) {
                    if (inherited) {
                        // Fixture rollback can make a setup snapshot visible again.
                        self.snapshot_deletions.appendAssumeCapacity(index);
                    } else {
                        self.destroySnapshot(snapshot);
                        self.snapshots.items[index] = null;
                    }
                }
                return;
            },
            0x943d7209 => { // executeTransaction(bytes)
                if (request.static) return error.StaticCheatcodeMutation;
                return @import("native_test_transactions.zig").execute(tx, &self.fixture, &self.writes, request.depth, try args.dynamic(0), allocator, output);
            },
            0xd1a5b36f, 0x2bcd50e0 => { // pauseGasMetering() and resumeGasMetering()
                if (request.static) return error.StaticCheatcodeMutation;
                self.gas_paused = selector == 0xd1a5b36f;
                return;
            },
            0x40ff9f21 => { // cool(address)
                if (request.static) return error.StaticCheatcodeMutation;
                return tx.coolTestAccount(try args.address(0));
            },
            0x7fb5297f, 0x7fec2a8d, 0xce817d47 => { // startBroadcast overloads
                if (request.static or request.depth == 0 or self.pranks.last() != null)
                    return error.InvalidPrank;
                const account = switch (selector) {
                    0x7fec2a8d => try args.address(0),
                    0xce817d47 => (try fixture.Wallet.init(try args.number(0))).address,
                    else => request.origin,
                };
                _ = try tx.warmAccount(account);
                return self.pranks.append(self.allocator, .{
                    .depth = request.depth,
                    .owner = request.caller,
                    .sender = account,
                    .origin = account,
                    .repeated = true,
                    .broadcast = true,
                });
            },
            0x76eadd36 => { // stopBroadcast()
                if (request.static) return error.StaticCheatcodeMutation;
                if (self.pranks.last()) |prank| if (prank.broadcast) self.endPrank(request.depth);
                return;
            },
            0x4ad0bac9 => { // readCallers()
                if (self.pranks.last()) |prank| {
                    const owner = prank.depth == request.depth and prank.owner == request.caller;
                    const child = !prank.broadcast and prank.used and prank.depth < request.depth;
                    if (owner or child) {
                        const mode: CallerMode = if (prank.broadcast) .recurrent_broadcast else if (prank.repeated) .recurrent_prank else .prank;
                        return writeWords(allocator, output, &.{ @backingInt(mode), prank.sender, prank.origin orelse request.origin });
                    }
                }
                return writeWords(allocator, output, &.{ @backingInt(CallerMode.none), request.origin, request.origin });
            },
            0xb96213e4, 0x81409b91, 0xdbaad147, 0xd23cd037 => { // mockCall and mockCallRevert
                if (request.static) return error.StaticCheatcodeMutation;
                const with_value = selector == 0x81409b91 or selector == 0xd23cd037;
                const reverted = selector == 0xdbaad147 or selector == 0xd23cd037;
                const target = try args.address(0);
                const index: usize = if (with_value) 2 else 1;
                const value = if (with_value) try args.number(1) else null;
                const input = try args.dynamic(index);
                const response = try args.dynamic(index + 1);
                _ = try tx.warmAccount(target);
                if (tx.world.getCode(target).len == 0) try tx.setCode(target, &.{0});
                return self.mocks.add(self.allocator, target, value, input, response, reverted);
            },
            0x3fdf4e15 => { // clearMockedCalls()
                if (request.static) return error.StaticCheatcodeMutation;
                self.mocks.clear();
                return;
            },
            0xe5d6bf02, 0x1f7b4f30, 0x4049ddd2, 0x39b37ab0, 0x48f50c0f, 0xff483c54, 0x3b925549, 0x9cb1c0d4, 0x6d315d7e => {
                if (request.static) return error.StaticCheatcodeMutation;
                const value = try args.number(0);
                switch (selector) {
                    0xe5d6bf02 => env.timestamp = value, // warp
                    0x1f7b4f30 => env.block_number = value, // roll
                    0x4049ddd2 => env.chain_id = value,
                    0x39b37ab0 => {
                        env.base_fee = value;
                        env.base_fee_overridden = true;
                    },
                    0x48f50c0f => {
                        env.gas_price = value;
                        env.gas_price_overridden = true;
                    },
                    0xff483c54 => env.coinbase = try args.address(0),
                    0x6d315d7e => env.blob_base_fee = value,
                    else => env.prev_randao = value,
                }
                return;
            },
            0x796b89b9 => return writeWords(allocator, output, &.{env.timestamp}),
            0x42cbb15c => return writeWords(allocator, output, &.{env.block_number}),
            0x3408e470 => return writeWords(allocator, output, &.{env.chain_id}),
            0xb13f272b => return writeWords(allocator, output, &.{env.base_fee}),
            0x1f6d6ef7 => return writeWords(allocator, output, &.{env.blob_base_fee}),
            0x5314b54a => { // setBlockhash(uint256,bytes32)
                if (request.static) return error.StaticCheatcodeMutation;
                return self.fixture.setBlockHash(self.allocator, try args.number(0), try args.number(1));
            },
            0xf877cb19, 0xd145736c, 0x561fe540, 0x4777f3cf, 0x5e97348f, 0x97949042, 0x350d56bf, 0xc1978d1f, 0x7ed1ec7d, 0xb4a85892 => return self.readEnvironment(selector, args, allocator, output),
            0x3d5923ee => { // setEnv(string,string)
                if (request.static) return error.StaticCheatcodeMutation;
                return self.fixture.setVariable(self.allocator, try args.dynamic(0), try args.dynamic(1));
            },
            0x8d1cc925, 0x3ebf73b4 => { // getCode and getDeployedCode
                const resources = self.services orelse return error.UnknownTestArtifact;
                const bytes = try resources.code(allocator, try args.dynamic(0), selector == 0x3ebf73b4, self.resource_lease);
                defer allocator.free(bytes);
                return writeDynamic(allocator, output, bytes);
            },
            0x60f9bb11, 0x16ed7bc4 => { // readFile and readFileBinary
                const resources = self.services orelse return error.TestFileReadDenied;
                const bytes = try self.files.read(self.allocator, resources, try args.dynamic(0), self.resource_lease);
                if (selector == 0x60f9bb11 and !std.unicode.utf8ValidateSlice(bytes)) return error.InvalidTestTextFile;
                return writeDynamic(allocator, output, bytes);
            },
            0x70f55728 => { // readLine(string)
                const resources = self.services orelse return error.TestFileReadDenied;
                const line = self.files.readLine(self.allocator, resources, try args.dynamic(0), self.resource_lease) catch |err| {
                    const message = switch (err) {
                        error.TestFileNotFound => "vm.readLine: file not found",
                        error.InvalidTestTextFile => "vm.readLine: invalid UTF-8",
                        else => return err,
                    };
                    try writeCheatcodeError(allocator, output, message);
                    return error.TestHostReverted;
                };
                return writeDynamic(allocator, output, line);
            },
            0x48c3241f => { // closeFile(string)
                const resources = self.services orelse return error.TestFileReadDenied;
                return self.files.closeFile(self.allocator, resources, try args.dynamic(0));
            },
            0x2b589b28, 0x995d5b03 => { // lastCallGas and lastFrameGas
                const gas = (if (selector == 0x2b589b28) self.last_call_gas else self.last_frame_gas) orelse return error.NoGasObservation;
                return writeWords(allocator, output, &.{
                    gas.limit, gas.limit - gas.remaining, 0, @bitCast(@as(i256, gas.refund)), gas.remaining, 0,
                });
            },
            0x440ed10d, 0x86b9620d, 0x491cc7c2, 0x81bad6f3, 0xc948db5e, 0x71c95899 => {
                if (request.static or request.depth == 0) return error.InvalidEventExpectation;
                const anonymous = selector == 0xc948db5e or selector == 0x71c95899;
                var topics: [4]bool = @splat(true);
                var check_data = true;
                if (selector != 0x440ed10d and selector != 0x86b9620d) {
                    const first: usize = if (anonymous) 0 else 1;
                    for (first..4) |index| topics[index] = try args.boolean(index - first);
                    check_data = try args.boolean(4 - first);
                }
                const emitter: ?u160 = switch (selector) {
                    0x86b9620d => try args.address(0),
                    0x81bad6f3 => try args.address(4),
                    0x71c95899 => try args.address(5),
                    else => null,
                };
                return self.expected_events.expect(self.allocator, .{
                    .depth = request.depth,
                    .owner = request.caller,
                    .topics = topics,
                    .check_data = check_data,
                    .emitter = emitter,
                    .anonymous = anonymous,
                    .first_log = tx.logs.items.len,
                });
            },
            0xbd6af434, 0xc1adbbff, 0xf30c7ba3, 0xa2b1a1ae => { // expectCall overloads
                if (request.static or request.depth == 0) return error.InvalidCallExpectation;
                const with_value = selector == 0xf30c7ba3 or selector == 0xa2b1a1ae;
                const exact = selector == 0xc1adbbff or selector == 0xa2b1a1ae;
                const data_index: usize = if (with_value) 2 else 1;
                return self.expected_calls.expect(self.allocator, .{
                    .target = try args.address(0),
                    .value = if (with_value) try args.number(1) else null,
                    .data = try args.dynamic(data_index),
                    .exact = exact,
                    .count = if (exact) std.math.cast(u64, try args.number(data_index + 1)) orelse return error.InvalidCallExpectation else 1,
                });
            },
            0x266cf109 => { // record()
                self.storage.clearRetainingCapacity();
                tx.storage_observer = .{ .context = self, .observe = recordStorage };
                return;
            },
            0x65bc9481 => return self.writeAccesses(allocator, output, try args.address(0)),
            0x41af2f52 => { // recordLogs()
                self.recorded_logs = tx.logs.items.len;
                return;
            },
            0x191553a4 => { // getRecordedLogs()
                const start = @min(self.recorded_logs orelse tx.logs.items.len, tx.logs.items.len);
                if (self.recorded_logs != null) self.recorded_logs = tx.logs.items.len;
                return writeLogs(allocator, output, tx.logs.items[start..]);
            },
            0xc657c718 => { // label(address,string)
                if (request.static) return error.StaticCheatcodeMutation;
                return self.fixture.setLabel(self.allocator, try args.address(0), try args.dynamic(1));
            },
            0x28a249b0 => { // getLabel(address)
                const address = try args.address(0);
                if (self.fixture.label(address)) |name| return writeDynamic(allocator, output, name);
                var text: [64]u8 = undefined;
                const name = try std.mem.print(&text, "unlabeled: [0x{x:0>40}]", .{address});
                return writeDynamic(allocator, output, name);
            },
            0xffa18649 => { // addr(uint256)
                const wallet = try fixture.Wallet.init(try args.number(0));
                return writeWords(allocator, output, &.{wallet.address});
            },
            0xc453949e => { // publicKeyP256(uint256)
                const point = try fixture.p256PublicKey(try args.number(0));
                return writeWords(allocator, output, &point);
            },
            0x83211b40 => { // signP256(uint256,bytes32)
                const signature = try fixture.signP256(try args.number(0), (try args.slot(1)).*);
                return writeWords(allocator, output, &signature);
            },
            0xd5bee9f5 => return writeWords(allocator, output, &.{self.random.random().int(u160)}),
            0x25124730 => return writeWords(allocator, output, &.{self.random.random().int(u256)}), // randomUint()
            0x6c5d32a9 => { // randomBytes(uint256)
                const length = std.math.cast(usize, try args.number(0)) orelse return error.TestHostOutputTooLarge;
                const bytes = try codec.reserveDynamic(allocator, output, length, self.max_generated_output_bytes);
                self.random.random().bytes(bytes);
                return;
            },
            0xa5cbfe65, 0xc8bd0e4a => { // toBase64 and toBase64URL
                const encoder = if (selector == 0xa5cbfe65) std.base64.standard.Encoder else std.base64.url_safe_no_pad.Encoder;
                const bytes = try args.dynamic(0);
                const payload = try codec.reserveDynamic(allocator, output, encoder.calcSize(bytes.len), self.max_generated_output_bytes);
                _ = encoder.encode(payload, bytes);
                return;
            },
            0x74637a7a => { // computeCreateAddress(address,uint256)
                const nonce = std.math.cast(u64, try args.number(1)) orelse return error.InvalidCheatcodeArguments;
                return writeWords(allocator, output, &.{evm.address.create(try args.address(0), nonce)});
            },
            0xe341eaa4, 0xb25c5a25 => { // sign with a private key or a Wallet tuple
                const key_index: usize = if (selector == 0xe341eaa4) 0 else 3;
                const wallet = try fixture.Wallet.init(try args.number(key_index));
                const signature = try wallet.sign((try args.slot(key_index + 1)).*);
                return writeWords(allocator, output, &signature);
            },
            0xc7fa7288 => { // signAndAttachDelegation(address,uint256)
                if (request.static) return error.StaticCheatcodeMutation;
                if (!tx.fork.atLeast(.prague)) return error.DelegationUnavailable;
                const implementation = try args.address(0);
                const wallet = try fixture.Wallet.init(try args.number(1));
                const nonce = if (self.fixture.delegationNonce(wallet.address)) |last|
                    std.math.add(u64, last, 1) catch return error.InvalidCheatcodeArguments
                else
                    tx.world.getNonce(wallet.address);
                const signature = try wallet.sign(evm.authorization.signingHash(env.chain_id, implementation, nonce));
                try writeWords(allocator, output, &.{ signature[0] - 27, signature[1], signature[2], nonce, implementation });
                _ = try tx.warmAccount(wallet.address);
                const indicator = evm.authorization.indicator(implementation);
                try tx.setCode(wallet.address, if (implementation == 0) &.{} else &indicator);
                try self.fixture.recordDelegation(self.allocator, wallet.address, nonce);
                return;
            },
            0x7404f1d2, 0x7a675bb6, 0xed7c5462 => { // createWallet overloads
                if (request.static) return error.StaticCheatcodeMutation;
                const label: ?[]const u8 = switch (selector) {
                    0x7404f1d2 => try args.dynamic(0),
                    0xed7c5462 => try args.dynamic(1),
                    else => null,
                };
                const key = if (selector == 0x7404f1d2) fixture.keyFromLabel(label.?) else try args.number(0);
                const wallet = try fixture.Wallet.init(key);
                if (label) |name| try self.fixture.setLabel(self.allocator, wallet.address, name);
                return writeWords(allocator, output, &.{ wallet.address, wallet.x, wallet.y, key });
            },
            0x2d0335ab => { // getNonce(address)
                const owner = try args.address(0);
                _ = try tx.warmAccount(owner);
                return writeWords(allocator, output, &.{tx.world.getNonce(owner)});
            },
            0xf8e18b57, 0x9b67b21c => { // setNonce and setNonceUnsafe
                if (request.static) return error.StaticCheatcodeMutation;
                const address = try args.address(0);
                const nonce = std.math.cast(u64, try args.number(1)) orelse return error.InvalidCheatcodeArguments;
                if (selector == 0xf8e18b57 and nonce < tx.world.getNonce(address)) return error.NonceWouldDecrease;
                _ = try tx.warmAccount(address);
                return self.writes.set(tx, request.depth, address, .nonce, nonce);
            },
            0x56ca623e, 0x6900a3ae, 0xa322c40e, 0xb11a19e8, 0x71dce7da, 0x71aad10d => return toString(selector, args, allocator, output),
            0xf4844814, 0xc31eb0e0, 0xf28dceb3, 0x11fb5b9c => { // expectRevert overloads
                if (request.static or request.depth == 0 or self.expected_revert != null) return error.InvalidRevertExpectation;
                const reason: ?[]const u8 = switch (selector) {
                    0xf4844814 => null,
                    0xf28dceb3 => try args.dynamic(0),
                    else => (try args.slot(0))[0..4],
                };
                self.expected_revert = .{
                    .depth = request.depth,
                    .data = if (reason) |bytes| try self.allocator.dupe(u8, bytes) else null,
                    .partial = selector == 0x11fb5b9c,
                };
                return;
            },
            0xb4d6c782 => { // etch(address,bytes)
                if (request.static) return error.StaticCheatcodeMutation;
                const address = try args.address(0);
                const code = try args.dynamic(1);
                _ = try tx.warmAccount(address);
                return tx.setCode(address, code);
            },
            0x4c63e562 => { // assume(bool)
                const condition = try args.number(0);
                if (condition > 1) return error.InvalidCheatcodeArguments;
                if (condition == 0) return error.AssumptionRejected;
                return;
            },
            0x285b366a => { // assumeNoRevert()
                if (request.depth == 0 or self.assume_call_depth != null) return error.InvalidAssumption;
                self.assume_call_depth = request.depth;
                return;
            },
            0xca669fa7, 0x47e50cce, 0x06447d56, 0x45b56078 => { // prank and startPrank
                if (request.static or request.depth == 0) return error.InvalidPrank;
                const prank: Prank = .{
                    .depth = request.depth,
                    .owner = request.caller,
                    .sender = try args.address(0),
                    .origin = if (selector == 0x47e50cce or selector == 0x45b56078) try args.address(1) else null,
                    .repeated = selector == 0x06447d56 or selector == 0x45b56078,
                };
                const current = self.pranks.last();
                if (current) |prior| {
                    if (prior.broadcast or !prior.used or prior.repeated != prank.repeated) return error.InvalidPrank;
                }
                _ = try tx.warmAccount(prank.sender);
                if (current) |prior| if (prior.depth == prank.depth) {
                    self.pranks.items[self.pranks.items.len - 1] = prank;
                    return;
                };
                return self.pranks.append(self.allocator, prank);
            },
            0x90c5013b => { // stopPrank()
                if (request.static) return error.StaticCheatcodeMutation;
                self.endPrank(request.depth);
                return;
            },
            else => {},
        }
        if (try self.json_fixtures.call(selector, args, allocator, output)) return;
        if (!request.static) if (self.services) |resources| {
            if (try self.files.call(self.allocator, resources, selector, args, allocator, output, self.resource_lease)) return;
        };
        const size: usize = switch (selector) {
            0xc88a5e6d, 0x667f9d70 => 68, // deal(address,uint256), load(address,bytes32)
            0x70ca10bb => 100, // store(address,bytes32,bytes32)
            else => return error.UnsupportedCheatcode,
        };
        if (data.len != size) return error.InvalidCheatcodeArguments;
        const address = try args.address(0);
        const word = try args.number(1);
        if (selector != 0x667f9d70 and request.static) return error.StaticCheatcodeMutation;
        _ = try tx.warmAccount(address);
        if (selector == 0xc88a5e6d) return self.writes.set(tx, request.depth, address, .balance, word);
        _ = try tx.warmStorage(address, word);
        if (selector == 0x667f9d70) {
            var result: [32]u8 = undefined;
            std.mem.writeInt(u256, &result, tx.world.getStorage(address, word), .big);
            return output.appendSlice(allocator, &result);
        }
        return tx.setStorage(address, word, std.mem.readInt(u256, data[68..100], .big));
    }

    fn endPrank(self: *Host, depth: u16) void {
        if (self.pranks.last()) |prank| {
            if (prank.depth == depth) _ = self.pranks.pop();
        }
    }

    // Ordinary calls and creates pass through beforeCall. Cheatcodes go
    // directly to dispatch. A new caller at a depth replaces any completed
    // sibling, leaving exactly the ancestors that will resume after restore.
    fn activeCallers(self: *Host, depth: u16, caller: u160) ![]const u160 {
        if (depth == 0) return &.{};
        self.callers.shrinkRetainingCapacity(depth - 1);
        try self.callers.append(self.allocator, caller);
        return self.callers.items;
    }

    fn beforeCall(context: ?*anyopaque, entry: evm.TestHost.CallEntry) !evm.TestHost.CallerOverride {
        const self: *Host = @ptrCast(@alignCast(context.?));
        _ = try self.activeCallers(entry.depth, entry.caller);
        try self.expected_events.capture(self.allocator, entry);
        self.expected_calls.observe(entry);
        const response = self.mocks.response(entry);
        const prank = self.pranks.last() orelse return .{ .response = response };
        if (prank.depth != entry.depth or prank.owner != entry.caller) return .{ .response = response };
        if (entry.kind) |kind| if (kind != .call and kind != .staticcall) return .{ .response = response };
        self.pranks.items[self.pranks.items.len - 1].used = true;
        return .{
            .sender = prank.sender,
            .origin = prank.origin,
            .response = response,
            .increment_nonce = prank.broadcast and entry.kind == .call and !entry.static,
        };
    }

    fn afterCall(context: ?*anyopaque, completion: evm.TestHost.Completion, allocator: std.mem.Allocator, output: *std.ArrayList(u8)) !evm.Status {
        const self: *Host = @ptrCast(@alignCast(context.?));
        try self.forks.completeRestore(&self.fixture, completion.depth, completion.status);
        try self.writes.complete(completion.depth, completion.status);
        self.last_frame_gas = completion.gas;
        if (!completion.creation) self.last_call_gas = completion.gas;
        try self.expected_events.complete(self.allocator, completion);
        if (self.assume_call_depth) |depth| {
            if (depth == completion.depth) {
                self.assume_call_depth = null;
                if (completion.status == .revert) return error.AssumptionRejected;
            } else if (depth == completion.depth + 1) {
                self.assume_call_depth = null;
            }
        }
        self.endPrank(completion.depth + 1);
        if (self.pranks.last()) |prank| {
            if (!prank.repeated and prank.used and prank.depth == completion.depth) _ = self.pranks.pop();
        }
        const expected = self.expected_revert orelse return completion.status;
        const internal = completion.depth + 1 == expected.depth;
        if (!internal and expected.depth != completion.depth) return completion.status;
        defer self.clearRevert();
        if ((internal and !self.allow_internal_expect_revert) or completion.status == .success)
            return self.failRevertExpectation(allocator, output, "next call did not revert as expected");
        if (!revertMatches(expected, output.items)) {
            const message = try allocator.print("Error != expected error: 0x{x} != 0x{x}", .{ output.items, expected.data.? });
            defer allocator.free(message);
            return self.failRevertExpectation(allocator, output, message);
        }
        // Forge gives the caller successful dummy return data after matching
        // an expected revert. The failed child's state is already rolled back.
        output.clearRetainingCapacity();
        if (!completion.creation) try output.appendNTimes(allocator, 0, 8192);
        return .success;
    }

    fn failRevertExpectation(self: *Host, allocator: std.mem.Allocator, output: *std.ArrayList(u8), message: []const u8) !evm.Status {
        // Solidity can catch the error or ignore the CALL/CREATE result. Keep
        // the first failed check outside the EVM journal until the trial ends.
        if (self.assertion_failure == null)
            self.assertion_failure = .{ .revert_expectation = try self.allocator.dupe(u8, message) };
        try writeCheatcodeError(allocator, output, message);
        return .revert;
    }

    pub fn consumeInternalRevert(self: *Host, output: []const u8) !bool {
        if (!self.allow_internal_expect_revert) return false;
        const expected = self.expected_revert orelse return false;
        if (expected.depth != 1) return false;
        defer self.clearRevert();
        if (!revertMatches(expected, output)) return error.RevertReasonMismatch;
        return true;
    }

    fn revertMatches(expectation: ExpectedRevert, actual: []const u8) bool {
        const reason = expectation.data orelse return true;
        if (expectation.partial) return std.mem.startsWith(u8, actual, reason);
        return std.mem.eql(u8, actual, reason) or
            if (errorString(actual)) |message| std.mem.eql(u8, message, reason) else false;
    }

    fn configuredVariable(self: *const Host, key: []const u8) ?[]const u8 {
        return self.fixture.variable(key) orelse self.testVariable(key);
    }

    fn forkUrl(self: *const Host, a: std.mem.Allocator, raw: []const u8) ![]const u8 {
        const template = self.rpc_endpoints.get(raw) orelse raw;
        var rest = template;
        var result: std.Io.Writer.Allocating = .init(a);
        defer result.deinit();
        while (std.mem.find(u8, rest, "${")) |start| {
            try result.writer.writeAll(rest[0..start]);
            rest = rest[start + 2 ..];
            const end = std.mem.findScalar(u8, rest, '}') orelse return error.InvalidForkUrl;
            const key = rest[0..end];
            const value = self.configuredVariable(key) orelse return error.MissingForkEnvironmentVariable;
            try result.writer.writeAll(value);
            rest = rest[end + 1 ..];
        }
        try result.writer.writeAll(rest);
        // Source.open checks the entire expanded value against the caller's grants.
        return result.toOwnedSlice();
    }

    fn testVariable(self: *const Host, key: []const u8) ?[]const u8 {
        var index = self.variables.len;
        while (index != 0) {
            index -= 1;
            const assignment = self.variables[index];
            const separator = std.mem.findScalar(u8, assignment, '=').?;
            if (std.mem.eql(u8, key, assignment[0..separator])) return assignment[separator + 1 ..];
        }
        return null;
    }

    fn readEnvironment(self: *const Host, selector: u32, args: Arguments, allocator: std.mem.Allocator, output: *std.ArrayList(u8)) !void {
        const name = try args.dynamic(0);
        if (self.configuredVariable(name)) |value| {
            return switch (selector) {
                0xf877cb19, 0xd145736c => writeDynamic(allocator, output, value),
                0x561fe540, 0x350d56bf => writeWords(allocator, output, &.{std.fmt.parseInt(u160, value, 0) catch return error.InvalidTestEnvironmentValue}),
                0x5e97348f, 0xc1978d1f, 0x97949042, 0xb4a85892 => writeWords(allocator, output, &.{std.fmt.parseInt(u256, value, 0) catch return error.InvalidTestEnvironmentValue}),
                else => {
                    if (std.ascii.eqlIgnoreCase(value, "true")) return writeWords(allocator, output, &.{1});
                    if (std.ascii.eqlIgnoreCase(value, "false")) return writeWords(allocator, output, &.{0});
                    return error.InvalidTestEnvironmentValue;
                },
            };
        }
        const required_cheatcode: ?[]const u8 = switch (selector) {
            0xf877cb19 => "envString",
            0x97949042 => "envUint",
            0x350d56bf => "envAddress",
            0xc1978d1f => "envBytes32",
            0x7ed1ec7d => "envBool",
            else => null,
        };
        if (required_cheatcode) |cheatcode| {
            const message = try allocator.print("vm.{s}: environment variable \"{s}\" not found", .{ cheatcode, name });
            defer allocator.free(message);
            try writeCheatcodeError(allocator, output, message);
            return error.TestHostReverted;
        }
        return switch (selector) {
            0xd145736c => writeDynamic(allocator, output, try args.dynamic(1)),
            0x561fe540 => writeWords(allocator, output, &.{try args.address(1)}),
            0x4777f3cf => writeWords(allocator, output, &.{@intFromBool(try args.boolean(1))}),
            else => writeWords(allocator, output, &.{try args.number(1)}),
        };
    }

    fn recordStorage(context: *anyopaque, address: u160, slot: u256, write: bool) !void {
        const self: *Host = @ptrCast(@alignCast(context));
        try self.storage.append(self.allocator, .{ .address = address, .slot = slot, .write = write });
    }

    fn writeAccesses(self: Host, allocator: std.mem.Allocator, output: *std.ArrayList(u8), address: u160) !void {
        var read_count: usize = 0;
        var writes: usize = 0;
        for (self.storage.items) |entry| {
            if (entry.address != address) continue;
            read_count += 1;
            writes += @intFromBool(entry.write);
        }
        try writeWords(allocator, output, &.{ 64, 96 + 32 * read_count, read_count });
        for (self.storage.items) |entry| if (entry.address == address) try writeWords(allocator, output, &.{entry.slot});
        try writeWords(allocator, output, &.{writes});
        for (self.storage.items) |entry| {
            if (entry.address == address and entry.write) try writeWords(allocator, output, &.{entry.slot});
        }
    }
};

fn writeLogs(allocator: std.mem.Allocator, output: *std.ArrayList(u8), logs: []const evm.transaction.Log) !void {
    try writeWords(allocator, output, &.{ 32, logs.len });
    var offset = logs.len * 32;
    for (logs) |log| {
        try writeWords(allocator, output, &.{offset});
        offset += 160 + @as(usize, log.topic_count) * 32 + std.mem.alignForward(usize, log.data.len, 32);
    }
    for (logs) |log| {
        const topics = log.topics[0..log.topic_count];
        try writeWords(allocator, output, &.{ 96, 128 + topics.len * 32, log.address, topics.len });
        try writeWords(allocator, output, topics);
        try writeWords(allocator, output, &.{log.data.len});
        try writePadded(allocator, output, log.data);
    }
}

fn writeRlp(args: Arguments, allocator: std.mem.Allocator, output: *std.ArrayList(u8)) !void {
    const body = try args.tail(0);
    const count = std.mem.readInt(u256, body[0..32], .big);
    const fields: Arguments = .{ .data = body[32..] };
    if (count > fields.data.len / 32) return error.InvalidCheatcodeArguments;
    var payload: std.Io.Writer.Allocating = .init(allocator);
    defer payload.deinit();
    for (0..@intCast(count)) |index| try evm.rlp.writeBytes(&payload.writer, try fields.dynamic(index));
    const bytes = payload.written();
    var buffer: [9]u8 = undefined;
    const prefix = evm.rlp.prefix(true, bytes.len, &buffer);
    const length = prefix.len + bytes.len;
    try writeWords(allocator, output, &.{ 32, length });
    try output.appendSlice(allocator, prefix);
    try output.appendSlice(allocator, bytes);
    try output.appendNTimes(allocator, 0, std.mem.alignForward(usize, length, 32) - length);
}

fn consoleLog(io: ?std.Io, selector: u32, args: Arguments) !void {
    const format = console_calls.find(selector) orelse return error.UnsupportedConsoleCall;
    if (args.data.len < @as(usize, format.len) * 32) return error.InvalidCheatcodeArguments;
    // Quiet mode still validates the ABI, including dynamic offsets.
    for (format.types[0..format.len], 0..) |argument, index| switch (argument) {
        .string, .bytes => {
            _ = try args.dynamic(index);
        },
        .boolean => {
            _ = try args.boolean(index);
        },
        .address => {
            _ = try args.address(index);
        },
        else => {},
    };
    const output_io = io orelse return;
    var buffer: [2048]u8 = undefined;
    const output = try output_io.lockStderr(&buffer, null);
    defer output_io.unlockStderr();
    const writer = &output.file_writer.interface;
    try terminal.styled(terminal.stderr(writer), .cyan, "console", .{});
    for (format.types[0..format.len], 0..) |argument, index| {
        try writer.writeByte(' ');
        switch (argument) {
            .string => try writer.print("{f}", .{terminal.text(try args.dynamic(index))}),
            .unsigned => try writer.print("{d}", .{try args.number(index)}),
            .signed => try writer.print("{d}", .{try signed(args, index)}),
            .address => try writer.print("0x{x:0>40}", .{try args.address(index)}),
            .boolean => try writer.writeAll(if (try args.boolean(index)) "true" else "false"),
            .bytes, .fixed => {
                const bytes = if (argument == .bytes) try args.dynamic(index) else (try args.slot(index))[0..format.fixed_len];
                try writer.writeAll("0x");
                for (bytes) |byte| try writer.print("{x:0>2}", .{byte});
            },
        }
    }
    try writer.writeByte('\n');
    try writer.flush();
}

fn toString(selector: u32, args: Arguments, allocator: std.mem.Allocator, output: *std.ArrayList(u8)) !void {
    if (selector == 0x71dce7da) return writeDynamic(allocator, output, if (try args.boolean(0)) "true" else "false");
    const text = switch (selector) {
        0x56ca623e => try fixture.checksumAddress(allocator, try args.address(0)),
        0x6900a3ae => try allocator.print("{d}", .{try args.number(0)}),
        0xa322c40e => try allocator.print("{d}", .{try signed(args, 0)}),
        0xb11a19e8 => try abi.hexData(allocator, try args.slot(0)),
        0x71aad10d => try abi.hexData(allocator, try args.dynamic(0)),
        else => unreachable,
    };
    defer allocator.free(text);
    return writeDynamic(allocator, output, text);
}

pub fn errorString(data: []const u8) ?[]const u8 {
    if (data.len < 4 or std.mem.readInt(u32, data[0..4], .big) != 0x08c379a0) return null;
    return (Arguments{ .data = data[4..] }).dynamic(0) catch null;
}

fn assertCall(selector: u32, args: Arguments) !bool {
    const passed = switch (selector) {
        0x0c9fd581, 0xa34edc03 => (try args.number(0)) == 1, // assertTrue
        0xa5982885, 0x7ba04809 => (try args.number(0)) == 0, // assertFalse
        // assertEq and its optional-message overloads for static ABI scalars
        0xf7fe3477,
        0x4db19e7e,
        0x515361f6,
        0x2f2769d1,
        0x7c84c69b,
        0xc1fa1ed0,
        0x98296c54,
        0x88b44c85,
        0xfe74f05b,
        0x714a2f13,
        => (try args.number(0)) == (try args.number(1)),
        0x97624631, 0xe24fed00, 0xf320d963, 0x36f656d8 => std.mem.eql(u8, try args.dynamic(0), try args.dynamic(1)),
        0x975d5a12, 0x5d18c73a, 0x711043ac, 0x191f1b30, 0x3868ac34, 0x3e9173c5, 0x707df785, 0xe48a8f8d, 0x0cc9ee84, 0xe03e9177 => std.mem.eql(u8, try args.staticArray(0), try args.staticArray(1)),
        0xb7909320, 0x98f9bdbd, 0xf4c004e3, 0x4724c5b9, 0xb12e1694, 0x8775a591, 0x236e4d66, 0x1091a261, 0x898e83fc, 0xb2332f51 => (try args.number(0)) != (try args.number(1)),
        0xb12fc005, 0x65d5c135 => (try args.number(0)) < (try args.number(1)),
        0xdb07fcd2, 0xd9a3c4d2 => (try args.number(0)) > (try args.number(1)),
        0x8466f415, 0xd17d4b0d => (try args.number(0)) <= (try args.number(1)),
        0xa8d4d1d9, 0xe25242c0 => (try args.number(0)) >= (try args.number(1)),
        0x3e914080, 0x9ff531e3 => (try signed(args, 0)) < (try signed(args, 1)),
        0x5a362d45, 0xf8d33b9b => (try signed(args, 0)) > (try signed(args, 1)),
        0x95fd154e, 0x4dfe692c => (try signed(args, 0)) <= (try signed(args, 1)),
        0x0a30b771, 0xa84328dd => (try signed(args, 0)) >= (try signed(args, 1)),
        0x16d207c6, 0xf710b062 => distance(try args.number(0), try args.number(1)) <= try args.number(2),
        0x240f839d, 0x8289e621 => approxSigned: {
            // Bias two's-complement words so subtraction can span the full signed domain.
            const sign_bit = @as(u256, 1) << 255;
            break :approxSigned distance((try args.number(0)) ^ sign_bit, (try args.number(1)) ^ sign_bit) <= try args.number(2);
        },
        else => return false,
    };
    if (!passed) return error.TestAssertionFailed;
    return true;
}

fn distance(left: u256, right: u256) u256 {
    return @max(left, right) - @min(left, right);
}

fn signed(args: Arguments, index: usize) !i256 {
    return @bitCast(try args.number(index));
}
