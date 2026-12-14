// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.
const std = @import("std");
const evm = @import("okevm");
const A = std.mem.Allocator;
const Io = std.Io;
const Fork = evm.rpc_fork.Fork;
const Value = std.json.Value;

const networks = .{
    .{ "MAINNET_RPC_URL", "chainlist://1" },
    .{ "BASE_RPC_URL", "chainlist://8453" },
    .{ "ARBITRUM_RPC_URL", "chainlist://42161" },
    .{ "OPTIMISM_RPC_URL", "chainlist://10" },
};

fn assignment(entries: []const []const u8, name: []const u8) ?[]const u8 {
    var i = entries.len;
    while (i > 0) {
        i -= 1;
        const pair = std.mem.cutScalar(u8, entries[i], '=') orelse continue;
        if (std.mem.eql(u8, pair[0], name)) return pair[1];
    }
    return null;
}

// Only these opt-in settings cross the process/test environment boundary.
pub fn environment(a: A, explicit: []const []const u8, env: *const std.process.Environ.Map) !struct { enabled: bool, entries: []const []const u8 } {
    const key = "RUN_FORK_TESTS";
    const flag = assignment(explicit, key) orelse env.get(key) orelse return .{ .enabled = false, .entries = explicit };
    var entries = try std.ArrayList([]const u8).initCapacity(a, explicit.len + 1 + networks.len);
    entries.appendSliceAssumeCapacity(explicit);
    errdefer {
        for (entries.items[explicit.len..]) |entry| a.free(entry);
        entries.deinit(a);
    }
    if (assignment(explicit, key) == null) entries.appendAssumeCapacity(try a.print("{s}={s}", .{ key, flag }));
    const enabled = std.ascii.eqlIgnoreCase(flag, "true");
    if (enabled) inline for (networks) |net| {
        if (assignment(explicit, net[0]) == null) {
            const url = env.get(net[0]) orelse "";
            entries.appendAssumeCapacity(try a.print("{s}={s}", .{ net[0], if (url.len == 0) net[1] else url }));
        }
    };
    return .{ .enabled = enabled, .entries = try entries.toOwnedSlice(a) };
}

fn chainId(url: []const u8) ?u64 {
    const id = std.mem.cutPrefix(u8, url, "chainlist://") orelse return null;
    if (id.len == 0 or std.mem.findNone(u8, id, "0123456789") != null) return null;
    return std.fmt.parseInt(u64, id, 10) catch null;
}

fn httpUrl(url: []const u8) bool {
    if (!std.mem.startsWith(u8, url, "https://") and !std.mem.startsWith(u8, url, "http://")) return false;
    for (url) |c| if (c <= ' ' or c == 0x7f or c == '\\') return false;
    const uri = std.Uri.parse(url) catch return false;
    return uri.host != null and uri.fragment == null and uri.user == null and uri.password == null;
}

/// Only invocation inputs grant access. Project aliases and the mutable test
/// environment can select a destination but cannot add one.
pub const Access = struct {
    explicit: []const []const u8 = &.{},
    variables: []const []const u8 = &.{},
    directory: ?*Directory = null,

    pub fn init(explicit: []const []const u8, variables: []const []const u8, directory: ?*Directory) !Access {
        for (explicit) |url| if (!httpUrl(url)) return error.InvalidForkRpcUrl;
        return .{ .explicit = explicit, .variables = variables, .directory = directory };
    }

    fn authorize(self: Access, requested: []const u8) ![]const u8 {
        if (chainId(requested) != null) {
            // Discovery is limited to the networks still using their defaults.
            if (self.directory != null) inline for (networks) |net| {
                if (std.mem.eql(u8, net[1], requested) and
                    std.mem.eql(u8, assignment(self.variables, net[0]) orelse "", requested)) return net[1];
            };
            return error.ForkRpcNotAllowed;
        }
        if (!httpUrl(requested)) return error.UnknownForkEndpoint;
        for (self.explicit) |url| if (std.mem.eql(u8, url, requested)) return url;
        for (self.variables, 0..) |entry, i| {
            const pair = std.mem.cutScalar(u8, entry, '=') orelse continue;
            if (!std.mem.endsWith(u8, pair[0], "_RPC") and !std.mem.endsWith(u8, pair[0], "_RPC_URL")) continue;
            if (std.mem.eql(u8, pair[1], requested) and assignment(self.variables[i + 1 ..], pair[0]) == null) return pair[1];
        }
        return error.ForkRpcNotAllowed;
    }
};

// Bound DNS, connect, TLS and response time together. Join the task before its
// caller-owned buffers go out of scope, including when cancellation races success.
fn bounded(io: Io, seconds: i64, comptime f: anytype, args: std.meta.ArgsTuple(@TypeOf(f))) @typeInfo(@TypeOf(f)).@"fn".return_type.? {
    const Result = @typeInfo(@TypeOf(f)).@"fn".return_type.?;
    const Job = struct {
        fn run(done: *Io.Event, task_io: Io, task_args: @TypeOf(args)) Result {
            defer done.set(task_io);
            return @call(.auto, f, task_args);
        }
    };
    var done: Io.Event = .unset;
    var future = try io.concurrent(Job.run, .{ &done, io, args });
    done.waitTimeout(io, .{ .duration = .{ .clock = .awake, .raw = .fromSeconds(seconds) } }) catch |err| {
        // A completed success may own memory or an open connection.
        return future.cancel(io) catch return err;
    };
    return future.await(io);
}

const Endpoint = struct {
    url: []const u8,
    retry_at: std.atomic.Value(i64) = .init(0),
};

const Chain = struct {
    id: u64,
    endpoints: std.ArrayList(Endpoint) = .empty,
    cursor: std.atomic.Value(usize) = .init(0),

    fn candidates(self: *Chain, io: Io) Candidates {
        const count = self.endpoints.items.len;
        return .{ .io = io, .chain = self, .next_index = self.cursor.fetchAdd(1, .monotonic) % count, .left = count };
    }
};

const Candidates = struct {
    io: Io,
    chain: *Chain,
    next_index: usize,
    left: usize,

    fn next(self: *Candidates) ?*Endpoint {
        while (self.left > 0) {
            self.left -= 1;
            const ep = &self.chain.endpoints.items[self.next_index];
            self.next_index = (self.next_index + 1) % self.chain.endpoints.items.len;
            if (ep.retry_at.load(.monotonic) <= now(self.io)) return ep;
        }
        return null;
    }
};

fn now(io: Io) i64 {
    return Io.Clock.now(.awake, io).toSeconds();
}

fn failed(ep: *Endpoint, io: Io, err: anyerror) !void {
    switch (err) {
        error.OutOfMemory, error.Canceled, error.ConcurrencyUnavailable, error.MissingBlockHash => return err,
        // A missing historical block or method can still work for other pins.
        error.UnknownBlock, error.AnchorMismatch, error.UpstreamRpcError => {},
        else => ep.retry_at.store(now(io) + 45, .monotonic),
    }
}

fn reportUnavailable(operation: []const u8, id: u64, height: ?u64, mode: evm.rpc_fork.StateAccess, err: anyerror) void {
    var buf: [20]u8 = undefined;
    const block = if (height) |n| buf[0..std.fmt.printInt(&buf, n, 10, .lower, .{})] else "latest";
    std.log.warn("public fork {s} unavailable: chain {d}, block {s}, mode {s} ({s})", .{ operation, id, block, @tagName(mode), @errorName(err) });
}

fn publicUrl(raw: []const u8) ?[]const u8 {
    const url = std.mem.trimEnd(u8, std.mem.trim(u8, raw, " \t\r\n"), "/");
    if (!std.mem.startsWith(u8, url, "https://") or std.mem.findAny(u8, url, "{}<>$\\ \t\r\n") != null or
        std.ascii.findIgnoreCase(url, "your-api") != null or std.ascii.findIgnoreCase(url, "your_api") != null) return null;
    const uri = std.Uri.parse(url) catch return null;
    if (uri.user != null or uri.password != null or uri.fragment != null) return null;
    const host = (uri.host orelse return null).percent_encoded;
    // The directory supplies public DNS names. Never treat a literal IP or a
    // local hostname as a discovered endpoint. Explicit user URLs are independent.
    if (std.mem.findScalar(u8, host, '.') == null or std.mem.findNone(u8, host, "0123456789.") == null or
        std.mem.findNone(u8, host, "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789.-") != null or
        host[host.len - 1] == '.') return null;
    inline for (.{ ".localhost", ".local", ".internal", ".home.arpa" }) |suffix| {
        if (std.ascii.endsWithIgnoreCase(host, suffix)) return null;
    }
    return url;
}

pub const Directory = struct {
    arena: std.heap.ArenaAllocator,
    mutex: Io.Mutex = .init,
    chains: std.AutoHashMapUnmanaged(u64, *Chain) = .empty,
    loaded: bool = false,
    failure: ?anyerror = null,

    pub fn init(a: A) Directory {
        return .{ .arena = .init(a) };
    }
    pub fn deinit(self: *Directory) void {
        self.arena.deinit();
    }

    fn load(self: *Directory, io: Io) anyerror!void {
        var scratch = std.heap.ArenaAllocator.init(self.arena.child_allocator);
        defer scratch.deinit();
        const a = scratch.allocator();
        var client: std.http.Client = .{ .allocator = self.arena.child_allocator, .io = io };
        defer client.deinit();
        var req = try client.request(.GET, try std.Uri.parse("https://chainlist.org/rpcs.json"), .{
            .redirect_behavior = .unhandled,
            .headers = .{ .accept_encoding = .{ .override = "identity" } },
        });
        defer req.deinit();
        try req.sendBodiless();
        var response = try req.receiveHead(&.{});
        if (response.head.status != .ok) return error.ChainListHttpError;
        var buf: [8192]u8 = undefined;
        const body = try response.reader(&buf).allocRemaining(a, .limited(16 * 1024 * 1024));
        try self.parse(a, body);
    }

    fn parse(self: *Directory, scratch: A, body: []const u8) !void {
        const list = try std.json.parseFromSliceLeaky(Value, scratch, body, .{ .duplicate_field_behavior = .use_last });
        if (list != .array) return error.InvalidChainList;
        const a = self.arena.allocator();
        for (list.array.items) |item| {
            if (item != .object) continue;
            const id = item.object.get("chainId") orelse continue;
            const urls = item.object.get("rpc") orelse continue;
            if (id != .integer or id.integer <= 0 or urls != .array) continue;
            for (urls.array.items) |entry| {
                const field = if (entry == .object) entry.object.get("url") orelse continue else entry;
                if (field != .string) continue;
                const url = publicUrl(field.string) orelse continue;
                const slot = try self.chains.getOrPut(a, @intCast(id.integer));
                if (!slot.found_existing) {
                    const chain = try a.create(Chain);
                    chain.* = .{ .id = @intCast(id.integer) };
                    slot.value_ptr.* = chain;
                }
                const chain = slot.value_ptr.*;
                for (chain.endpoints.items) |ep| {
                    if (std.mem.eql(u8, ep.url, url)) break;
                } else try chain.endpoints.append(a, .{ .url = try a.dupe(u8, url) });
            }
        }
    }

    fn get(self: *Directory, io: Io, id: u64) !*Chain {
        try self.mutex.lock(io);
        defer self.mutex.unlock(io);
        if (!self.loaded) {
            self.loaded = true;
            bounded(io, 20, load, .{ self, io }) catch |err| {
                self.failure = err;
                std.log.warn("cannot load ChainList fork RPC directory: {s}", .{@errorName(err)});
            };
        }
        if (self.failure) |err| return err;
        return self.chains.get(id) orelse error.NoPublicForkEndpoints;
    }
};

const Peer = struct { endpoint: *Endpoint, fork: *Fork };

// The stable anchor owns the fork environment and outlives all cloned worlds.
// Replicas independently validate headers and proofs using the ordinary okevm reader.
pub const Source = struct {
    anchor: Fork,
    chain: ?*Chain = null,
    peers: [3]?Peer = @splat(null),
    unavailable: std.AutoHashMapUnmanaged(*Endpoint, i64) = .empty,
    turn: usize = 0,
    mutex: Io.Mutex = .init,

    pub fn open(self: *Source, a: A, io: Io, access: Access, requested: []const u8, height: ?u64, mode: evm.rpc_fork.StateAccess) !void {
        const url = try access.authorize(requested);
        const id = chainId(url) orelse {
            self.* = .{ .anchor = try Fork.initWithStateAccess(a, io, url, height, mode) };
            return;
        };
        const chain = (access.directory orelse return error.PublicForksDisabled).get(io, id) catch |err| {
            reportUnavailable("header", id, height, mode, err);
            return err;
        };
        var candidates = chain.candidates(io);
        var last: anyerror = error.NoAvailablePublicRpc;
        while (candidates.next()) |endpoint| {
            const fork = bounded(io, 5, openPeer, .{ a, io, endpoint.url, height, mode, id, null }) catch |err| {
                try failed(endpoint, io, err);
                last = err;
                continue;
            };
            self.* = .{ .anchor = fork, .chain = chain };
            self.peers[0] = .{ .endpoint = endpoint, .fork = &self.anchor };
            return;
        }
        reportUnavailable("header", id, height, mode, last);
        return last;
    }

    fn openPeer(a: A, io: Io, url: []const u8, height: ?u64, mode: evm.rpc_fork.StateAccess, id: u64, hash: ?[32]u8) anyerror!Fork {
        var f = try Fork.initWithStateAccess(a, io, url, height, mode);
        errdefer f.deinit();
        if (f.chain_id != id) return error.WrongForkChain;
        if (hash) |pin| if (!std.mem.eql(u8, &f.hash, &pin)) return error.AnchorMismatch;
        return f;
    }

    fn drop(self: *Source, i: usize) void {
        const peer = self.peers[i] orelse return;
        self.peers[i] = null;
        if (peer.fork != &self.anchor) {
            const a = self.anchor.client.allocator;
            peer.fork.deinit();
            a.destroy(peer.fork);
        }
    }

    pub fn deinit(self: *Source) void {
        for (0..self.peers.len) |i| self.drop(i);
        self.unavailable.deinit(self.anchor.client.allocator);
        self.anchor.deinit();
    }

    fn unavailableForPin(self: *Source, ep: *Endpoint, err: anyerror) !void {
        const io = self.anchor.client.io;
        // A provider can admit the fork and then deny historical proofs with HTTP 403.
        if (err != error.UpstreamHttpError) try failed(ep, io, err);
        if (ep.retry_at.load(.monotonic) <= now(io))
            try self.unavailable.put(self.anchor.client.allocator, ep, now(io) + 45);
    }

    fn add(self: *Source, i: usize, candidates: *Candidates) !bool {
        const io = self.anchor.client.io;
        const a = self.anchor.client.allocator;
        while (candidates.next()) |ep| {
            if ((self.unavailable.get(ep) orelse 0) > now(io)) continue;
            for (self.peers) |p| {
                if (p != null and p.?.endpoint == ep) break;
            } else {
                const f = try a.create(Fork);
                errdefer a.destroy(f);
                f.* = bounded(io, 5, openPeer, .{ a, io, ep.url, self.anchor.number, self.anchor.state_access, candidates.chain.id, self.anchor.hash }) catch |err| {
                    try self.unavailableForPin(ep, err);
                    return err;
                };
                self.peers[i] = .{ .endpoint = ep, .fork = f };
                return true;
            }
        }
        return false;
    }

    fn read(self: *Source, comptime operation: []const u8, comptime f: anytype, args: anytype) @typeInfo(@TypeOf(f)).@"fn".return_type.? {
        const chain = self.chain orelse return @call(.auto, f, .{&self.anchor} ++ args);
        const io = self.anchor.client.io;
        try self.mutex.lock(io);
        defer self.mutex.unlock(io);
        var candidates = chain.candidates(io);
        const first = self.turn;
        self.turn = (first + 1) % self.peers.len;
        var last: anyerror = error.NoAvailablePublicRpc;
        var attempt: usize = 0;
        while (attempt < self.peers.len or candidates.left != 0) : (attempt += 1) {
            const i = (first + attempt) % self.peers.len;
            if (self.peers[i]) |peer| {
                if (peer.endpoint.retry_at.load(.monotonic) > now(io)) self.drop(i);
            }
            if (self.peers[i] == null) {
                if (!(self.add(i, &candidates) catch |err| switch (err) {
                    error.OutOfMemory, error.Canceled, error.ConcurrencyUnavailable => return err,
                    else => {
                        last = err;
                        continue;
                    },
                })) continue;
            }
            const peer = self.peers[i].?;
            return bounded(io, 8, f, .{peer.fork} ++ args) catch |err| {
                try self.unavailableForPin(peer.endpoint, err);
                last = err;
                self.drop(i);
                continue;
            };
        }
        reportUnavailable(operation, chain.id, self.anchor.number, self.anchor.state_access, last);
        return last;
    }

    pub fn source(self: *Source) evm.state.RemoteSource {
        var remote = self.anchor.source();
        remote.context = self;
        remote.account = account;
        remote.slot = slot;
        remote.block_hash = blockHash;
        return remote;
    }

    fn account(ctx: *anyopaque, a: A, address: u160) anyerror!?evm.state.RemoteAccount {
        const self: *Source = @ptrCast(@alignCast(ctx));
        return self.read("account", readAccount, .{ a, address });
    }
    fn readAccount(f: *Fork, a: A, address: u160) anyerror!?evm.state.RemoteAccount {
        return f.source().account(f, a, address);
    }
    fn slot(ctx: *anyopaque, a: A, address: u160, key: u256, root: [32]u8) anyerror!u256 {
        const self: *Source = @ptrCast(@alignCast(ctx));
        return self.read("storage", readSlot, .{ a, address, key, root });
    }
    fn readSlot(f: *Fork, a: A, address: u160, key: u256, root: [32]u8) anyerror!u256 {
        return f.source().slot(f, a, address, key, root);
    }
    fn blockHash(ctx: *anyopaque, number: u256) anyerror!u256 {
        const self: *Source = @ptrCast(@alignCast(ctx));
        return self.read("block hash", readHash, .{number});
    }
    fn readHash(f: *Fork, number: u256) anyerror!u256 {
        return f.source().block_hash(f, number);
    }
    pub fn rawHeader(self: *Source, a: A, number: u64) ![]u8 {
        return self.read("header", Fork.rawHeader, .{ a, number });
    }
};

test "fork permissions match whole URLs and only effective RPC assignments" {
    const local = "http://127.0.0.1:8545";
    const endpoint = "https://rpc.example/path?key=value";
    const none: Access = .{};
    try std.testing.expectError(error.ForkRpcNotAllowed, none.authorize(local));
    try std.testing.expectError(error.ForkRpcNotAllowed, none.authorize(endpoint));
    try std.testing.expectError(error.InvalidForkRpcUrl, Access.init(&.{"rpc.example"}, &.{}, null));
    const access = try Access.init(&.{ local, endpoint }, &.{
        "SITE=https://site.example",
        "TEST_RPC=https://old.example",
        "TEST_RPC=https://current.example",
        "OTHER_RPC_URL=https://other.example",
    }, null);
    for ([_][]const u8{ local, endpoint, "https://current.example", "https://other.example" }) |url| {
        try std.testing.expectEqualStrings(url, try access.authorize(url));
    }
    for ([_][]const u8{
        "https://site.example", "https://old.example", "http://127.0.0.1:8546",
        "https://rpc.example",  endpoint ++ "2",       local ++ "/extra",
    }) |url| try std.testing.expectError(error.ForkRpcNotAllowed, access.authorize(url));
}

test "fork environment is opt-in, scoped, and honors explicit assignments" {
    var env = std.process.Environ.Map.init(std.testing.allocator);
    defer env.deinit();
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try env.put("MAINNET_RPC_URL", "https://operator.example");
    try env.put("PRIVATE", "private");
    try std.testing.expectEqual(@as(usize, 0), (try environment(a, &.{}, &env)).entries.len);
    try env.put("RUN_FORK_TESTS", "true");
    const result = try environment(a, &.{"BASE_RPC_URL=https://explicit.example"}, &env);
    try std.testing.expect(result.enabled);
    try std.testing.expectEqualStrings("true", assignment(result.entries, "RUN_FORK_TESTS").?);
    try std.testing.expectEqualStrings("https://operator.example", assignment(result.entries, "MAINNET_RPC_URL").?);
    try std.testing.expectEqualStrings("https://explicit.example", assignment(result.entries, "BASE_RPC_URL").?);
    try std.testing.expectEqualStrings("chainlist://42161", assignment(result.entries, "ARBITRUM_RPC_URL").?);
    try std.testing.expect(assignment(result.entries, "PRIVATE") == null);
    try std.testing.expect(!(try environment(a, &.{"RUN_FORK_TESTS=false"}, &env)).enabled);

    var directory = Directory.init(std.testing.allocator);
    defer directory.deinit();
    const access = try Access.init(&.{}, result.entries, &directory);
    try std.testing.expectEqualStrings("https://operator.example", try access.authorize("https://operator.example"));
    try std.testing.expectEqualStrings("chainlist://42161", try access.authorize("chainlist://42161"));
    try std.testing.expectError(error.ForkRpcNotAllowed, access.authorize("chainlist://1"));
    try std.testing.expectError(error.ForkRpcNotAllowed, access.authorize("chainlist://999"));
    try std.testing.expectError(error.ForkRpcNotAllowed, access.authorize("https://unlisted.example"));
    const disabled = try Access.init(&.{}, result.entries, null);
    try std.testing.expectError(error.ForkRpcNotAllowed, disabled.authorize("chainlist://42161"));
}

test "fork environment releases generated entries on allocation failure" {
    var env = std.process.Environ.Map.init(std.testing.allocator);
    defer env.deinit();
    try env.put("RUN_FORK_TESTS", "true");
    try std.testing.checkAllAllocationFailures(std.testing.allocator, struct {
        fn run(a: A, map: *const std.process.Environ.Map) !void {
            const explicit = &[_][]const u8{"BASE_RPC_URL=https://explicit.example"};
            const result = try environment(a, explicit, map);
            defer a.free(result.entries);
            defer for (result.entries[explicit.len..]) |entry| a.free(entry);
            try std.testing.expect(result.enabled);
            try std.testing.expectEqual(networks.len + 1, result.entries.len);
        }
    }.run, .{&env});
}

test "ChainList merges chain entries and rotates eligible credential-free HTTPS endpoints" {
    var directory = Directory.init(std.testing.allocator);
    defer directory.deinit();
    var scratch = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer scratch.deinit();
    try directory.parse(scratch.allocator(),
        \\[{"chainId":1,"rpc":["https://a.example/",{"url":"https://a.example"},"http://b.example","https://u:p@b.example","https://a.local","https://127.0.0.1","https://rpc.example/${KEY}"]},
        \\ {"chainId":1,"rpc":[{"url":"https://b.example"}]},{"chainId":10,"rpc":["https://c.example"]}]
    );
    const chain = directory.chains.get(1).?;
    try std.testing.expectEqual(@as(usize, 2), chain.endpoints.items.len);
    var first = chain.candidates(std.testing.io);
    try std.testing.expectEqualStrings("https://a.example", first.next().?.url);
    var second = chain.candidates(std.testing.io);
    try std.testing.expectEqualStrings("https://b.example", second.next().?.url);
    try failed(&chain.endpoints.items[0], std.testing.io, error.UpstreamBusy);
    var third = chain.candidates(std.testing.io);
    try std.testing.expectEqualStrings("https://b.example", third.next().?.url);
    try std.testing.expect(third.next() == null);
    try std.testing.expectEqual(@as(u64, 42161), chainId("chainlist://42161").?);
    try std.testing.expect(chainId("chainlist://1/path") == null);
}

test "public state reads rotate and retry a failed peer inside the same call" {
    const Reader = struct {
        fn query(fork: *Fork, bad: ?*Fork) anyerror!u64 {
            if (fork == bad) return error.InvalidProof;
            return fork.number;
        }
    };
    const io = std.testing.io;
    var client: std.http.Client = .{ .allocator = std.testing.allocator, .io = io };
    defer client.deinit();
    var endpoints = [_]Endpoint{ .{ .url = "https://a.example" }, .{ .url = "https://b.example" }, .{ .url = "https://c.example" } };
    var chain: Chain = .{ .id = 1, .endpoints = .initBuffer(&endpoints) };
    chain.endpoints.items.len = endpoints.len;
    var handle: Source = .{ .anchor = undefined, .chain = &chain };
    handle.anchor.client = &client;
    handle.anchor.number = 11;
    var second: Fork = undefined;
    second.number = 22;
    var third: Fork = undefined;
    third.number = 33;
    for (&handle.peers, &endpoints, [_]*Fork{ &handle.anchor, &second, &third }) |*peer, *ep, fork| peer.* = .{ .fork = fork, .endpoint = ep };
    for ([_]u64{ 11, 22, 33 }) |n| try std.testing.expectEqual(n, try handle.read("test read", Reader.query, .{@as(?*Fork, null)}));
    try std.testing.expectEqual(@as(u64, 22), try handle.read("test read", Reader.query, .{@as(?*Fork, &handle.anchor)}));
    try std.testing.expect(handle.peers[0] == null and endpoints[0].retry_at.load(.monotonic) > now(io));
}

test "an unavailable archive block does not quarantine the chain's other forks" {
    var client: std.http.Client = .{ .allocator = std.testing.allocator, .io = std.testing.io };
    defer client.deinit();
    var peer: Endpoint = .{ .url = "https://a.example" };
    var handle: Source = .{ .anchor = undefined };
    handle.anchor.client = &client;
    defer handle.unavailable.deinit(client.allocator);
    for ([_]anyerror{ error.UnknownBlock, error.UpstreamRpcError, error.UpstreamHttpError }) |err| {
        try handle.unavailableForPin(&peer, err);
        try std.testing.expectEqual(@as(i64, 0), peer.retry_at.load(.monotonic));
        try std.testing.expect(handle.unavailable.get(&peer).? > now(client.io));
    }
}

test "native HTTP fork replicas must serve the requested chain and the identical verified header" {
    const io = std.testing.io;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const zero: [32]u8 = @splat(0);
    const header: evm.header.Header = .{
        .parent_hash = zero,
        .state_root = zero,
        .transactions_root = zero,
        .receipts_root = zero,
        .number = 7,
        .gas_limit = 100,
        .gas_used = 0,
        .timestamp = 1,
        .base_fee = 0,
        .withdrawals_root = zero,
    };
    const hash = try header.hash();
    const json = evm.rpc_json;
    const word = try json.data(a, &zero);
    const block = try json.encode(a, .{ .jsonrpc = "2.0", .id = 1, .result = .{
        .hash = try json.data(a, &hash),
        .sha3Uncles = try json.data(a, &header.ommers_hash),
        .parentHash = word,
        .stateRoot = word,
        .transactionsRoot = word,
        .receiptsRoot = word,
        .miner = try json.address(a, 0),
        .number = "0x7",
        .gasLimit = "0x64",
        .gasUsed = "0x0",
        .timestamp = "0x1",
        .nonce = try json.data(a, &header.nonce),
        .baseFeePerGas = "0x0",
        .difficulty = "0x0",
        .mixHash = word,
        .withdrawalsRoot = word,
        .extraData = "0x",
        .logsBloom = try json.data(a, &header.bloom),
    } }, .{});
    const Mock = struct {
        fn serve(listener: *Io.net.Server, reply: []const u8) !void {
            while (true) {
                const stream = try listener.accept(std.testing.io);
                defer stream.close(std.testing.io);
                var in: [1024]u8 = undefined;
                var out: [2048]u8 = undefined;
                var reader = stream.reader(std.testing.io, &in);
                var writer = stream.writer(std.testing.io, &out);
                var http = std.http.Server.init(&reader.interface, &writer.interface);
                var request = try http.receiveHead();
                var buffer: [256]u8 = undefined;
                const body = try (try request.readerExpectContinue(&buffer)).allocRemaining(std.testing.allocator, .limited(512));
                defer std.testing.allocator.free(body);
                const chain_id = "{\"jsonrpc\":\"2.0\",\"id\":1,\"result\":\"0x1\"}";
                try request.respond(if (std.mem.find(u8, body, "eth_chainId") != null) chain_id else reply, .{ .keep_alive = false });
            }
        }
    };
    const ip: Io.net.IpAddress = .{ .ip4 = .loopback(0) };
    var listener = try ip.listen(io, .{});
    defer listener.deinit(io);
    var server = try io.concurrent(Mock.serve, .{ &listener, block });
    defer server.cancel(io) catch {};
    const url = try a.print("http://127.0.0.1:{d}", .{listener.socket.address.getPort()});
    var good = try Source.openPeer(std.testing.allocator, io, url, 7, .proofs, 1, hash);
    defer good.deinit();
    try std.testing.expectError(error.WrongForkChain, Source.openPeer(std.testing.allocator, io, url, 7, .proofs, 10, hash));
    try std.testing.expectError(error.AnchorMismatch, Source.openPeer(std.testing.allocator, io, url, 7, .proofs, 1, zero));
}
