// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

const std = @import("std");

pub const CaseId = struct {
    source: []const u8,
    contract: []const u8,
    signature: []const u8,

    pub fn parse(value: []const u8) !CaseId {
        const colon = std.mem.findScalarLast(u8, value, ':') orelse return error.InvalidTestId;
        const suite = value[colon + 1 ..];
        const dot = std.mem.findScalar(u8, suite, '.') orelse return error.InvalidTestId;
        if (colon == 0 or dot == 0 or dot + 1 == suite.len) return error.InvalidTestId;
        return .{ .source = value[0..colon], .contract = suite[0..dot], .signature = suite[dot + 1 ..] };
    }

    fn suiteOrder(self: CaseId, other: CaseId) std.math.Order {
        const source_order = std.mem.order(u8, self.source, other.source);
        if (source_order != .eq) return source_order;
        return std.mem.order(u8, self.contract, other.contract);
    }

    fn order(self: CaseId, other: CaseId) std.math.Order {
        const suite = self.suiteOrder(other);
        if (suite != .eq) return suite;
        return std.mem.order(u8, self.signature, other.signature);
    }

    fn lessThan(_: void, a: CaseId, b: CaseId) bool {
        return a.order(b) == .lt;
    }

    pub fn indexIn(self: CaseId, sorted: []const CaseId) ?usize {
        return std.sort.binarySearch(CaseId, sorted, self, order);
    }

    pub fn selected(ids: ?[]const CaseId, source: []const u8, contract: []const u8, signature: ?[]const u8) bool {
        const cases = ids orelse return true;
        const key: CaseId = .{ .source = source, .contract = contract, .signature = signature orelse "" };
        if (signature == null) return std.sort.binarySearch(CaseId, cases, key, suiteOrder) != null;
        return key.indexIn(cases) != null;
    }
};

// Only replay explicit selection, compiler and campaign options. Foundry and
// project defaults are resolved afresh on each run.
pub const SavedOptions = struct {
    @"match-contract": ?[]const u8 = null,
    @"match-test": ?[]const u8 = null,
    @"test-dir": ?[]const u8 = null,
    @"solc-version": ?[]const u8 = null,
    @"evm-version": ?[]const u8 = null,
    fork: ?[]const u8 = null,
    @"optimizer-runs": ?u32 = null,
    @"bytecode-hash": ?[]const u8 = null,
    @"gas-limit": ?u64 = null,
    @"code-size-limit": ?u32 = null,
    @"fuzz-seed": ?u64 = null,
    @"fuzz-runs": ?u32 = null,
    @"fuzz-max-rejects": ?u32 = null,
    @"invariant-runs": ?u32 = null,
    @"invariant-depth": ?u32 = null,
};

pub const Record = struct {
    cases: []CaseId = &.{},
    options: SavedOptions = .{},
    profile: []const u8 = "default",
    no_cbor: bool = false,
    fail_on_revert: bool = false,
    internal_reverts: bool = false,
    // Record the mode for comparison only. Trust always requires an explicit flag.
    trust_fork_rpc: bool = false,
    isolate: ?bool = null,
    sources: []const []const u8 = &.{},
    include_paths: []const []const u8 = &.{},
    read_paths: []const []const u8 = &.{},
    cwd: []const u8 = "",

    pub fn pathsFrom(self: *const Record, arena: std.mem.Allocator, cwd: []const u8, paths: []const []const u8) ![]const []const u8 {
        if (paths.len == 0 or std.mem.eql(u8, self.cwd, cwd)) return paths;
        const resolved = try arena.alloc([]const u8, paths.len);
        for (paths, resolved) |path, *target| target.* = try std.Io.Dir.path.resolveAlloc(arena, &.{ self.cwd, path });
        return resolved;
    }

    // Keep the original scope for unresolved IDs, but use this run's execution settings.
    pub fn restoreSelection(self: *Record, arena: std.mem.Allocator, previous: *const Record) !void {
        self.options.@"match-contract" = previous.options.@"match-contract";
        self.options.@"match-test" = previous.options.@"match-test";
        self.options.@"test-dir" = previous.options.@"test-dir";
        self.sources = try previous.pathsFrom(arena, self.cwd, previous.sources);
    }

    pub fn load(arena: std.mem.Allocator, io: std.Io, path: []const u8) !Record {
        const data = std.Io.Dir.cwd().readFileAlloc(io, path, arena, .limited(64 * 1024 * 1024 + 1)) catch |err| switch (err) {
            error.FileNotFound => return error.NoTestHistory,
            else => return err,
        };
        const record = try std.json.parseFromSliceLeaky(Record, arena, data, .{});
        std.mem.sort(CaseId, record.cases, {}, CaseId.lessThan);
        return record;
    }

    pub fn save(self: Record, io: std.Io, path: []const u8) !void {
        var output = try std.Io.Dir.cwd().createFileAtomic(io, path, .{ .replace = true });
        defer output.deinit(io);
        var buffer: [8192]u8 = undefined;
        var writer = output.file.writer(io, &buffer);
        try std.json.Stringify.value(self, .{ .emit_null_optional_fields = false }, &writer.interface);
        try writer.interface.flush();
        try output.replace(io);
    }
};
