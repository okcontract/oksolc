// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

const std = @import("std");
const evm = @import("okevm");
const Log = evm.transaction.Log;

pub const Expectations = struct {
    pending: std.ArrayList(Expectation) = .empty,
    template_indices: std.array_hash_map.Auto(usize, void) = .empty,
    /// The runner borrows this list during execution, including child completion.
    transaction_logs: ?*const std.ArrayList(Log) = null,

    const Window = struct {
        child_start: usize,
        // A non-static child call sets a deadline. An expectation registered
        // just before returning can still see later logs in the enclosing call.
        end: ?usize = null,
    };
    pub const Expectation = struct {
        depth: u16,
        owner: u160,
        emitter: ?u160,
        topics: [4]bool,
        anonymous: bool,
        check_data: bool,
        first_log: usize,
        template_index: ?usize = null,
        window: ?Window = null,

        fn matches(self: Expectation, expected: Log, actual: Log) bool {
            if (self.emitter) |emitter| if (emitter != actual.address) return false;
            if (!self.anonymous and expected.topic_count == 0) return false;
            if (expected.topic_count != actual.topic_count) return false;
            for (expected.topics[0..expected.topic_count], actual.topics[0..actual.topic_count], 0..) |want, got, index| {
                if (self.topics[index] and want != got) return false;
            }
            return !self.check_data or std.mem.eql(u8, expected.data, actual.data);
        }
    };

    pub fn reset(self: *Expectations) void {
        self.pending.clearRetainingCapacity();
        self.template_indices.clearRetainingCapacity();
    }

    pub fn deinit(self: *Expectations, allocator: std.mem.Allocator) void {
        self.pending.deinit(allocator);
        self.template_indices.deinit(allocator);
    }

    pub fn expect(self: *Expectations, allocator: std.mem.Allocator, item: Expectation) !void {
        try self.pending.append(allocator, item);
    }

    pub fn capture(self: *Expectations, allocator: std.mem.Allocator, entry: evm.TestHost.CallEntry) !void {
        if (entry.kind == .staticcall) return;
        try self.captureTemplates(allocator, entry.depth, entry.logs);
    }

    fn captureTemplates(self: *Expectations, allocator: std.mem.Allocator, depth: u16, logs: []const Log) !void {
        for (self.pending.items) |*item| {
            if (item.depth != depth or item.window != null or item.template_index != null) continue;
            for (logs[item.first_log..], item.first_log..) |log, index| {
                if (log.address != item.owner or self.template_indices.contains(index)) continue;
                try self.template_indices.putNoClobber(allocator, index, {});
                item.template_index = index;
                break;
            }
        }
    }

    fn closeFrame(self: *Expectations, depth: u16, window: Window) !void {
        for (self.pending.items) |*item| {
            if (item.depth != depth or item.window != null) continue;
            if (item.template_index == null) return error.ExpectedEventTemplateMissing;
            item.window = window;
        }
    }

    // Consume logs in registration order, respecting each child call's deadline.
    fn checkCompleted(self: *Expectations, logs: []const Log) !void {
        var next: usize = 0;
        for (self.pending.items) |item| {
            const window = item.window orelse return error.ExpectedEventNotObserved;
            const template = item.template_index.?;
            next = @max(next, template + 1);
            while (next < (window.end orelse logs.len)) {
                const index = next;
                next += 1;
                if (self.template_indices.contains(index)) continue;
                if (index < window.child_start and logs[index].address != item.owner) continue;
                if (item.matches(logs[template], logs[index])) break;
            } else return error.ExpectedEventNotObserved;
        }
        self.reset();
    }

    pub fn completeRoot(self: *Expectations, allocator: std.mem.Allocator) !void {
        if (self.pending.items.len == 0) return;
        const logs = self.transaction_logs.?.items;
        try self.captureTemplates(allocator, 1, logs);
        try self.closeFrame(1, .{ .child_start = logs.len });
        try self.checkCompleted(logs);
    }

    pub fn complete(self: *Expectations, allocator: std.mem.Allocator, call: evm.TestHost.Completion) !void {
        if (self.pending.items.len == 0) return;
        const logs = self.transaction_logs.?.items;
        if (call.status != .success) {
            // The reverted subtree registered a suffix of the expectations.
            // Its template and actual log slots are available to future calls.
            while (self.pending.last()) |item| {
                if (item.depth <= call.depth or item.first_log < logs.len) break;
                if (item.template_index) |index| _ = self.template_indices.swapRemove(index);
                _ = self.pending.pop();
            }
            return;
        }
        try self.captureTemplates(allocator, call.depth + 1, logs);
        try self.closeFrame(call.depth + 1, .{ .child_start = logs.len });
        if (!call.static) try self.closeFrame(call.depth, .{ .child_start = logs.len - call.logs.len, .end = logs.len });
        if (self.pending.items[0].window != null) try self.checkCompleted(logs);
    }
};

pub const Calls = struct {
    pending: std.ArrayList(ExpectedCall) = .empty,

    pub const ExpectedCall = struct {
        target: u160,
        value: ?u256,
        data: []const u8,
        exact: bool,
        count: u64,
        seen: u64 = 0,
    };

    pub fn expect(self: *Calls, allocator: std.mem.Allocator, item: ExpectedCall) !void {
        for (self.pending.items) |*existing| {
            if (existing.target != item.target or existing.value != item.value or !std.mem.eql(u8, existing.data, item.data)) continue;
            if (existing.exact or item.exact) return error.DuplicateCallExpectation;
            existing.count = std.math.add(u64, existing.count, 1) catch return error.InvalidCallExpectation;
            return;
        }
        var owned = item;
        owned.data = try allocator.dupe(u8, item.data);
        errdefer allocator.free(owned.data);
        try self.pending.append(allocator, owned);
    }

    pub fn observe(self: *Calls, entry: evm.TestHost.CallEntry) void {
        const target = entry.target orelse return;
        for (self.pending.items) |*item| {
            if (item.target != target or (item.value != null and item.value.? != entry.value)) continue;
            if (std.mem.startsWith(u8, entry.data, item.data)) item.seen +|= 1;
        }
    }

    pub fn satisfied(self: Calls) bool {
        for (self.pending.items) |item|
            if (if (item.exact) item.seen != item.count else item.seen < item.count) return false;
        return true;
    }

    pub fn reset(self: *Calls, allocator: std.mem.Allocator) void {
        for (self.pending.items) |item| allocator.free(item.data);
        self.pending.clearRetainingCapacity();
    }

    pub fn deinit(self: *Calls, allocator: std.mem.Allocator) void {
        self.reset(allocator);
        self.pending.deinit(allocator);
    }
};
