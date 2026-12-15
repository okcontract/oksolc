// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

//! A single producer publishes a prefix of a stable array. After publishing,
//! it joins the consumers. A falling limit retires workers between jobs.
const std = @import("std");
const Queue = @This();

pub const Limit = struct {
    context: *anyopaque,
    /// Called under the queue lock. Counts include the producer and any
    /// reserved slot for overlapping test execution.
    read: *const fn (*anyopaque, usize) usize,
    ceiling: usize,
    reserved: usize = 0,

    pub fn jobs(self: Limit, active: usize) usize {
        const target = self.read(self.context, active + self.reserved);
        return @max(1, @min(self.ceiling, target -| self.reserved));
    }
};

io: std.Io,
group: *std.Io.Group,
limit: Limit,
mutex: std.Io.Mutex = .init,
ready: usize = 0,
next: usize = 0,
background: usize = 0,

pub fn publish(self: *Queue, count: usize, comptime run: anytype, args: std.meta.ArgsTuple(@TypeOf(run))) void {
    self.mutex.lockUncancelable(self.io);
    defer self.mutex.unlock(self.io);
    std.debug.assert(self.ready <= count);
    self.ready = count;
    if (self.next < self.ready) self.grow(self.limit.jobs(self.background + 1), run, args);
}

/// Each background worker must drain claim() through its first null result.
/// The caller always remains available, including if concurrency is unavailable.
pub fn claim(self: *Queue, worker: bool, comptime run: anytype, args: std.meta.ArgsTuple(@TypeOf(run))) ?usize {
    self.mutex.lockUncancelable(self.io);
    defer self.mutex.unlock(self.io);
    const target = if (self.next < self.ready) self.limit.jobs(self.background + 1) else 0;
    if (target == 0 or (worker and self.background >= target)) {
        if (worker) self.background -= 1;
        return null;
    }
    const index = self.next;
    self.next += 1;
    self.grow(target, run, args);
    return index;
}

fn grow(self: *Queue, target: usize, comptime run: anytype, args: std.meta.ArgsTuple(@TypeOf(run))) void {
    const extra = @min(self.ready - self.next, target -| (self.background + 1));
    for (0..extra) |_| {
        // An inline async fallback would re-enter claim() under this lock.
        self.group.concurrent(self.io, run, args) catch break;
        self.background += 1;
    }
}

const TestPool = struct {
    queue: Queue,
    target: std.atomic.Value(usize) = .init(1),
    start: std.Io.Event = .unset,
    hits: [12]std.atomic.Value(usize) = @splat(.init(0)),

    fn read(context: *anyopaque, _: usize) usize {
        const self: *TestPool = @ptrCast(@alignCast(context));
        return self.target.load(.acquire);
    }

    fn run(self: *TestPool) void {
        self.start.waitUncancelable(self.queue.io);
        self.drain(true);
    }

    fn drain(self: *TestPool, worker: bool) void {
        while (self.queue.claim(worker, run, .{self})) |index| {
            _ = self.hits[index].fetchAdd(1, .monotonic);
        }
    }
};

test "a changing limit honors reservations, retires workers, and issues every published index once" {
    var backend = std.Io.Threaded.init(std.testing.allocator, .{});
    defer backend.deinit();
    const io = backend.io();
    var group: std.Io.Group = .init;
    defer group.cancel(io);
    var pool: TestPool = undefined;
    pool = .{ .queue = .{
        .io = io,
        .group = &group,
        .limit = .{ .read = TestPool.read, .context = &pool, .ceiling = 3, .reserved = 1 },
    } };
    defer pool.start.set(io);
    const queue = &pool.queue;
    queue.publish(2, TestPool.run, .{&pool});
    pool.drain(false);
    try std.testing.expectEqual(2, queue.next);
    pool.target.store(8, .release);
    queue.publish(8, TestPool.run, .{&pool});
    try std.testing.expectEqual(2, queue.background);
    pool.target.store(2, .release);
    pool.start.set(io);
    try group.await(io);
    try std.testing.expectEqual(0, queue.background);
    try std.testing.expectEqual(2, queue.next);
    pool.target.store(3, .release);
    queue.publish(pool.hits.len, TestPool.run, .{&pool});
    pool.drain(false);
    try group.await(io);
    for (&pool.hits) |*hit| try std.testing.expectEqual(1, hit.load(.monotonic));
}

test "adaptive admission falls back to the caller when concurrency is unavailable" {
    const io = std.Io.Threaded.global_single_threaded.io();
    var group: std.Io.Group = .init;
    defer group.cancel(io);
    var pool: TestPool = undefined;
    pool = .{ .queue = .{
        .io = io,
        .group = &group,
        .limit = .{ .read = TestPool.read, .context = &pool, .ceiling = 4 },
    } };
    pool.target.store(4, .release);
    pool.queue.publish(pool.hits.len, TestPool.run, .{&pool});
    pool.drain(false);
    try group.await(io);
    for (&pool.hits) |*hit| try std.testing.expectEqual(1, hit.load(.monotonic));
}
