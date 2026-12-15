// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

//! Sample on demand at job boundaries. The fixed scheduler never probes the host.
const std = @import("std");
const os = @import("builtin").os.tag;
const Controller = @This();

pub const max_jobs = 8;
const interval_ms = 100;
const MiB = 1024 * 1024;
const min_worker_bytes = 512 * MiB;

io: std.Io,
logical: usize,
ceiling: usize,
target: usize,
last_ms: ?i64 = null,

pub fn init(io: std.Io) Controller {
    const logical = @max(1, std.Thread.getCpuCount() catch 1);
    const physical = switch (os) {
        .macos => macPhysicalCores(),
        .linux => linuxPhysicalCores(io),
        else => null,
    };
    var capacity: Capacity = .{ .cores = @min(logical, physical orelse 2) };
    if (os == .linux) applyCgroupLimits(io, &capacity);
    const ceiling = std.math.clamp(capacity.cores, 1, max_jobs);
    return .{ .io = io, .logical = logical, .ceiling = ceiling, .target = @min(2, ceiling) };
}

pub fn read(context: *anyopaque, active: usize) usize {
    const self: *Controller = @ptrCast(@alignCast(context));
    const now = std.Io.Clock.awake.now(self.io).toMilliseconds();
    if (self.last_ms) |last| {
        if (now - last < interval_ms) return self.target;
    }
    // A long-running contract can take seconds between claims. Only reset
    // a long-lived session when there are no background workers left.
    const fresh = self.last_ms == null or (active == 1 and now - self.last_ms.? > 2000);
    self.last_ms = now;
    const capacity = sample(self.io, self.logical, self.ceiling);
    self.target = adjust(self.target, active, capacity, fresh);
    return self.target;
}

const Capacity = struct {
    cores: usize,
    available: ?u64 = null,
    rss: u64 = 0,
    spare: ?usize = null,
};

fn adjust(current: usize, active: usize, capacity: Capacity, fresh: bool) usize {
    var limit = @min(capacity.cores, capacity.spare orelse 2);
    if (capacity.available) |available| {
        // Retain headroom for the host and the serial frontend. A worker's
        // observed cost can exceed the floor on large optimized contracts.
        const per_worker = @max(min_worker_bytes, capacity.rss / active);
        const room = available -| min_worker_bytes;
        if (room < per_worker) return 1;
        // Budget the floor for existing jobs too, including workers that
        // have started but have yet to allocate their full working sets.
        const slots = (room +| capacity.rss) / per_worker;
        limit = @min(limit, std.math.cast(usize, slots) orelse max_jobs);
    } else limit = @min(limit, 2);
    const ramp = if (fresh) @as(usize, 2) else current + @as(usize, @intFromBool(active >= current));
    return @max(1, @min(limit, ramp));
}

extern "c" fn getloadavg(values: [*]f64, count: c_int) c_int;
extern fn oksolc_available_memory(available: *u64) c_int;

fn sample(io: std.Io, logical: usize, ceiling: usize) Capacity {
    var result: Capacity = .{ .cores = ceiling };
    if (os != .linux and os != .macos) return result;
    var load: [1]f64 = undefined;
    if (getloadavg(&load, 1) == 1 and std.math.isFinite(load[0]) and load[0] >= 0) {
        const busy: usize = @intFromFloat(@min(@round(load[0]), @as(f64, @floatFromInt(logical))));
        result.spare = logical - busy;
    }
    var usage: std.c.rusage = undefined;
    if (std.c.getrusage(std.c.rusage.SELF, &usage) == 0 and usage.maxrss > 0) {
        result.rss = @as(u64, @intCast(usage.maxrss)) *| (if (os == .linux) @as(u64, 1024) else 1);
    } else result.cores = @min(2, result.cores);
    if (os == .macos) {
        var available: u64 = undefined;
        if (oksolc_available_memory(&available) == 0) result.available = available;
    } else {
        var buffer: [4096]u8 = undefined;
        if (readFile(io, "/proc/meminfo", &buffer)) |contents|
            result.available = memAvailable(contents);
        if (result.available == null) result.cores = @min(2, result.cores);
        applyCgroupLimits(io, &result);
    }
    return result;
}

fn macPhysicalCores() ?usize {
    var count: u32 = 0;
    var size: usize = @sizeOf(u32);
    if (std.c.sysctlbyname("hw.physicalcpu", &count, &size, null, 0) != 0 or count == 0) return null;
    return count;
}

fn readFile(io: std.Io, path: []const u8, buffer: []u8) ?[]const u8 {
    const bytes = std.Io.Dir.cwd().readFile(io, path, buffer) catch return null;
    return std.mem.trim(u8, bytes, " \t\r\n");
}

fn number(bytes: []const u8) ?u64 {
    return std.fmt.parseInt(u64, bytes, 10) catch null;
}

fn memAvailable(contents: []const u8) ?u64 {
    var lines = std.mem.tokenizeScalar(u8, contents, '\n');
    while (lines.next()) |line| {
        var fields = std.mem.tokenizeAny(u8, line, " \t");
        if (!std.mem.eql(u8, fields.next() orelse continue, "MemAvailable:")) continue;
        return (number(fields.next() orelse return null) orelse return null) *| 1024;
    }
    return null;
}

fn linuxPhysicalCores(io: std.Io) ?usize {
    const allowed = std.posix.sched_getaffinity(0) catch return null;
    var seen: [max_jobs]u64 = undefined;
    var count: usize = 0;
    for (allowed, 0..) |mask, word| {
        var bits = mask;
        while (bits != 0) : (bits &= bits - 1) {
            const cpu = word * @bitSizeOf(@TypeOf(bits)) + @ctz(bits);
            var path: [128]u8 = undefined;
            var value: [128]u8 = undefined;
            const file = std.mem.print(&path, "/sys/devices/system/cpu/cpu{d}/topology/thread_siblings_list", .{cpu}) catch return null;
            const siblings = readFile(io, file, &value) orelse return null;
            // The first CPU in the sibling set identifies a physical core,
            // even when affinity permits only its other hardware thread.
            var ids = std.mem.tokenizeAny(u8, siblings, ",-");
            const first = number(ids.next() orelse return null) orelse return null;
            if (std.mem.findScalar(u64, seen[0..count], first) != null) continue;
            seen[count] = first;
            count += 1;
            if (count == seen.len) break;
        }
        if (count == seen.len) break;
    }
    return count;
}

fn quota(value: []const u8) ?usize {
    var fields = std.mem.tokenizeAny(u8, value, " \t");
    const duration = number(fields.next() orelse return null) orelse return null;
    const period = number(fields.next() orelse return null) orelse return null;
    if (period == 0) return null;
    return std.math.cast(usize, @max(1, duration / period));
}

fn groupFile(io: std.Io, path: []const u8, file: []const u8, value: []u8) ?[]const u8 {
    var buffer: [std.Io.Dir.max_path_bytes]u8 = undefined;
    const full = std.mem.print(&buffer, "/sys/fs/cgroup{s}/{s}", .{ path, file }) catch return null;
    return readFile(io, full, value);
}

fn groupPath(data: []const u8) []const u8 {
    var lines = std.mem.tokenizeScalar(u8, data, '\n');
    while (lines.next()) |line| {
        if (!std.mem.startsWith(u8, line, "0::/")) continue;
        var parts = std.mem.tokenizeScalar(u8, line[3..], '/');
        while (parts.next()) |part| if (std.mem.eql(u8, part, "..")) return "";
        return std.mem.trimEnd(u8, line[3..], "/");
    }
    return "";
}

fn applyCgroupLimits(io: std.Io, capacity: *Capacity) void {
    // Unified cgroup limits are hierarchical. Include the mount root when
    // running in a container with a private cgroup namespace.
    var membership: [std.Io.Dir.max_path_bytes]u8 = undefined;
    var path = groupPath(readFile(io, "/proc/self/cgroup", &membership) orelse "");
    while (true) {
        var value: [128]u8 = undefined;
        if (groupFile(io, path, "cpu.max", &value)) |bytes| {
            if (quota(bytes)) |cores| capacity.cores = @min(capacity.cores, cores);
        }
        if (groupFile(io, path, "memory.max", &value)) |bytes| {
            if (number(bytes)) |maximum| {
                if (number(groupFile(io, path, "memory.current", &value) orelse "")) |used| {
                    capacity.available = @min(capacity.available orelse std.math.maxInt(u64), maximum -| used);
                }
            }
        }
        if (path.len == 0) break;
        path = path[0..std.mem.findScalarLast(u8, path, '/').?];
    }
}

test "adaptive scheduling starts small, grows on demand and backs off at job boundaries" {
    var host: Capacity = .{ .cores = 8, .available = 12 * 1024 * MiB, .spare = 16 };
    try std.testing.expectEqual(2, adjust(8, 1, host, true));
    try std.testing.expectEqual(3, adjust(2, 2, host, false));
    try std.testing.expectEqual(3, adjust(3, 2, host, false));
    try std.testing.expectEqual(8, adjust(8, 8, host, false));
    host.cores = 4;
    try std.testing.expectEqual(4, adjust(8, 8, host, false));
    host.spare = 1;
    try std.testing.expectEqual(1, adjust(4, 4, host, false));
    host.spare = 0;
    try std.testing.expectEqual(1, adjust(4, 4, host, true));
    host.spare = 7;
    host.available = min_worker_bytes;
    try std.testing.expectEqual(1, adjust(4, 4, host, false));
    host.available = 2 * 1024 * MiB;
    host.rss = 8 * 1024 * MiB;
    try std.testing.expectEqual(1, adjust(4, 4, host, false));
    host.rss = 64 * MiB;
    try std.testing.expectEqual(3, adjust(6, 6, host, false));
    host.available = 2 * min_worker_bytes;
    try std.testing.expectEqual(1, adjust(2, 2, host, false));
    host.rss = min_worker_bytes;
    try std.testing.expectEqual(2, adjust(1, 1, host, false));
    host.available = null;
    try std.testing.expectEqual(2, adjust(6, 6, host, false));
    host.cores = 1;
    try std.testing.expectEqual(1, adjust(6, 6, host, false));
}

test "adaptive host sampling respects the machine limit" {
    var controller = init(std.testing.io);
    const current = read(&controller, 1);
    try std.testing.expect(current >= 1 and current <= 2);
    try std.testing.expect(current <= controller.ceiling and controller.ceiling <= max_jobs);
}

test "Linux host sampling handles nested cgroup v2 paths, quotas and memory" {
    try std.testing.expectEqual(2, quota("250000 100000").?);
    try std.testing.expectEqual(1, quota("50000 100000").?);
    try std.testing.expect(quota("max 100000") == null);
    try std.testing.expect(quota("300000 0") == null);
    try std.testing.expectEqualStrings("/user.slice/job", groupPath("1:cpu:/cpu\n0::/user.slice/job/\n"));
    try std.testing.expectEqualStrings("", groupPath("0::/"));
    try std.testing.expectEqualStrings("", groupPath("0::/../../host"));
    try std.testing.expectEqual(1234 * 1024, memAvailable("MemFree: 12 kB\nMemAvailable:   1234 kB\n").?);
    try std.testing.expect(memAvailable("MemFree: 23 kB\n") == null);
}
