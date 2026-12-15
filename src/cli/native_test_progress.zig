// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

const std = @import("std");
const terminal = @import("terminal.zig");
const standard_json = @import("solidity").standard_json;

pub const Progress = struct {
    io: std.Io,
    human: bool,
    live: bool,
    started: std.Io.Timestamp,
    compile_limit: usize,
    mutex: std.Io.Mutex = .init,
    ticker: std.Io.Group = .init,
    root: std.Progress.Node = .none,
    compile_node: std.Progress.Node = .none,
    test_node: std.Progress.Node = .none,
    compile_state: enum { starting, validating, compiling, cached, done, failed } = .starting,
    compile_stage: standard_json.ProgressStage = .parsing_sources,
    analysis_name: [64]u8 = undefined,
    analysis_name_len: usize = 0,
    compile_done: usize = 0,
    compile_total: usize = 0,
    compile_active: usize = 1,
    compile_peak: usize = 0,
    compile_duration: std.Io.Duration = .zero,
    test_started: ?std.Io.Timestamp = null,
    first_result: ?std.Io.Duration = null,
    test_total: ?usize = null,
    test_done: usize = 0,
    test_passed: usize = 0,
    test_failed: usize = 0,
    test_skipped: usize = 0,
    test_active: usize = 0,
    test_peak: usize = 0,
    test_limit: usize = 0,

    pub fn begin(self: *Progress, tty: bool) !void {
        if (!self.human or !self.live) return;
        const build_label = if (@import("builtin").mode == .debug) " (Debug build)" else "";
        if (tty) {
            self.root = std.Progress.start(self.io, .{ .root_name = "oksolc test" ++ build_label });
            self.compile_node = self.root.start("Compile", 0);
        }
        if (self.root.index == .none) {
            var buffer: [128]u8 = undefined;
            const line = try std.mem.print(&buffer, "Compile (up to {d} worker{s})" ++ build_label ++ "\n", .{ self.compile_limit, plural(self.compile_limit) });
            try std.Io.File.stderr().writeStreamingAll(self.io, line);
        } else {
            self.render();
            self.ticker.concurrent(self.io, tick, .{self}) catch |err| switch (err) {
                error.ConcurrencyUnavailable => {}, // Compiler and test events still update the display.
            };
        }
    }

    pub fn finish(self: *Progress) void {
        if (self.root.index == .none) return;
        self.ticker.cancel(self.io);
        self.test_node.end();
        self.compile_node.end();
        self.root.end();
        self.root = .none;
        self.compile_node = .none;
        self.test_node = .none;
    }

    fn tick(self: *Progress) std.Io.Cancelable!void {
        while (true) {
            try std.Io.sleep(self.io, .fromMilliseconds(200), .awake);
            self.mutex.lockUncancelable(self.io);
            defer self.mutex.unlock(self.io);
            self.render();
        }
    }

    pub fn reporter(self: *Progress) ?standard_json.ProgressReporter {
        if (!self.human) return null;
        return .{ .context = self, .report_fn = compilerUpdate };
    }

    fn compilerUpdate(context: ?*anyopaque, update: standard_json.ProgressUpdate) void {
        const self: *Progress = @ptrCast(@alignCast(context.?));
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        self.compile_state = .compiling;
        self.compile_stage = update.stage;
        if (update.stage == .analyzing_sources) {
            self.analysis_name_len = @min(update.item_name.len, self.analysis_name.len);
            @memcpy(self.analysis_name[0..self.analysis_name_len], update.item_name[0..self.analysis_name_len]);
        }
        self.compile_done = update.completed_items;
        self.compile_total = update.estimated_total_items;
        self.compile_active = update.active_workers;
        self.compile_peak = @max(self.compile_peak, update.active_workers);
        self.render();
    }

    pub fn checkingCache(self: *Progress) void {
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        self.compile_state = .validating;
        self.render();
    }

    pub fn cacheHit(self: *Progress) void {
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        self.compile_duration = self.started.durationTo(std.Io.Clock.awake.now(self.io));
        self.compile_state = .cached;
        self.render();
    }

    pub fn compiled(self: *Progress, ns: u64, failed: bool) void {
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        self.compile_duration = .fromNanoseconds(ns);
        if (failed) self.compile_state = .failed else if (self.compile_state != .cached) self.compile_state = .done;
        self.render();
    }

    pub fn planEarlyTest(self: *Progress) !void {
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        switch (self.compile_state) {
            .done, .cached, .failed => return,
            else => {},
        }
        if (self.test_total != null) return;
        self.test_limit = 1;
        if (self.human and self.live and self.root.index == .none)
            try std.Io.File.stderr().writeStreamingAll(self.io, "Test while compiling (up to 1 worker)\n");
    }

    pub fn planTests(self: *Progress, total: usize, limit: usize) !void {
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        self.test_total = total;
        self.test_limit = limit;
        self.render();
        if (self.human and self.live and self.root.index == .none) {
            var buffer: [128]u8 = undefined;
            const line = try std.mem.print(&buffer, "Test {d} case{s} (up to {d} worker{s})\n", .{ total, plural(total), limit, plural(limit) });
            try std.Io.File.stderr().writeStreamingAll(self.io, line);
        }
    }

    pub fn workerStart(self: *Progress) void {
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        if (self.test_started == null) {
            self.test_started = std.Io.Clock.awake.now(self.io);
            self.test_node = self.root.start("Test", 0);
        }
        self.test_active += 1;
        self.test_peak = @max(self.test_peak, self.test_active);
        self.render();
    }

    pub fn workerStop(self: *Progress) void {
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        self.test_active -= 1;
        self.render();
    }

    pub const Result = enum { passed, failed, skipped };

    pub fn result(self: *Progress, status: Result) void {
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        if (self.first_result == null) self.first_result = self.started.durationTo(std.Io.Clock.awake.now(self.io));
        self.test_done += 1;
        switch (status) {
            .passed => self.test_passed += 1,
            .failed => self.test_failed += 1,
            .skipped => self.test_skipped += 1,
        }
        self.render();
    }

    pub fn campaign(self: *Progress, contract: []const u8, signature: []const u8, total: u32) std.Progress.Node {
        if (self.root.index == .none) return .none;
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        var name: [std.Progress.Node.max_name_len]u8 = undefined;
        var writer: std.Io.Writer = .fixed(&name);
        writer.print("{s}.{s}", .{ contract, signature }) catch |err| switch (err) {
            error.WriteFailed => {}, // The fixed buffer holds the visible prefix.
        };
        for (writer.buffered()) |*c| if (c.* < ' ' or c.* >= 127) {
            c.* = '?';
        };
        return self.test_node.start(writer.buffered(), total);
    }

    pub fn writeCompile(self: *const Progress, term: std.Io.Terminal) !void {
        const state = switch (self.compile_state) {
            .cached => "cached",
            .done => "finished",
            .failed => "failed",
            else => return,
        };
        try terminal.styled(term, if (self.compile_state == .failed) .red else .cyan, "Compile", .{});
        try term.writer.print(" {s} in {f}", .{ state, terminal.elapsed(self.compile_duration) });
        if (self.compile_state != .cached) try term.writer.print(" ({d}/{d} peak workers)", .{ self.compile_peak, self.compile_limit });
        try term.writer.writeByte('\n');
    }

    fn render(self: *Progress) void {
        if (self.root.index == .none) return;
        const now = std.Io.Clock.awake.now(self.io);
        switch (self.compile_state) {
            .cached => setLabel(self.compile_node, "Compile cached  {f}", .{terminal.elapsed(self.compile_duration)}),
            .done => setLabel(self.compile_node, "Compile [{s}] done  {f}  peak {d}/{d} workers", .{
                bar(1, 1)[0..], terminal.elapsed(self.compile_duration), self.compile_peak, self.compile_limit,
            }),
            .failed => setLabel(self.compile_node, "Compile failed  {f}", .{terminal.elapsed(self.compile_duration)}),
            .starting, .validating => setLabel(self.compile_node, "Compile {s}  {f}", .{
                if (self.compile_state == .validating) "validating cache" else "starting",
                terminal.elapsed(self.started.durationTo(now)),
            }),
            .compiling => {
                const label = stageLabel(self.compile_stage);
                const time = terminal.elapsed(self.started.durationTo(now));
                if (self.compile_stage == .analyzing_sources) {
                    const pass = if (self.analysis_name_len == 0) label else self.analysis_name[0..self.analysis_name_len];
                    if (self.compile_total == 0) {
                        setLabel(self.compile_node, "Compile {s}  {f}  serial (1 worker)", .{ pass, time });
                    } else {
                        setLabel(self.compile_node, "Compile [{s}] {s}  {d}/{d} sources  {f}  serial (1 worker)", .{
                            bar(self.compile_done, self.compile_total)[0..], pass, self.compile_done, self.compile_total, time,
                        });
                    }
                } else if (self.compile_total == 0) {
                    setLabel(self.compile_node, "Compile {s}  {f}  {d}/{d} workers", .{ label, time, self.compile_active, self.compile_limit });
                } else {
                    setLabel(self.compile_node, "Compile [{s}] {d}/{d} {s}  {f}  {d}/{d} workers", .{
                        bar(self.compile_done, self.compile_total)[0..], self.compile_done, self.compile_total, label, time, self.compile_active, self.compile_limit,
                    });
                }
            },
        }
        if (self.test_started) |start| {
            if (self.compile_state == .failed) {
                self.test_node.setName("Test blocked by compilation errors");
                return;
            }
            const time = terminal.elapsed(start.durationTo(now));
            if (self.test_total) |total| {
                setLabel(self.test_node, "Test    [{s}] {d}/{d}  {d}/{d} workers  {d} pass {d} fail {d} skip  {f}", .{
                    bar(self.test_done, total)[0..], self.test_done, total, self.test_active, self.test_limit, self.test_passed, self.test_failed, self.test_skipped, time,
                });
            } else {
                setLabel(self.test_node, "Test    {d} provisional  {d}/{d} workers  {d} pass {d} fail {d} skip  {f}", .{
                    self.test_done, self.test_active, self.test_limit, self.test_passed, self.test_failed, self.test_skipped, time,
                });
            }
        }
    }
};

fn stageLabel(stage: standard_json.ProgressStage) []const u8 {
    return switch (stage) {
        .parsing_sources => "sources parsed",
        .analyzing_sources => "analyzing sources",
        .generating_contracts => "contracts processed",
        .compiling_yul => "compiling Yul",
        .writing_output => "writing artifacts",
    };
}

fn plural(count: usize) []const u8 {
    return if (count == 1) "" else "s";
}

fn setLabel(node: std.Progress.Node, comptime format: []const u8, args: anytype) void {
    var buffer: [std.Progress.Node.max_name_len]u8 = undefined;
    var writer: std.Io.Writer = .fixed(&buffer);
    writer.print(format, args) catch |err| switch (err) {
        error.WriteFailed => {}, // The fixed buffer holds the visible prefix.
    };
    node.setName(writer.buffered());
}

fn bar(done: usize, total: usize) [10]u8 {
    var display: [10]u8 = @splat('.');
    if (total != 0) {
        const filled: usize = @intCast(@as(u128, @min(done, total)) * display.len / total);
        @memset(display[0..filled], '#');
    }
    return display;
}
