// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

const std = @import("std");
const terminal = @import("terminal.zig");
const solidity = @import("solidity");
const evm = @import("okevm");
const abi = @import("native_test_abi.zig");
const artifacts = @import("native_test_artifacts.zig");
const test_config = @import("native_test_config.zig");
const invariant = @import("native_test_invariant.zig");
const test_host = @import("native_test_host.zig");
const resources = @import("native_test_services.zig");
const Host = test_host.Host;
const EvmVersion = solidity.liblangutil.evm_version.EVMVersion;
const SynchronizedAllocator = solidity.libsolutil.synchronized_allocator.SynchronizedAllocator;
const sender: u160 = 0x1804c8ab1f12e6bbf3894d4083f33e07309d1f38;
const fixture_balance: u256 = std.math.maxInt(u96);
pub const Compilation = artifacts.Compilation;
pub const Catalog = artifacts.Catalog;
pub const Progress = @import("native_test_progress.zig").Progress;
pub const history = @import("native_test_history.zig");
const CaseId = history.CaseId;
const TestSelection = solidity.standard_json.NativeTestSelection;

pub const Runtime = struct {
    fork: evm.Spec,
    codegen: EvmVersion,
    gas_limit: u64,

    pub fn parse(fork_name: []const u8, target: ?[]const u8, gas_limit_override: ?u64) !Runtime {
        const fork = evm.Spec.parse(fork_name) orelse return error.UnknownRuntimeFork;
        const latest = EvmVersion.init(switch (fork) {
            .shanghai => .Shanghai,
            .cancun => .Cancun,
            .prague => .Prague,
            .osaka, .bpo1, .bpo2 => .Osaka,
        });
        const codegen = if (target) |name| EvmVersion.fromString(name) orelse return error.UnknownEvmVersion else latest;
        if (codegen.after(latest)) return error.IncompatibleEvmVersion;
        const gas_limit = gas_limit_override orelse 1_073_741_824;
        if (gas_limit == 0 or gas_limit > std.math.maxInt(i64)) return error.InvalidGasLimit;
        return .{ .fork = fork, .codegen = codegen, .gas_limit = gas_limit };
    }

    fn config(self: Runtime) evm.Config {
        return .{
            .fork = self.fork,
            .chain_id = 31337,
            .block_number = 1,
            .timestamp = 1,
            .blob_base_fee = 1,
            .block_gas_limit = self.gas_limit,
        };
    }
};

pub const Options = struct {
    rpc_endpoints: test_config.Settings.Endpoints = .empty,
    rpc_access: @import("native_test_public_rpc.zig").Access = .{},
    fork_state_access: evm.rpc_fork.StateAccess = .proofs,
    runtime: Runtime,
    code_size_limit: ?usize = null,
    foundry_profile: []const u8 = "default",
    allow_internal_expect_revert: bool = false,
    legacy_assertions: bool = false,
    isolate: bool = true,
    variables: []const []const u8 = &.{},
    show_logs: bool = false,
    profile_invariants: bool = false,
    test_jobs: usize = 1,
    worker_limit: ?solidity.standard_json.AdaptiveQueue.Limit = null,
    services: ?*resources.Services = null,
    fuzz: FuzzOptions = .{},
    invariant: invariant.Options = .{},
    catalog: Catalog = .{},
    match_contract: ?[]const u8,
    match_test: ?[]const u8,
    json: bool,
    verbose: bool = false,
    rerun: ?[]const CaseId = null,
    replay_history: ?*const history.Record = null,
    history_path: ?[]const u8 = null,
    history_record: history.Record = .{},
    rerun_args: []const []const u8 = &.{},
    progress: ?*Progress = null,
    overlap: ?*Overlap = null,
    compile_ns: u64 = 0,
};

const FuzzOptions = struct {
    runs: u32 = 256,
    max_rejects: u32 = 4096,
    seed: u64 = 0,
};

/// Treat matching files as compilation roots. Imports still use the compiler's
/// regular resolver, and artifact names are checked again after compilation.
pub fn sourceMatches(allocator: std.mem.Allocator, name: []const u8, content: []const u8, filter: []const u8) !bool {
    if (std.mem.find(u8, name, filter) != null) return true;
    const scanner = solidity.liblangutil.scanner;
    var stream = scanner.CharStream.initBorrowed(content, name);
    var tokens = try scanner.Scanner.init(allocator, &stream, .Solidity);
    defer tokens.deinit();
    var full_name: std.ArrayList(u8) = .empty;
    defer full_name.deinit(allocator);
    try full_name.appendSlice(allocator, name);
    try full_name.append(allocator, ':');
    const prefix_len = full_name.items.len;
    while (tokens.currentToken() != .EOS) {
        switch (tokens.currentToken()) {
            .Contract, .Interface, .Library => {
                if (try tokens.next() != .Identifier) continue;
                full_name.items.len = prefix_len;
                try full_name.appendSlice(allocator, tokens.currentLiteral());
                if (std.mem.find(u8, full_name.items, filter) != null) return true;
            },
            else => {},
        }
        _ = try tokens.next();
    }
    return false;
}

const Status = enum { passed, failed, skipped, unsupported, host_error };
const Phase = enum { deploy, setup, call };
const FuzzStats = struct {
    seed: u64,
    runs: u32 = 0,
    rejects: u64 = 0,
    counterexample: ?[]const u8 = null,
};
const InvariantStep = struct { sender: []const u8, target: []const u8, calldata: []const u8 };
const InvariantTiming = struct {
    target_discovery_ns: u64 = 0,
    sequence_state_ns: u64 = 0,
    calldata_ns: u64 = 0,
    handler_ns: u64 = 0,
    check_ns: u64 = 0,

    const Probe = struct {
        io: std.Io,
        started: std.Io.Timestamp,
        total: ?*u64,

        inline fn begin(io: std.Io, profile: ?*InvariantTiming, comptime field: []const u8) Probe {
            const total = if (profile) |timing| &@field(timing, field) else null;
            return .{
                .io = io,
                .started = if (total != null) std.Io.Clock.awake.now(io) else undefined,
                .total = total,
            };
        }

        inline fn end(self: Probe) void {
            if (self.total) |total| total.* +|= elapsed(self.io, self.started);
        }
    };
};

const InvariantStats = struct {
    seed: u64,
    runs: u32 = 0,
    calls: u64 = 0,
    reverts: u64 = 0,
    rejects: u64 = 0,
    counterexample: ?[]const InvariantStep = null,
    timings: ?*const InvariantTiming = null,
};
const Detail = union(enum) {
    message: []const u8,
    fault: evm.Fault,

    fn raw(self: Detail) []const u8 {
        return switch (self) {
            .message => |message| message,
            .fault => |fault| @tagName(fault),
        };
    }

    pub fn jsonStringify(self: Detail, writer: *std.json.Stringify) !void {
        try writer.write(self.raw());
    }

    fn eql(a: ?Detail, b: ?Detail) bool {
        const left = a orelse return b == null;
        const right = b orelse return false;
        return switch (left) {
            .message => |message| right == .message and std.mem.eql(u8, message, right.message),
            .fault => |fault| right == .fault and fault == right.fault,
        };
    }
};

const Outcome = struct {
    status: Status,
    phase: Phase = .call,
    detail: ?Detail = null,
    gas_used: ?u64 = null,
    fuzz: ?FuzzStats = null,
    invariant: ?InvariantStats = null,
};

const Row = struct {
    source: []const u8,
    contract: []const u8,
    signature: []const u8,
    outcome: Outcome,

    fn caseId(self: *const Row) CaseId {
        return .{ .source = self.source, .contract = self.contract, .signature = self.signature };
    }
};

fn unresolvedCases(arena: std.mem.Allocator, ids: []const CaseId, rows: []const Row) ![]const CaseId {
    if (rows.len == 0) return ids;
    // History is sorted by full test ID. Results arrive in suite order.
    const matched = try arena.alloc(bool, ids.len);
    defer arena.free(matched);
    @memset(matched, false);
    for (rows) |*row| {
        if (row.caseId().indexIn(ids)) |i| matched[i] = true;
    }
    var missing: std.ArrayList(CaseId) = .empty;
    errdefer missing.deinit(arena);
    for (ids, matched) |id, found| {
        if (!found) try missing.append(arena, id);
    }
    return missing.items;
}

const Timing = struct {
    compile_ns: u64 = 0,
    // The single compiler request includes catalog generation in compile_ns.
    catalog_compile_ns: u64 = 0,
    run_wall_ns: u64 = 0,
    // Preparation and execution are summed across concurrent tasks.
    suite_preparation_ns: u64 = 0,
    test_execution_ns: u64 = 0,
};

const Totals = struct {
    passed: usize = 0,
    failed: usize = 0,
    skipped: usize = 0,
    unsupported: usize = 0,
    host_errors: usize = 0,
};

pub fn elapsed(io: std.Io, start: std.Io.Timestamp) u64 {
    return @intCast(@max(0, start.durationTo(std.Io.Clock.awake.now(io)).toNanoseconds()));
}

fn writeDiagnostic(writer: *std.Io.Writer, message: artifacts.Diagnostic) !void {
    const term = terminal.stderr(writer);
    const formatted = std.mem.trimEnd(u8, message.formattedMessage, "\n");
    var lines = std.mem.splitScalar(u8, formatted, '\n');
    const head = lines.first();
    // Solidity starts each diagnostic with its kind (e.g. ParserError).
    const end = std.mem.findScalar(u8, head, ':') orelse head.len;
    const color: std.Io.Terminal.Color = if (message.isError()) .red else if (std.mem.eql(u8, message.severity, "warning")) .yellow else .cyan;
    try terminal.styled(term, color, "{f}", .{terminal.text(head[0..end])});
    try writer.print("{f}\n", .{terminal.text(head[end..])});
    while (lines.next()) |line| {
        // Source excerpts may use tabs to align their location markers.
        var parts = std.mem.splitScalar(u8, line, '\t');
        try writer.print("{f}", .{terminal.text(parts.first())});
        while (parts.next()) |part| try writer.print("\t{f}", .{terminal.text(part)});
        try writer.writeByte('\n');
    }
}

pub fn run(init: std.process.Init, compilation: *const Compilation, options: Options) !bool {
    var arena = std.heap.ArenaAllocator.init(init.gpa);
    defer arena.deinit();
    const results = arena.allocator();
    var compile_error_count: usize = 0;
    if (compilation.errors.len != 0) {
        var diagnostics_buffer: [4096]u8 = undefined;
        const diagnostics = try init.io.lockStderr(&diagnostics_buffer, null);
        defer init.io.unlockStderr();
        const writer = &diagnostics.file_writer.interface;
        var view_suggestions: usize = 0;
        if (!options.verbose and !options.json) {
            for (compilation.errors) |message| view_suggestions += @intFromBool(message.isViewSuggestion());
        }
        for (compilation.errors) |message| {
            if (view_suggestions > 1 and message.isViewSuggestion()) continue;
            try writeDiagnostic(writer, message);
            if (message.isError()) compile_error_count += 1;
        }
        if (view_suggestions > 1) {
            try terminal.styled(terminal.stderr(writer), .yellow, "Warning", .{});
            try writer.print(": {d} functions can be marked view. Use --verbose for their locations.\n", .{view_suggestions});
        }
        try writer.flush();
    }
    const compile_errors = compile_error_count != 0;
    if (options.progress) |progress| progress.compiled(options.compile_ns, compile_errors);

    var timing: Timing = .{ .compile_ns = options.compile_ns };
    var rows: std.ArrayList(Row) = .empty;
    defer rows.deinit(results);
    const start = std.Io.Clock.awake.now(init.io);
    if (options.overlap) |overlap| overlap.close(!compile_errors);
    // Join before the caller can release its compiler response and catalog,
    // including when planning or running the remaining suites fails.
    defer if (options.overlap) |overlap| overlap.cancelAndJoin();
    if (!compile_errors) {
        const started = if (options.overlap) |overlap| overlap.started_at orelse start else start;
        try runSuites(init, results, options, compilation, options.catalog, &rows, &timing);
        timing.run_wall_ns = elapsed(init.io, started);
    } else if (options.overlap) |overlap| try overlap.join();
    if (options.progress) |progress| progress.finish();
    var totals: Totals = .{};
    for (rows.items) |row| switch (row.outcome.status) {
        .passed => totals.passed += 1,
        .failed => totals.failed += 1,
        .skipped => totals.skipped += 1,
        .unsupported => totals.unsupported += 1,
        .host_error => totals.host_errors += 1,
    };
    const empty_replay = if (options.rerun) |ids| ids.len == 0 else false;
    const unresolved: []const CaseId = if (!compile_errors and options.replay_history != null)
        try unresolvedCases(results, options.replay_history.?.cases, rows.items)
    else
        &.{};
    const passed = !compile_errors and unresolved.len == 0 and (rows.items.len > 0 or empty_replay) and totals.passed + totals.skipped == rows.items.len;
    if (!compile_errors and rows.items.len > 0) {
        if (options.history_path) |path| {
            var failures: std.ArrayList(CaseId) = .empty;
            for (rows.items) |*row| if (isFailure(row.outcome.status)) {
                try failures.append(results, row.caseId());
            };
            try failures.appendSlice(results, unresolved);
            var record = options.history_record;
            if (unresolved.len != 0) try record.restoreSelection(results, options.replay_history.?);
            record.cases = failures.items;
            record.trust_fork_rpc = options.fork_state_access == .trusted_rpc;
            record.save(init.io, path) catch |err| {
                try terminal.message(init.io, .yellow, "Warning", "Could not save test failures for --rerun-failed [{s}]", .{@errorName(err)});
            };
        }
    }
    var buffer: [8192]u8 = undefined;
    var stdout = std.Io.File.stdout().writerStreaming(init.io, &buffer);
    if (options.json) {
        try std.json.Stringify.value(.{
            .passed = passed,
            .compile_errors = compile_errors,
            .fork = options.runtime.fork.name(),
            .evm_version = options.runtime.codegen.name(),
            .timings = timing,
            .summary = totals,
            .tests = rows.items,
            .unresolved = if (unresolved.len != 0) unresolved else null,
        }, .{ .emit_null_optional_fields = false }, &stdout.interface);
        try stdout.interface.writeByte('\n');
    } else {
        const term = terminal.stdout(&stdout.interface);
        if (options.progress) |progress| try progress.writeCompile(term);
        var first: usize = 0;
        while (first < rows.items.len) {
            var end = first + 1;
            const row = rows.items[first];
            while (end < rows.items.len and std.mem.eql(u8, row.contract, rows.items[end].contract) and
                std.mem.eql(u8, row.source, rows.items[end].source)) end += 1;
            try writeSuite(term, results, options, rows.items[first..end]);
            first = end;
        }
        if (unresolved.len != 0) {
            try terminal.styled(term, .red, "Incomplete replay", .{});
            try term.writer.writeAll("  Unresolved tests remain in failure history\n");
            for (unresolved) |id| {
                try term.writer.print("  {f}:{f}.{f}\n", .{ terminal.text(id.source), terminal.text(id.contract), terminal.text(id.signature) });
            }
            try term.writer.writeAll("Run oksolc test without --rerun-failed to refresh the history.\n");
        }
        if (compile_errors) {
            try terminal.styled(term, .red, "Tests blocked", .{});
            try term.writer.print(" by {d} compilation error{s}\n", .{ compile_error_count, if (compile_error_count == 1) "" else "s" });
        } else if (empty_replay) {
            try term.writer.writeAll("No failures to rerun from the last test run.\n");
        } else if (rows.items.len == 0) {
            try terminal.styled(term, .yellow, "No matching Solidity tests found\n", .{});
        } else {
            try terminal.styled(term, .bold, "Tests", .{});
            try term.writer.writeAll("  ");
            var separator: []const u8 = "";
            for ([_]Status{ .passed, .failed, .skipped, .unsupported, .host_error }, [_]usize{
                totals.passed, totals.failed, totals.skipped, totals.unsupported, totals.host_errors,
            }) |status, count| {
                if (count == 0) continue;
                try term.writer.writeAll(separator);
                const label = if (status == .host_error) (if (count == 1) "host error" else "host errors") else @tagName(status);
                try terminal.styled(term, statusColor(status), "{d} {s}", .{ count, label });
                separator = ", ";
            }
            const total_ns = if (options.progress) |progress| elapsed(init.io, progress.started) else timing.run_wall_ns;
            try term.writer.print("  ·  {f} total\n", .{terminal.elapsed(.fromNanoseconds(total_ns))});
            if (options.progress) |progress| if (progress.first_result) |time| {
                try term.writer.print("       {d}/{d} peak test workers  ·  first result at {f}", .{ progress.test_peak, progress.test_limit, terminal.elapsed(time) });
                if (options.overlap) |overlap| if (overlap.early_cases != 0) {
                    try term.writer.print("  ·  {d} finished during compilation", .{overlap.early_cases});
                };
                try term.writer.writeByte('\n');
            };
        }
    }
    try stdout.interface.flush();
    return passed;
}

fn isFailure(status: Status) bool {
    return status != .passed and status != .skipped;
}

fn statusColor(status: Status) std.Io.Terminal.Color {
    return switch (status) {
        .passed => .green,
        .failed, .host_error => .red,
        .skipped, .unsupported => .yellow,
    };
}

fn fixtureFailure(outcome: Outcome) bool {
    return isFailure(outcome.status) and outcome.phase != .call and outcome.fuzz == null and outcome.invariant == null;
}

fn sameFixtureFailure(a: Outcome, b: Outcome) bool {
    return fixtureFailure(b) and a.status == b.status and a.phase == b.phase and a.gas_used == b.gas_used and
        Detail.eql(a.detail, b.detail);
}

fn writeSuite(term: std.Io.Terminal, allocator: std.mem.Allocator, options: Options, rows: []const Row) !void {
    var fixture: ?Outcome = null;
    var blocked: usize = 0;
    if (!options.verbose) for (rows) |row| {
        if (fixture == null and fixtureFailure(row.outcome)) fixture = row.outcome;
        if (fixture) |failure| if (sameFixtureFailure(failure, row.outcome)) {
            blocked += 1;
        };
    };

    var opened = false;
    var replay: ?Row = null;
    var failure_lines: usize = 0;
    var denied_read = false;
    var denied_rpc = false;
    for (rows) |row| {
        const outcome = row.outcome;
        const failed = isFailure(outcome.status);
        if (!failed and !options.verbose and (if (outcome.invariant) |stats| stats.timings == null else true)) continue;
        if (!opened) {
            try terminal.styled(term, .bold, "{f}", .{terminal.text(row.contract)});
            try term.writer.writeAll("  ");
            try terminal.styled(term, .dim, "{f}\n", .{terminal.text(row.source)});
            opened = true;
        }
        const grouped = if (fixture) |failure| sameFixtureFailure(failure, outcome) else false;
        if (grouped and blocked == 0) continue;
        try term.writer.writeAll("  ");
        const label = switch (outcome.status) {
            .passed => "PASS",
            .failed => "FAIL",
            .host_error => "HOST ERROR",
            .skipped => "SKIP",
            .unsupported => "UNSUPPORTED",
        };
        try terminal.styled(term, statusColor(outcome.status), "{s}", .{label});
        if (grouped and blocked > 1) {
            try term.writer.print("  {d} tests blocked", .{blocked});
        } else {
            try term.writer.print("  {f}", .{terminal.text(row.signature)});
        }
        if (grouped) blocked = 0;
        try writeOutcome(term, outcome);
        if (outcome.detail) |detail| {
            if (outcome.status == .unsupported and std.mem.startsWith(u8, detail.raw(), "TestFileReadDenied")) denied_read = true;
            if (outcome.status == .unsupported and std.mem.startsWith(u8, detail.raw(), "ForkRpcNotAllowed")) denied_rpc = true;
        }
        if (failed) {
            failure_lines += 1;
            if (options.verbose) try writeRerun(term, allocator, options, row) else if (replay == null) {
                replay = row;
            }
        }
    }
    if (denied_read) try term.writer.writeAll("         Disk reads default to project files under the working directory. Use --allow-read PATH to select readable files or directories.\n");
    if (denied_rpc) try term.writer.writeAll("         Fork RPC access requires permission. Use --allow-fork-rpc URL for each endpoint you trust.\n");
    if (replay) |row| {
        try writeRerun(term, allocator, options, row);
        if (failure_lines > 1) try term.writer.writeAll("         Use --verbose for every failure's rerun command.\n");
    }
    if (opened) try term.writer.writeByte('\n');
}

fn writeOutcome(term: std.Io.Terminal, outcome: Outcome) !void {
    const writer = term.writer;
    if (outcome.phase != .call) try writer.writeAll(if (outcome.phase == .deploy) "  ·  deployment" else "  ·  setUp()");
    if (outcome.detail) |detail| {
        const reason = if (detail == .fault and detail.fault == .out_of_gas)
            "out of gas"
        else if (outcome.status == .unsupported and std.mem.eql(u8, detail.raw(), "TestFileReadDenied 0x60f9bb11"))
            "vm.readFile: file read denied"
        else if (outcome.status == .unsupported and std.mem.eql(u8, detail.raw(), "TestFileReadDenied 0x16ed7bc4"))
            "vm.readFileBinary: file read denied"
        else if (outcome.status == .unsupported and std.mem.eql(u8, detail.raw(), "TestFileReadDenied 0x70f55728"))
            "vm.readLine: file read denied"
        else if (outcome.status == .unsupported and std.mem.eql(u8, detail.raw(), "TestFileReadDenied 0x48c3241f"))
            "vm.closeFile: file read denied"
        else
            detail.raw();
        try writer.writeAll("  ·  ");
        const selector = if (outcome.status == .unsupported) std.mem.cutPrefix(u8, reason, "UnsupportedCheatcode ") else null;
        if (selector) |value| {
            try writer.print("unsupported cheatcode {f}", .{terminal.text(value)});
        } else try writer.print("{f}", .{terminal.text(reason)});
    }
    if (outcome.gas_used) |gas| {
        var digits: [20]u8 = undefined;
        const number = try std.mem.print(&digits, "{d}", .{gas});
        try writer.writeAll("  ·  ");
        for (number, 0..) |digit, i| {
            if (i != 0 and (number.len - i) % 3 == 0) try writer.writeByte(',');
            try writer.writeByte(digit);
        }
        try writer.writeAll(" gas");
    }
    if (outcome.fuzz) |fuzz| {
        try writer.print("\n        fuzz  {d} runs, {d} rejects, seed 0x{x}", .{ fuzz.runs, fuzz.rejects, fuzz.seed });
        if (fuzz.counterexample) |data| try writer.print("\n        counterexample {s}", .{data});
    }
    if (outcome.invariant) |stats| {
        try writer.print("\n        invariant  {d} runs, {d} calls, {d} reverts, seed 0x{x}", .{
            stats.runs, stats.calls, stats.reverts, stats.seed,
        });
        if (stats.timings) |t| try writer.print(
            "\n        timing (ns)  targets {d}, sequence state {d}, calldata {d}, handlers {d}, checks {d}",
            .{ t.target_discovery_ns, t.sequence_state_ns, t.calldata_ns, t.handler_ns, t.check_ns },
        );
        if (stats.counterexample) |steps| for (steps) |step| {
            try writer.print("\n        {s} -> {s} {s}", .{ step.sender, step.target, step.calldata });
        };
    }
    try writer.writeByte('\n');
}

fn writeRerun(term: std.Io.Terminal, allocator: std.mem.Allocator, options: Options, row: Row) !void {
    const writer = term.writer;
    try writer.writeAll("  ");
    try terminal.styled(term, .cyan, "Rerun", .{});
    try writer.writeAll("  ");
    if (!std.mem.eql(u8, options.foundry_profile, "default")) {
        try writer.writeAll("FOUNDRY_PROFILE=");
        try shellQuote(writer, options.foundry_profile);
        try writer.writeByte(' ');
    }
    try writer.writeAll("oksolc test --rerun ");
    const id = try allocator.print("{s}:{s}.{s}", .{ row.source, row.contract, row.signature });
    defer allocator.free(id);
    try shellQuote(writer, id);
    if (options.fuzz.seed != 0) try writer.print(" --fuzz-seed 0x{x}", .{options.fuzz.seed});
    for (options.rerun_args) |arg| {
        try writer.writeByte(' ');
        try shellQuote(writer, arg);
    }
    try writer.writeByte('\n');
    if (options.variables.len != 0) try writer.writeAll("  Include your original --test-env assignments when rerunning\n");
    if (options.rpc_access.explicit.len != 0) try writer.writeAll("  Repeat your --allow-fork-rpc options when rerunning\n");
}

fn shellQuote(writer: *std.Io.Writer, arg: []const u8) !void {
    if (arg.len != 0) plain: {
        for (arg) |c| {
            if (!std.ascii.isAlphanumeric(c) and std.mem.findScalar(u8, "-_./=", c) == null) break :plain;
        }
        return writer.writeAll(arg);
    }
    // ANSI-C quoting keeps paths containing control bytes copyable on one line.
    for (arg) |c| if (std.ascii.isControl(c)) {
        try writer.writeAll("$'");
        for (arg) |byte| switch (byte) {
            '\\', '\'' => try writer.print("\\{c}", .{byte}),
            0...31, 127 => try writer.print("\\{o:0>3}", .{byte}),
            else => try writer.writeByte(byte),
        };
        return writer.writeByte('\'');
    };
    try writer.writeByte('\'');
    var parts = std.mem.splitScalar(u8, arg, '\'');
    try writer.writeAll(parts.first());
    while (parts.next()) |part| {
        try writer.writeAll("'\\''");
        try writer.writeAll(part);
    }
    try writer.writeByte('\'');
}

fn selected(source: []const u8, name: []const u8, signature: []const u8, options: Options) bool {
    return CaseId.selected(options.rerun, source, name, signature) and TestSelection.matchesSignature(options.match_test, signature);
}

fn unsupported(signature: []const u8, options: Options) ?[]const u8 {
    if (abi.isInvariant(signature)) {
        if (options.invariant.runs == 0 or options.invariant.depth == 0) return "invariant execution is disabled";
        if (!std.mem.endsWith(u8, signature, "()")) return "invariant checks must have no arguments";
        return null;
    }
    if (std.mem.startsWith(u8, signature, "testFail")) return "use an explicit revert assertion inside the test";
    if (options.fuzz.runs == 0 and !std.mem.endsWith(u8, signature, "()")) return "parameterized tests require fuzzing";
    return null;
}

fn contractSelected(allocator: std.mem.Allocator, source: []const u8, name: []const u8, artifact: *const artifacts.Artifact, options: Options) !bool {
    if (artifact.evm.bytecode.object.len == 0) return false;
    return TestSelection.matchesContract(options.match_contract, allocator, source, name);
}

pub fn needsInvariantCatalog(allocator: std.mem.Allocator, compilation: *const Compilation, options: Options) !bool {
    if (options.invariant.runs == 0 or options.invariant.depth == 0) return false;
    for (compilation.errors) |message|
        if (message.isError()) return false;
    var sources = compilation.contracts.map.iterator();
    while (sources.next()) |source| {
        var contracts = source.value_ptr.map.iterator();
        while (contracts.next()) |contract| {
            if (!try contractSelected(allocator, source.key_ptr.*, contract.key_ptr.*, contract.value_ptr, options)) continue;
            if (suiteNeedsCatalog(source.key_ptr.*, contract.key_ptr.*, contract.value_ptr, options)) return true;
        }
    }
    return false;
}

fn suiteNeedsCatalog(source: []const u8, name: []const u8, artifact: *const artifacts.Artifact, options: Options) bool {
    for (artifact.evm.methodIdentifiers.map.keys()) |signature| {
        if (abi.isInvariant(signature) and selected(source, name, signature, options) and unsupported(signature, options) == null) return true;
    }
    return false;
}

const MethodSettings = struct {
    isolate: bool,
    allow_internal_expect_revert: bool,
    fuzz_runs: u32,
    limits: invariant.Options,

    fn suite(artifact: *const artifacts.Artifact, options: Options) MethodSettings {
        const notice = artifact.userdoc.notice;
        return .{
            .isolate = test_config.inlineBool(notice, options.foundry_profile, "isolate") orelse options.isolate,
            .allow_internal_expect_revert = test_config.inlineBool(notice, options.foundry_profile, "allow_internal_expect_revert") orelse options.allow_internal_expect_revert,
            .fuzz_runs = options.fuzz.runs,
            .limits = options.invariant,
        };
    }

    fn resolve(self: MethodSettings, artifact: *const artifacts.Artifact, signature: []const u8, profile: []const u8) !MethodSettings {
        const notice = artifact.userdoc.methods.map.get(signature);
        const config: test_config.Inline = .{
            .profile = profile,
            .contract = artifact.userdoc.notice,
            .method = if (notice) |doc| doc.notice else "",
        };
        var resolved = self;
        if (abi.isInvariant(signature)) {
            resolved.limits.runs = config.count("invariant.runs", self.limits.runs) catch return error.InvalidInvariantRuns;
            resolved.limits.depth = config.count("invariant.depth", self.limits.depth) catch return error.InvalidInvariantDepth;
            resolved.limits.fail_on_revert = config.boolean("invariant.fail_on_revert") orelse
                config.boolean("invariant.fail-on-revert") orelse self.limits.fail_on_revert;
        } else if (!std.mem.endsWith(u8, signature, "()")) {
            resolved.fuzz_runs = config.count("fuzz.runs", self.fuzz_runs) catch return error.InvalidFuzzRuns;
        }
        resolved.isolate = test_config.inlineBool(config.method, profile, "isolate") orelse self.isolate;
        resolved.allow_internal_expect_revert = test_config.inlineBool(config.method, profile, "allow_internal_expect_revert") orelse self.allow_internal_expect_revert;
        return resolved;
    }
};

const Predicate = struct {
    index: usize,
    selector: [4]u8,
    random: std.Random.DefaultPrng,
    outcome: Outcome = .{ .status = .passed },

    fn init(index: usize, selector: [4]u8, seed: u64) Predicate {
        return .{ .index = index, .selector = selector, .random = .init(seed ^ 0x7072656469636174) };
    }
};

const SharedCampaign = struct {
    predicates: []Predicate,
    seed: u64,
};

/// Keep the original campaign seed on exact and failed-test replays. Only
/// selected predicates execute, even when the first one is filtered out.
fn sharedCampaign(
    allocator: std.mem.Allocator,
    source: []const u8,
    name: []const u8,
    artifact: *const artifacts.Artifact,
    options: Options,
) !?SharedCampaign {
    if (options.invariant.runs == 0 or options.invariant.depth == 0) return null;
    const methods = &artifact.evm.methodIdentifiers.map;
    const suite = MethodSettings.suite(artifact, options);
    var shared: ?MethodSettings = null;
    var predicates: std.ArrayList(Predicate) = .empty;
    defer predicates.deinit(allocator);
    var seed: ?u64 = null;
    for (methods.keys(), methods.values(), 0..) |signature, method, index| {
        if (!abi.isInvariant(signature) or !std.mem.endsWith(u8, signature, "()")) continue;
        const entry = abi.method(artifact.abi, signature) orelse continue;
        // A maximization target has its own search objective.
        if (entry.outputs.len == 1 and std.mem.eql(u8, entry.outputs[0].type, "int256")) continue;
        const settings = suite.resolve(artifact, signature, options.foundry_profile) catch continue;
        if (settings.limits.runs == 0 or settings.limits.depth == 0) continue;
        const stream = abi.streamSeed(options.fuzz.seed, source, name, signature);
        if (seed == null) seed = stream;
        if (!TestSelection.matchesSignature(options.match_test, signature)) continue;
        if (shared) |first| {
            if (!std.meta.eql(first, settings)) return null;
        } else shared = settings;
        if (!CaseId.selected(options.rerun, source, name, signature)) continue;
        try predicates.append(allocator, .init(index, try abi.selectorBytes(method), stream));
    }
    if (predicates.items.len == 0) return null;
    return .{ .predicates = try predicates.toOwnedSlice(allocator), .seed = seed.? };
}

const SuiteTask = struct {
    source: []const u8,
    name: []const u8,
    artifact: *const artifacts.Artifact,
    first: usize,
    end: usize,
    invariant: bool = false,
    shared: ?SharedCampaign = null,
    rows: std.ArrayList(Row) = .empty,
    timing: Timing = .{},
    failure: ?anyerror = null,
    early_result: ?*const ?Overlap.CompletedSuite = null,
};

fn planSuites(allocator: std.mem.Allocator, compilation: *const artifacts.Compilation, options: Options, parallel: bool) ![]SuiteTask {
    var tasks: std.ArrayList(SuiteTask) = .empty;
    errdefer tasks.deinit(allocator);
    var sources = compilation.contracts.map.iterator();
    while (sources.next()) |source| {
        var contracts = source.value_ptr.map.iterator();
        while (contracts.next()) |contract| {
            const artifact = contract.value_ptr;
            if (!CaseId.selected(options.rerun, source.key_ptr.*, contract.key_ptr.*, null)) continue;
            if (!try contractSelected(allocator, source.key_ptr.*, contract.key_ptr.*, artifact, options)) continue;
            const methods = artifact.evm.methodIdentifiers.map.keys();
            var offset: usize = 0;
            if (try sharedCampaign(allocator, source.key_ptr.*, contract.key_ptr.*, artifact, options)) |campaign| {
                offset = if (parallel) campaign.predicates[campaign.predicates.len - 1].index + 1 else methods.len;
                try tasks.append(allocator, .{
                    .source = source.key_ptr.*,
                    .name = contract.key_ptr.*,
                    .artifact = artifact,
                    .first = 0,
                    .end = offset,
                    .invariant = true,
                    .shared = campaign,
                });
            }
            var first: ?usize = null;
            for (methods[offset..], offset..) |signature, index| {
                if (!selected(source.key_ptr.*, contract.key_ptr.*, signature, options)) continue;
                if (parallel and abi.isInvariant(signature) and unsupported(signature, options) == null) {
                    if (first) |start| try tasks.append(allocator, .{
                        .source = source.key_ptr.*,
                        .name = contract.key_ptr.*,
                        .artifact = artifact,
                        .first = start,
                        .end = index,
                    });
                    try tasks.append(allocator, .{
                        .source = source.key_ptr.*,
                        .name = contract.key_ptr.*,
                        .artifact = artifact,
                        .first = index,
                        .end = index + 1,
                        .invariant = true,
                    });
                    first = null;
                } else if (first == null) {
                    first = index;
                }
            }
            if (first) |start| try tasks.append(allocator, .{
                .source = source.key_ptr.*,
                .name = contract.key_ptr.*,
                .artifact = artifact,
                .first = start,
                .end = methods.len,
            });
        }
    }
    return tasks.items;
}

const TestWorker = struct {
    host: Host,
    executor: evm.Executor,

    fn init(self: *TestWorker, process: std.process.Init, options: Options, lease: ?*const resources.WorkerLease) void {
        const config = options.runtime.config();
        self.host = .{
            .io = process.io,
            .rpc_endpoints = options.rpc_endpoints,
            .forks = .{ .ethereum_fork = options.runtime.fork, .state_access = options.fork_state_access, .rpc_access = options.rpc_access },
            .allocator = process.gpa,
            .fixture = .{ .environment = evm.TestHost.Environment.init(config) },
            .json_fixtures = .{ .arena = .init(process.gpa) },
            .code_size_limit = options.code_size_limit,
            .max_generated_output_bytes = config.max_memory,
            .allow_internal_expect_revert = options.allow_internal_expect_revert,
            .variables = options.variables,
            .log_io = if (options.show_logs) process.io else null,
            .services = options.services,
            .resource_lease = lease,
        };
        self.executor = evm.Executor.initWithTestHost(process.gpa, config, self.host.interface());
    }

    fn deinit(self: *TestWorker) void {
        self.executor.deinit();
        self.host.deinit();
    }
};

const SuiteQueue = struct {
    init: std.process.Init,
    results: std.mem.Allocator,
    options: Options,
    catalog: artifacts.Catalog,
    order: []*SuiteTask,
    adaptive: ?solidity.standard_json.AdaptiveQueue = null,
    next: std.atomic.Value(usize) = .init(0),

    fn runWorker(self: *SuiteQueue) void {
        self.work(null, true);
    }

    fn work(self: *SuiteQueue, shared_slot: ?*std.Io.Semaphore, background: bool) void {
        var worker: TestWorker = undefined;
        worker.init(self.init, self.options, null);
        defer worker.deinit();
        while (true) {
            if (shared_slot) |slot| slot.waitUncancelable(self.init.io);
            defer if (shared_slot) |slot| slot.post(self.init.io);
            const index = if (self.adaptive) |*queue|
                queue.claim(background, runWorker, .{self}) orelse return
            else
                self.next.fetchAdd(1, .monotonic);
            if (index >= self.order.len) return;
            const task = self.order[index];
            if (self.options.progress) |progress| progress.workerStart();
            defer if (self.options.progress) |progress| progress.workerStop();
            runSuite(self.init, self.results, self.options, &worker.executor, &worker.host, self.catalog, task) catch |err| {
                task.failure = err;
            };
        }
    }
};

/// Reserve one execution slot during compilation and use a second thread to
/// keep it busy if the first suite parks on a project resource. Extra ready
/// artifacts fall back to normal scheduling when the bounded queue fills.
pub const Overlap = struct {
    init: std.process.Init,
    options: Options,
    arena: std.heap.ArenaAllocator,
    buffer: [4][]u8 = undefined,
    queue: std.Io.Queue([]u8) = undefined,
    pending: std.atomic.Value(usize) = .init(0),
    closing: std.atomic.Value(bool) = .init(false),
    readiness: resources.Readiness = .{},
    slot: std.Io.Semaphore = .{ .permits = 1 },
    workers: std.Io.Group = .init,
    running: bool = false,
    started_at: ?std.Io.Timestamp = null,
    early_cases: usize = 0,
    execution_error: ?anyerror = null,
    // Closing freezes the set of admitted suites. The execution slot protects
    // result writes, and the final report reads those values after the join.
    admissions: std.Io.Mutex = .init,
    admitted: std.StringHashMapUnmanaged(?CompletedSuite) = .empty,

    const CompletedSuite = struct { rows: std.ArrayList(Row), timing: Timing };
    const SuiteInput = struct { source: []const u8, name: []const u8, artifact: artifacts.Artifact };

    pub fn start(self: *Overlap) ?solidity.standard_json.NativeTestArtifactSink {
        self.queue = .init(&self.buffer);
        const io = self.init.io;
        self.workers.concurrent(io, work, .{self}) catch return null;
        self.running = true;
        self.workers.concurrent(io, work, .{self}) catch |err| switch (err) {
            error.ConcurrencyUnavailable => {}, // One thread can still run eligible suites.
        };
        return .{ .context = self, .ready = receive };
    }

    pub fn deinit(self: *Overlap) void {
        self.cancelAndJoin();
        self.arena.deinit();
    }

    fn cancelAndJoin(self: *Overlap) void {
        if (!self.running) return;
        self.readiness.failed.store(true, .release);
        self.close(false);
        self.workers.cancel(self.init.io);
        self.running = false;
        self.drain();
    }

    fn close(self: *Overlap, success: bool) void {
        self.admissions.lockUncancelable(self.init.io);
        defer self.admissions.unlock(self.init.io);
        if (self.closing.swap(true, .acq_rel)) return;
        self.queue.close(self.init.io);
        self.readiness.signal(self.init.io, success);
    }

    fn join(self: *Overlap) !void {
        if (!self.running) return;
        try self.workers.await(self.init.io);
        self.running = false;
        self.drain();
    }

    fn drain(self: *Overlap) void {
        while (self.queue.getOneUncancelable(self.init.io)) |bytes| {
            self.init.gpa.free(bytes);
        } else |err| switch (err) {
            error.Closed => {},
        }
    }

    fn receive(context: *anyopaque, input: solidity.standard_json.NativeTestArtifact) void {
        const self: *Overlap = @ptrCast(@alignCast(context));
        if (!CaseId.selected(self.options.rerun, input.source, input.name, null)) return;
        var accepted = false;
        const pending = self.pending.fetchAdd(1, .monotonic);
        defer if (!accepted) {
            _ = self.pending.fetchSub(1, .monotonic);
        };
        if (pending >= self.buffer.len) return;
        const bytes = std.json.Stringify.valueAlloc(self.init.gpa, .{
            .source = input.source,
            .name = input.name,
            .artifact = .{
                .abi = input.abi,
                .userdoc = input.userdoc,
                .evm = .{ .methodIdentifiers = input.method_identifiers, .bytecode = input.bytecode },
            },
        }, .{}) catch |err| switch (err) {
            error.OutOfMemory => return, // The full compiler response can still schedule the suite.
        };
        defer if (!accepted) self.init.gpa.free(bytes);
        accepted = (self.queue.putUncancelable(self.init.io, &.{bytes}, 0) catch |err| switch (err) {
            error.Closed => 0,
        }) != 0;
    }

    fn work(self: *Overlap) void {
        var lease: resources.WorkerLease = .{
            .io = self.init.io,
            .readiness = &self.readiness,
            .slots = &self.slot,
            .progress = null,
        };
        var worker: TestWorker = undefined;
        worker.init(self.init, self.options, &lease);
        defer worker.deinit();
        while (self.queue.getOneUncancelable(self.init.io)) |bytes| {
            defer self.init.gpa.free(bytes);
            _ = self.pending.fetchSub(1, .monotonic);
            if (self.closing.load(.acquire)) return;
            // The lease protects the result arena as well as charging CPU work.
            lease.acquire();
            defer lease.release();
            if (self.closing.load(.acquire)) return;
            self.runReady(&worker, &lease, bytes) catch |err| {
                // Once a suite starts reporting cases, a retry would double count them.
                if (err != error.TestCompilationFailed) self.execution_error = err;
                return;
            };
        } else |err| switch (err) {
            error.Closed => {},
        }
    }

    fn runReady(self: *Overlap, worker: *TestWorker, lease: *resources.WorkerLease, bytes: []const u8) !void {
        var parsed = try std.json.parseFromSlice(SuiteInput, self.init.gpa, bytes, .{ .ignore_unknown_fields = true });
        defer parsed.deinit();
        const methods = &parsed.value.artifact.evm.methodIdentifiers.map;
        // The final Standard JSON response sorts object keys. Match that order
        // before running the suite and carrying its rows into the final plan.
        const SignatureOrder = struct {
            keys: []const []const u8,

            pub fn lessThan(order: @This(), a: usize, b: usize) bool {
                return std.mem.lessThan(u8, order.keys[a], order.keys[b]);
            }
        };
        methods.sortUnstable(SignatureOrder{ .keys = methods.keys() });
        const input = &parsed.value;
        // Keep each suite's setup and campaign scheduling identical to a full run.
        if (suiteNeedsCatalog(input.source, input.name, &input.artifact, self.options)) return;
        const results = self.arena.allocator();
        const key = try results.print("{s}:{s}", .{ input.source, input.name });
        const first = admitted: {
            self.admissions.lockUncancelable(self.init.io);
            defer self.admissions.unlock(self.init.io);
            if (self.closing.load(.acquire)) return;
            try self.admitted.putNoClobber(results, key, null);
            const first = self.started_at == null;
            if (first) self.started_at = std.Io.Clock.awake.now(self.init.io);
            break :admitted first;
        };
        if (first) if (self.options.progress) |progress| try progress.planEarlyTest();
        lease.progress = self.options.progress;
        if (lease.progress) |progress| progress.workerStart();
        defer {
            if (lease.progress) |progress| progress.workerStop();
            lease.progress = null;
        }
        var task: SuiteTask = .{
            .source = input.source,
            .name = input.name,
            .artifact = &input.artifact,
            .first = 0,
            .end = methods.count(),
        };
        var options = self.options;
        options.overlap = self;
        try runSuite(self.init, results, options, &worker.executor, &worker.host, .{}, &task);
        try lease.check();
        const source = try results.dupe(u8, task.source);
        const name = try results.dupe(u8, task.name);
        for (task.rows.items) |*row| {
            row.source = source;
            row.contract = name;
            row.signature = try results.dupe(u8, row.signature);
        }
        self.admitted.getPtr(key).?.* = .{ .rows = task.rows, .timing = task.timing };
    }
};

fn runSuites(
    init: std.process.Init,
    results: std.mem.Allocator,
    options: Options,
    compilation: *const artifacts.Compilation,
    catalog: artifacts.Catalog,
    rows: *std.ArrayList(Row),
    timing: *Timing,
) !void {
    // Keep console output ordered. Independent campaigns and the rest of
    // the suite can otherwise run on different workers.
    const parallel = options.test_jobs > 1 and !options.show_logs;
    const tasks = try planSuites(results, compilation, options, parallel);

    const order = try results.alloc(*SuiteTask, tasks.len);
    var count: usize = 0;
    if (options.overlap) |overlap| if (overlap.admitted.count() != 0) {
        for (tasks) |*task| {
            const key = try results.print("{s}:{s}", .{ task.source, task.name });
            defer results.free(key);
            task.early_result = overlap.admitted.getPtr(key);
        }
    };
    // Start the longer invariant campaigns early. Results retain discovery order.
    for ([_]bool{ true, false }) |is_invariant| for (tasks) |*task| {
        if (task.early_result == null and task.invariant == is_invariant) {
            order[count] = task;
            count += 1;
        }
    };
    const workers = if (parallel) @min(options.test_jobs, count) else @min(1, count);
    const early: usize = @intFromBool(options.overlap != null and options.overlap.?.admitted.count() != 0);
    if (options.progress) |progress| {
        var tests: usize = 0;
        for (tasks) |task| for (task.artifact.evm.methodIdentifiers.map.keys()[task.first..task.end]) |signature| {
            if (selected(task.source, task.name, signature, options)) tests += 1;
        };
        try progress.planTests(tests, @min(options.test_jobs, workers + early));
    }
    var shared_results = SynchronizedAllocator.init(results);
    var queue: SuiteQueue = .{
        .init = init,
        .results = if (workers > 1) shared_results.allocator() else results,
        .options = options,
        .catalog = catalog,
        .order = order[0..count],
    };
    // In adaptive mode the live budget may shrink below the configured
    // ceiling. The caller shares its slot with any remaining early work.
    const share = workers == options.test_jobs or options.worker_limit != null;
    const shared_slot = if (early != 0 and share) &options.overlap.?.slot else null;
    if (workers > 1) {
        var backend = std.Io.Threaded.init(std.heap.smp_allocator, .{ .async_limit = .limited(workers - 1) });
        defer backend.deinit();
        const io = backend.io();
        var group: std.Io.Group = .init;
        defer group.cancel(io);
        if (options.worker_limit) |limit| {
            queue.adaptive = .{ .io = io, .group = &group, .limit = limit };
            queue.adaptive.?.limit.ceiling = @min(limit.ceiling, workers);
            queue.adaptive.?.publish(count, SuiteQueue.runWorker, .{&queue});
        } else {
            for (1..workers) |_| group.async(io, SuiteQueue.runWorker, .{&queue});
        }
        queue.work(shared_slot, false);
        try group.await(io);
    } else if (workers != 0) queue.work(shared_slot, false);
    if (options.overlap) |overlap| {
        try overlap.join();
        if (overlap.execution_error) |err| return err;
    }
    for (tasks) |*task| {
        if (task.early_result) |entry| {
            const result = entry.* orelse return error.MissingEarlyTestResult;
            task.rows = result.rows;
            task.timing = result.timing;
        }
        if (task.failure) |err| return err;
        try rows.appendSlice(results, task.rows.items);
        timing.suite_preparation_ns += task.timing.suite_preparation_ns;
        timing.test_execution_ns += task.timing.test_execution_ns;
    }
}

fn runSuite(
    init: std.process.Init,
    results: std.mem.Allocator,
    defaults: Options,
    executor: *evm.Executor,
    host: *Host,
    catalog: artifacts.Catalog,
    task: *SuiteTask,
) !void {
    const artifact = task.artifact;
    const source = task.source;
    const name = task.name;
    const selectors = &artifact.evm.methodIdentifiers.map;
    const initial_context = host.checkpoint();
    defer host.restore(initial_context);
    const suite = MethodSettings.suite(artifact, defaults);
    executor.test_host.?.isolate = suite.isolate;
    host.allow_internal_expect_revert = suite.allow_internal_expect_revert;
    host.legacy_assertions = defaults.legacy_assertions and selectors.contains("failed()");
    host.random = .init(abi.streamSeed(defaults.fuzz.seed, source, name, "setUp()"));
    // Avoid deployment when this suite contains only filtered or unsupported tests.
    var baseline: TestWorld = .{ .state = evm.World.init(init.gpa) };
    defer baseline.deinit();
    var prepared: ?Prepared = null;
    var remaining: []Predicate = if (task.shared) |shared| shared.predicates else &.{};
    for (selectors.keys()[task.first..task.end], selectors.values()[task.first..task.end], task.first..) |signature, method, index| {
        if (!selected(source, name, signature, defaults)) continue;
        if (host.resource_lease) |lease| try lease.check();
        var options = defaults;
        const outcome: Outcome = outcome: {
            const settings = suite.resolve(artifact, signature, options.foundry_profile) catch |err| break :outcome .{
                .status = .failed,
                .detail = .{ .message = switch (err) {
                    error.InvalidInvariantRuns => "invalid inline invariant.runs",
                    error.InvalidInvariantDepth => "invalid inline invariant.depth",
                    error.InvalidFuzzRuns => "invalid inline fuzz.runs",
                } },
            };
            options.invariant = settings.limits;
            options.fuzz.runs = settings.fuzz_runs;
            if (unsupported(signature, options)) |detail|
                break :outcome .{ .status = .unsupported, .detail = .{ .message = detail } };
            if (prepared == null) {
                const start = std.Io.Clock.awake.now(init.io);
                prepared = try prepare(results, init.gpa, options.runtime, executor, host, &baseline, artifact);
                task.timing.suite_preparation_ns += elapsed(init.io, start);
            }
            const destination = switch (prepared.?) {
                .ready => |address| address,
                .failed => |failure| break :outcome failure,
            };
            const shared = remaining.len != 0 and remaining[0].index == index;
            if (shared) {
                const predicate = &remaining[0];
                remaining = remaining[1..];
                // Execute the shared campaign once. Emit its other rows in
                // normal signature order, including interleaved solo tests.
                if (predicate != &task.shared.?.predicates[0]) break :outcome predicate.outcome;
            }
            const start = std.Io.Clock.awake.now(init.io);
            const selector = try abi.selectorBytes(method);
            const seed = if (shared) task.shared.?.seed else abi.streamSeed(options.fuzz.seed, source, name, signature);
            host.allow_internal_expect_revert = settings.allow_internal_expect_revert;
            executor.test_host.?.isolate = settings.isolate;
            // Keep the host's random stream separate from generated calldata.
            host.random = .init(seed ^ 0x6f6b65766d746573);
            const observed: Outcome = if (abi.isInvariant(signature)) stateful: {
                const campaign: std.Progress.Node = if (options.progress) |progress| progress.campaign(name, signature, options.invariant.runs) else .none;
                defer campaign.end();
                var single = [_]Predicate{.init(index, selector, seed)};
                const checks = if (shared) task.shared.?.predicates else &single;
                const campaign_failure = switch (options.profile_invariants) {
                    inline else => |profiled| try runInvariant(profiled, results, init.io, options, executor, host, catalog, &baseline, destination, artifact, checks, seed, campaign),
                };
                if (campaign_failure) |failure| for (checks) |*check| {
                    if (check.outcome.status == .passed) check.outcome = failure;
                };
                break :stateful checks[0].outcome;
            } else if (std.mem.endsWith(u8, signature, "()")) single: {
                host.reset();
                break :single try evaluate(results, host, invoke(executor, host, &baseline, options.runtime, sender, destination, &selector, .discard), .call);
            } else fuzz: {
                const entry = abi.method(artifact.abi, signature) orelse break :fuzz Outcome{
                    .status = .host_error,
                    .detail = .{ .message = "test method is missing from the ABI" },
                };
                const campaign: std.Progress.Node = if (options.progress) |progress| progress.campaign(name, signature, options.fuzz.runs) else .none;
                defer campaign.end();
                break :fuzz try runFuzz(init.gpa, results, options, executor, host, &baseline, destination, selector, entry.inputs, seed, campaign);
            };
            task.timing.test_execution_ns += elapsed(init.io, start);
            break :outcome observed;
        };
        try task.rows.append(results, .{ .source = source, .contract = name, .signature = signature, .outcome = outcome });
        if (host.resource_lease) |lease| {
            try lease.check();
            if (!lease.readiness.ready.isSet()) options.overlap.?.early_cases += 1;
        }
        if (options.progress) |progress| reportResult(progress, outcome.status);
    }
}

fn reportResult(progress: *Progress, status: Status) void {
    progress.result(switch (status) {
        .passed => .passed,
        .skipped => .skipped,
        else => .failed,
    });
}

fn runFuzz(
    allocator: std.mem.Allocator,
    results: std.mem.Allocator,
    options: Options,
    executor: *evm.Executor,
    host: *Host,
    baseline: *TestWorld,
    destination: u160,
    selector: [4]u8,
    inputs: []const abi.Parameter,
    seed: u64,
    campaign: std.Progress.Node,
) !Outcome {
    var shape_arena = std.heap.ArenaAllocator.init(allocator);
    defer shape_arena.deinit();
    const plan = abi.Plan.init(shape_arena.allocator(), inputs) catch |err| {
        if (err == error.OutOfMemory) return err;
        return .{ .status = .unsupported, .detail = .{ .message = @errorName(err) } };
    };
    var trial_arena = std.heap.ArenaAllocator.init(allocator);
    defer trial_arena.deinit();
    var rng = std.Random.DefaultPrng.init(seed);
    var stats: FuzzStats = .{ .seed = options.fuzz.seed };
    var consecutive_rejects: u32 = 0;
    var last: Outcome = .{ .status = .passed };
    while (stats.runs < options.fuzz.runs) {
        if (host.resource_lease) |lease| try lease.check();
        _ = trial_arena.reset(.retain_capacity);
        const data = try plan.calldata(trial_arena.allocator(), selector, rng.random(), .{
            .index = @as(u64, stats.runs) + stats.rejects,
            .consecutive_rejects = consecutive_rejects,
        });
        host.reset();
        const result = invoke(executor, host, baseline, options.runtime, sender, destination, data, .discard);
        const execution = result catch |err| {
            if (err == error.AssumptionRejected and host.assertion_failure == null) {
                stats.rejects += 1;
                consecutive_rejects += 1;
                if (stats.rejects <= options.fuzz.max_rejects) continue;
                return .{ .status = .failed, .detail = .{ .message = "fuzz assumption rejection limit exceeded" }, .fuzz = stats };
            }
            var failure = try hostFailure(results, host, err, .call);
            if (failure.status == .failed) stats.counterexample = try abi.hexData(results, data);
            failure.fuzz = stats;
            return failure;
        };
        consecutive_rejects = 0;
        last = try observation(results, host, execution, .call);
        if (last.status != .passed) {
            stats.counterexample = try abi.hexData(results, data);
            break;
        }
        stats.runs += 1;
        campaign.completeOne();
    }
    last.fuzz = stats;
    return last;
}

const InvariantCall = struct { sender: u160, target: u160, data: []const u8 };

/// Every live predicate sees the same post-handler state. Predicate writes
/// are discarded and their cheatcode random streams cannot change the next
/// action or a sibling's result when a failing test is replayed on its own.
fn checkPredicates(
    results: std.mem.Allocator,
    executor: *evm.Executor,
    host: *Host,
    world: *TestWorld,
    runtime: Runtime,
    destination: u160,
    checks: []Predicate,
    stats: InvariantStats,
    calls: []const InvariantCall,
) !bool {
    const handler_random = host.random;
    defer host.random = handler_random;
    var active = false;
    var failure_stats = stats;
    for (checks) |*check| {
        if (check.outcome.status != .passed) continue;
        host.reset();
        host.random = check.random;
        const observed = try evaluate(results, host, invoke(executor, host, world, runtime, sender, destination, &check.selector, .discard), .call);
        check.random = host.random;
        if (observed.status == .passed) {
            check.outcome = observed;
            active = true;
        } else if (observed.status == .failed) {
            // Predicates failing at the same step share one immutable trace.
            check.outcome = try invariantFailure(results, observed, failure_stats, calls);
            failure_stats = check.outcome.invariant.?;
        } else {
            check.outcome = observed;
            check.outcome.invariant = stats;
        }
    }
    return active;
}

/// Predicate outcomes are recorded independently. A returned failure
/// belongs to the fixture, handler or hook and affects all live checks.
fn runInvariant(
    comptime profiled: bool,
    results: std.mem.Allocator,
    io: std.Io,
    options: Options,
    executor: *evm.Executor,
    host: *Host,
    catalog: artifacts.Catalog,
    baseline: *TestWorld,
    destination: u160,
    artifact: *const artifacts.Artifact,
    checks: []Predicate,
    seed: u64,
    progress_node: std.Progress.Node,
) !?Outcome {
    var plan_arena = std.heap.ArenaAllocator.init(host.allocator);
    defer plan_arena.deinit();
    const scratch = plan_arena.allocator();
    const profile: ?*InvariantTiming = if (profiled) try results.create(InvariantTiming) else null;
    if (profile) |timings| timings.* = .{};
    var stats: InvariantStats = .{ .seed = options.fuzz.seed, .timings = profile };
    const methods = &artifact.evm.methodIdentifiers.map;
    const campaign = discovery: {
        const probe = InvariantTiming.Probe.begin(io, profile, "target_discovery_ns");
        defer probe.end();
        var filters: invariant.Filters = .{};
        inline for (std.enums.values(invariant.Getter)) |getter| {
            if (methods.get(getter.signature())) |method| {
                const data = try abi.selectorBytes(method);
                host.reset();
                const result = invoke(executor, host, baseline, options.runtime, sender, destination, &data, .discard) catch |err|
                    return try hostFailure(results, host, err, .setup);
                const checked = try observation(results, host, result, .setup);
                if (checked.status != .passed) return checked;
                filters.read(scratch, getter, result.output) catch |err| return try hostFailure(results, host, err, .setup);
            }
        }
        break :discovery filters.plan(scratch, &baseline.state, catalog, destination) catch |err| {
            if (err == error.OutOfMemory) return err;
            return .{ .status = .unsupported, .phase = .setup, .detail = .{ .message = @errorName(err) }, .invariant = stats };
        };
    };
    const after = if (methods.get("afterInvariant()")) |method| try abi.selectorBytes(method) else null;
    {
        const probe = InvariantTiming.Probe.begin(io, profile, "check_ns");
        defer probe.end();
        if (!try checkPredicates(results, executor, host, baseline, options.runtime, destination, checks, stats, &.{}))
            return null;
    }

    var sequence_arena = std.heap.ArenaAllocator.init(host.allocator);
    defer sequence_arena.deinit();
    var sequence: std.ArrayList(InvariantCall) = .empty;
    defer sequence.deinit(host.allocator);
    var rng = std.Random.DefaultPrng.init(seed);
    const random = rng.random();
    while (stats.runs < options.invariant.runs) : (stats.runs += 1) {
        var world: TestWorld = new_sequence: {
            const probe = InvariantTiming.Probe.begin(io, profile, "sequence_state_ns");
            defer probe.end();
            sequence.clearRetainingCapacity();
            _ = sequence_arena.reset(.retain_capacity);
            const state = if (options.invariant.runs > 1)
                try baseline.state.cloneBorrowingCode(host.allocator)
            else
                try baseline.state.clone(host.allocator);
            break :new_sequence .{ .state = state };
        };
        const sequence_allocator = sequence_arena.allocator();
        const sequence_context = host.checkpoint();
        defer {
            const probe = InvariantTiming.Probe.begin(io, profile, "sequence_state_ns");
            defer probe.end();
            host.restore(sequence_context);
            world.deinit();
        }
        var depth: u32 = 0;
        while (depth < options.invariant.depth) {
            const call: InvariantCall = calldata: {
                const probe = InvariantTiming.Probe.begin(io, profile, "calldata_ns");
                defer probe.end();
                const action = campaign.actions[random.uintLessThan(usize, campaign.actions.len)];
                break :calldata .{
                    .target = action.target,
                    .sender = campaign.sender(random),
                    .data = try action.inputs.calldata(sequence_allocator, action.selector, random, .{ .index = @as(u64, stats.calls) + stats.rejects }),
                };
            };
            {
                const probe = InvariantTiming.Probe.begin(io, profile, "handler_ns");
                defer probe.end();
                host.reset();
                const execution = invoke(executor, host, &world, options.runtime, call.sender, call.target, call.data, .save) catch |err| {
                    if (err == error.AssumptionRejected and host.assertion_failure == null) {
                        stats.rejects += 1;
                        sequence_allocator.free(call.data);
                        if (stats.rejects <= options.fuzz.max_rejects) continue;
                        return try invariantFailure(results, .{
                            .status = .failed,
                            .detail = .{ .message = "invariant assumption rejection limit exceeded" },
                        }, stats, sequence.items);
                    }
                    try sequence.append(host.allocator, call);
                    return try invariantFailure(results, try hostFailure(results, host, err, .call), stats, sequence.items);
                };
                stats.calls += 1;
                try sequence.append(host.allocator, call);
                depth += 1;
                // Root reverts bypass afterCall. Resolve an outstanding
                // expectation before treating a handler revert as ordinary.
                const reverted = execution.status != .success;
                if (reverted and !options.invariant.fail_on_revert and
                    host.assertion_failure == null and host.expected_revert == null)
                {
                    stats.reverts += 1;
                } else {
                    const checked = try observation(results, host, execution, .call);
                    if (checked.status != .passed) {
                        if (reverted) stats.reverts += 1;
                        return try invariantFailure(results, checked, stats, sequence.items);
                    }
                }
            }
            {
                const probe = InvariantTiming.Probe.begin(io, profile, "check_ns");
                defer probe.end();
                if (!try checkPredicates(results, executor, host, &world, options.runtime, destination, checks, stats, sequence.items))
                    return null;
            }
        }
        if (after) |check| {
            const probe = InvariantTiming.Probe.begin(io, profile, "check_ns");
            defer probe.end();
            host.reset();
            const checked = try evaluate(results, host, invoke(executor, host, &world, options.runtime, sender, destination, &check, .discard), .call);
            if (checked.status != .passed) return try invariantFailure(results, checked, stats, sequence.items);
        }
        progress_node.completeOne();
    }
    for (checks) |*check| {
        if (check.outcome.status == .passed) check.outcome.invariant = stats;
    }
    return null;
}

fn invariantFailure(allocator: std.mem.Allocator, observed: Outcome, stats: InvariantStats, calls: []const InvariantCall) !Outcome {
    var result = observed;
    result.invariant = stats;
    if (result.status == .failed and stats.counterexample == null) {
        const trace = try allocator.alloc(InvariantStep, calls.len);
        for (calls, trace) |call, *step| {
            step.* = .{
                .sender = try allocator.print("0x{x:0>40}", .{call.sender}),
                .target = try allocator.print("0x{x:0>40}", .{call.target}),
                .calldata = try abi.hexData(allocator, call.data),
            };
        }
        result.invariant.?.counterexample = trace;
    }
    return result;
}

const Prepared = union(enum) { ready: u160, failed: Outcome };

/// Own the world and its reusable journal together. Each message starts an
/// independent transaction, while allocations survive until the world ends.
/// Keep this value at a stable address from begin() through deinit(): the
/// transaction borrows state.
const TestWorld = struct {
    state: evm.World,
    transaction: ?evm.Transaction = null,

    fn begin(self: *TestWorld, options: evm.transaction.Options) !*evm.Transaction {
        if (self.transaction) |*tx| {
            try tx.restart(options);
            return tx;
        }
        self.transaction = try evm.Transaction.init(&self.state, options);
        return &self.transaction.?;
    }

    fn deinit(self: *TestWorld) void {
        if (self.transaction) |*tx| tx.deinit();
        self.state.deinit();
    }
};

fn prepare(
    results: std.mem.Allocator,
    allocator: std.mem.Allocator,
    runtime: Runtime,
    executor: *evm.Executor,
    host: *Host,
    baseline: *TestWorld,
    artifact: *const artifacts.Artifact,
) !Prepared {
    for (artifact.abi) |entry| {
        if (std.mem.eql(u8, entry.type, "constructor") and entry.inputs.len != 0)
            return .{ .failed = .{ .status = .unsupported, .phase = .deploy, .detail = .{ .message = "constructor requires arguments" } } };
    }
    const code = artifact.evm.bytecode;
    if (code.linkReferences.map.count() != 0)
        return .{ .failed = .{ .status = .unsupported, .phase = .deploy, .detail = .{ .message = "creation bytecode has unresolved libraries" } } };
    const initcode = try allocator.alloc(u8, code.object.len / 2);
    defer allocator.free(initcode);
    _ = std.fmt.hexToBytes(initcode, code.object) catch return .{
        .failed = .{ .status = .host_error, .phase = .deploy, .detail = .{ .message = "invalid creation bytecode" } },
    };
    try baseline.state.setBalance(sender, 1_000_000_000_000_000_000_000_000);
    // Forge starts test deployment at nonce one for DappTools compatibility.
    const deployer_nonce = 1;
    try baseline.state.setNonce(sender, deployer_nonce);
    const address = evm.address.create(sender, deployer_nonce);
    host.forks.suite = address;
    try baseline.state.setBalance(address, fixture_balance);
    try Host.seed(&baseline.state);
    host.reset();
    const deployment = deploy(executor, host, baseline, runtime, initcode) catch |err| {
        return .{ .failed = try hostFailure(results, host, err, .deploy) };
    };
    const outcome = try observation(results, host, deployment.execution, .deploy);
    if (outcome.status != .passed) return .{ .failed = outcome };
    if (artifact.evm.methodIdentifiers.map.get("setUp()")) |setup| {
        host.reset();
        const selector = try abi.selectorBytes(setup);
        const setup_outcome = try evaluate(results, host, invoke(executor, host, baseline, runtime, sender, deployment.address, &selector, .save), .setup);
        if (setup_outcome.status != .passed) return .{ .failed = setup_outcome };
    }
    return .{ .ready = deployment.address };
}

fn deploy(executor: *evm.Executor, host: *Host, world: *TestWorld, runtime: Runtime, code: []const u8) !evm.DeploymentResult {
    host.forks.invocation += 1;
    const mark = host.checkpoint();
    const rules = mark.context.environment.rules orelse evm.profile.Rules{ .fork = runtime.fork };
    var keep_context = false;
    defer if (!keep_context) host.restore(mark);
    defer host.forks.finishInvocation(host.allocator);
    const tx = try world.begin(.{
        .sender = sender,
        .recipient = null,
        .warmth = .test_harness,
        .fork = rules.fork,
        .profile = rules.profile,
        .coinbase = @truncate(mark.context.environment.coinbase),
    });
    defer tx.abort();
    host.expected_events.transaction_logs = &tx.logs;
    defer host.expected_events.transaction_logs = null;
    const result = try executor.deployTestSuite(tx, .{ .caller = sender, .init_code = code, .gas_limit = runtime.gas_limit });
    if (result.execution.status == .success) host.captureFailure(tx.world);
    if (result.execution.status == .success and host.expected_revert == null)
        try host.expected_events.completeRoot(host.allocator);
    if (result.execution.status == .success) try commitTestWorld(host, tx, mark) else try tx.commit();
    keep_context = result.execution.status == .success;
    return result;
}

const Persistence = enum { save, discard };

fn invoke(executor: *evm.Executor, host: *Host, world: *TestWorld, runtime: Runtime, caller: u160, to: u160, data: []const u8, persistence: Persistence) !evm.Result {
    // Invariant campaigns already submit each handler action as its own
    // transaction. Its internal calls share that transaction with the handler.
    const isolate = executor.test_host.?.isolate;
    executor.test_host.?.isolate = isolate and to == host.forks.suite;
    defer executor.test_host.?.isolate = isolate;
    host.forks.invocation += 1;
    const mark = host.checkpoint();
    const rules = mark.context.environment.rules orelse evm.profile.Rules{ .fork = runtime.fork };
    var keep_context = false;
    defer if (!keep_context) host.restore(mark);
    defer host.forks.finishInvocation(host.allocator);
    const tx = try world.begin(.{
        .sender = caller,
        .recipient = to,
        .warmth = .test_harness,
        .fork = rules.fork,
        .profile = rules.profile,
        .coinbase = @truncate(mark.context.environment.coinbase),
    });
    defer tx.abort();
    host.expected_events.transaction_logs = &tx.logs;
    defer host.expected_events.transaction_logs = null;
    try evm.authorization.warmDestination(tx, to);
    var result = try executor.run(tx, .{ .caller = caller, .to = to, .data = data, .gas_limit = runtime.gas_limit });
    if (result.status == .success) {
        host.captureFailure(tx.world);
        if (to == host.forks.suite) try host.checkLegacyAssertions(tx, executor.config, sender, runtime.gas_limit);
    }
    try tx.world.requireAvailable();
    if (result.status == .success and host.expected_revert == null)
        try host.expected_events.completeRoot(host.allocator);
    // A discarded transaction rolls back through the journal. This preserves
    // the prepared world and its already analyzed code between test trials.
    if (persistence == .save) {
        if (result.status == .success) try commitTestWorld(host, tx, mark) else try tx.commit();
        keep_context = result.status == .success;
    }
    // The EVM counter excludes the transaction stipend. Settle the whole
    // message first, then report the portion paid for execution.
    const quote = evm.tx_rules.messageIntrinsic(false, data);
    const gross = quote.gas + result.gas_used;
    const refund: u64 = if (result.status == .success) @intCast(@max(0, result.gas_refund)) else 0;
    const floor = if (rules.fork.atLeast(.prague)) quote.calldata_floor else 0;
    result.gas_used = @intCast(@max(gross - @min(refund, gross / 5), floor) -| quote.gas);
    return result;
}

fn commitTestWorld(host: *Host, tx: *evm.Transaction, mark: Host.FixtureCheckpoint) !void {
    const head = try host.forks.capture(host.allocator, tx.world);
    try host.finishSnapshots(mark, .{ .fork = tx.fork, .profile = tx.profile });
    try tx.commit();
    if (tx.world.remote) |*remote| remote.test_revision = head;
}

fn evaluate(allocator: std.mem.Allocator, host: *Host, executed: anyerror!evm.Result, phase: Phase) !Outcome {
    return if (executed) |result|
        observation(allocator, host, result, phase)
    else |err|
        hostFailure(allocator, host, err, phase);
}

fn assertionFailure(allocator: std.mem.Allocator, host: *const Host, phase: Phase, gas_used: ?u64) !Outcome {
    const message = switch (host.assertion_failure.?) {
        .marker => @errorName(error.TestAssertionFailed),
        .revert_expectation => |reason| try allocator.dupe(u8, reason),
    };
    return .{ .status = .failed, .phase = phase, .gas_used = gas_used, .detail = .{ .message = message } };
}

fn hostFailure(allocator: std.mem.Allocator, host: *Host, err: anyerror, phase: Phase) !Outcome {
    if (err == error.OutOfMemory or err == error.TestCompilationFailed) return err;
    if (host.assertion_failure != null and (err == error.TestSkipped or err == error.AssumptionRejected))
        return assertionFailure(allocator, host, phase, null);
    if (err == error.TestSkipped) return .{
        .status = .skipped,
        .phase = phase,
        .detail = if (host.skip_reason) |reason| .{ .message = try allocator.dupe(u8, reason) } else null,
    };
    const status: Status = switch (err) {
        error.UnsupportedCheatcode,
        error.UnsupportedConsoleCall,
        error.AssumptionRejected,
        error.TestFileReadDenied,
        error.ForkRpcNotAllowed,
        error.UnknownTestArtifact,
        error.UnlinkedTestArtifact,
        => .unsupported,
        error.TestAssertionFailed,
        error.SignedReplayInsufficientBalance,
        error.SignedReplayBalanceOverflow,
        error.ExpectedRevertNotObserved,
        error.RevertReasonMismatch,
        error.ExpectedEventNotObserved,
        error.ExpectedEventTemplateMissing,
        error.ExpectedCallNotObserved,
        => .failed,
        else => .host_error,
    };
    const detail = switch (err) {
        error.SignedReplayInsufficientBalance => "vm.executeTransaction replay would overdraw an account after rollback",
        error.SignedReplayBalanceOverflow => "vm.executeTransaction replay would overflow an account balance after rollback",
        else => if (status == .unsupported and host.last_selector != null)
            try allocator.print("{s} 0x{x:0>8}", .{ @errorName(err), host.last_selector.? })
        else
            @errorName(err),
    };
    return .{ .status = status, .phase = phase, .detail = .{ .message = detail } };
}

fn observation(allocator: std.mem.Allocator, host: *Host, result: evm.Result, phase: Phase) !Outcome {
    // A later expected revert cannot satisfy an earlier failed assertion.
    if (host.assertion_failure != null) return assertionFailure(allocator, host, phase, result.gas_used);
    if (result.status == .success) {
        if (host.expected_revert != null) return hostFailure(allocator, host, error.ExpectedRevertNotObserved, phase);
        if (!host.expected_calls.satisfied()) return hostFailure(allocator, host, error.ExpectedCallNotObserved, phase);
    } else if (phase == .call) {
        const matched = host.consumeInternalRevert(result.output) catch |err| return hostFailure(allocator, host, err, phase);
        if (matched) return .{ .status = .passed, .phase = phase, .gas_used = result.gas_used };
    }
    return switch (result.status) {
        .success => .{
            .status = .passed,
            .phase = phase,
            .gas_used = result.gas_used,
        },
        .revert => .{ .status = .failed, .phase = phase, .gas_used = result.gas_used, .detail = .{ .message = try revertReason(allocator, host, result.output) } },
        .exception => .{
            .status = .failed,
            .phase = phase,
            .gas_used = result.gas_used,
            .detail = if (result.reason) |reason| .{ .fault = reason } else .{ .message = "EVM exception" },
        },
    };
}

fn revertReason(allocator: std.mem.Allocator, host: *Host, output: []const u8) ![]const u8 {
    if (output.len < 4) return "reverted";
    const selector = std.mem.readInt(u32, output[0..4], .big);
    if (test_host.errorString(output)) |reason|
        if (std.unicode.utf8ValidateSlice(reason)) return allocator.dupe(u8, reason);
    if (selector == 0xeeaa9e6f) {
        const args: @import("native_test_codec.zig").Arguments = .{ .data = output[4..] };
        if (args.dynamic(0) catch null) |message| {
            if (std.unicode.utf8ValidateSlice(message)) return allocator.dupe(u8, message);
        }
    }
    if (selector == 0x4e487b71 and output.len == 36)
        return allocator.print("panic 0x{x}", .{std.mem.readInt(u256, output[4..36], .big)});
    if (host.services) |services| {
        // Optional diagnostics must preserve the original failure when the
        // project ABI catalog is unavailable.
        const definition = services.errorDefinition(selector, host.resource_lease) catch |err| switch (err) {
            error.OutOfMemory, error.Canceled => |e| return e,
            else => null,
        };
        if (definition) |known| return known.formatRevert(allocator, output[4..]);
    }
    return allocator.print("reverted (selector 0x{x:0>8})", .{selector});
}

test "an early suite finishes while later codegen is held and a resource waiter yields" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;
    const Fixture = struct {
        overlap: *Overlap,
        parked: bool = false,
        finished_early: bool = false,
        normal_suites_finished: bool = false,
        reads: usize = 0,

        fn read(context: *anyopaque, memory: std.mem.Allocator, _: []const u8) ![]u8 {
            const self: *@This() = @ptrCast(@alignCast(context));
            self.reads += 1;
            // Both remaining suites must finish while the resumed suite holds one slot.
            const progress = self.overlap.options.progress.?;
            const until = std.Io.Clock.awake.now(io).addDuration(.fromSeconds(5));
            while (true) {
                progress.mutex.lockUncancelable(io);
                self.normal_suites_finished = progress.test_done == 4;
                progress.mutex.unlock(io);
                if (self.normal_suites_finished or pause(until)) break;
            }
            return memory.dupe(u8, "ready");
        }

        fn compile(_: *anyopaque, _: std.mem.Allocator, _: resources.Query) ![]u8 {
            return error.UnexpectedArtifactQuery;
        }

        fn ready(context: *anyopaque, input: solidity.standard_json.NativeTestArtifact) void {
            const self: *@This() = @ptrCast(@alignCast(context));
            // Deliver only the first two suites, like a full artifact queue.
            if (std.mem.eql(u8, input.name, "WaitingTest") or std.mem.eql(u8, input.name, "ReadyTest"))
                Overlap.receive(self.overlap, input);
        }

        fn report(context: ?*anyopaque, update: solidity.standard_json.ProgressUpdate) void {
            const self: *@This() = @ptrCast(@alignCast(context.?));
            if (update.stage != .generating_contracts) return;
            const until = std.Io.Clock.awake.now(io).addDuration(.fromSeconds(5));
            if (std.mem.eql(u8, update.item_name, "ReadyTest")) {
                // Hold the next contract until WaitingTest is inside the gate.
                while (@atomicLoad(std.Io.Event, &self.overlap.readiness.ready, .acquire) != .waiting) {
                    if (pause(until)) return;
                }
                self.parked = true;
            } else if (std.mem.eql(u8, update.item_name, "LateTest")) {
                // LateTest cannot start codegen until this callback returns.
                while (!self.finished_early) {
                    self.overlap.slot.waitTimeout(io, .{ .duration = .{ .raw = .fromMilliseconds(10), .clock = .awake } }) catch |err| switch (err) {
                        error.Timeout => if (std.Io.Clock.awake.now(io).compare(.gte, until)) return else continue,
                        error.Canceled => return,
                    };
                    self.finished_early = self.overlap.early_cases == 2;
                    self.overlap.slot.post(io);
                    if (!self.finished_early and pause(until)) return;
                }
            }
        }

        fn pause(until: std.Io.Timestamp) bool {
            if (std.Io.Clock.awake.now(io).compare(.gte, until)) return true;
            std.Io.sleep(io, .fromMilliseconds(1), .awake) catch return true;
            return false;
        }
    };
    const suites =
        \\pragma solidity >=0.8.0;
        \\interface Vm { function readFile(string calldata) external returns (string memory); }
        \\contract WaitingTest {
        \\    function testFirst() external pure {}
        \\    function testRead() external {
        \\        Vm vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
        \\        require(keccak256(bytes(vm.readFile("fixture"))) == keccak256("ready"));
        \\    }
        \\}
        \\contract ReadyTest { function testReady() external pure {} }
    ;
    const passing_suites =
        \\contract LateTest { function testLate() external pure {} }
        \\contract FinalTest { function testFinal() external pure {} }
    ;
    const failing_suite =
        \\contract LateTest {
        \\    function testLate(
        \\        uint256 p0, uint256 p1, uint256 p2, uint256 p3, uint256 p4, uint256 p5,
        \\        uint256 p6, uint256 p7, uint256 p8, uint256 p9, uint256 p10, uint256 p11,
        \\        uint256 p12, uint256 p13, uint256 p14, uint256 p15, uint256 p16, uint256 p17,
        \\        uint256 p18, uint256 p19, uint256 p20, uint256 p21, uint256 p22, uint256 p23
        \\    ) external pure returns (bytes memory) {
        \\        assembly { calldatacopy(0, 0, calldatasize()) }
        \\        return abi.encode(p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11,
        \\            p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23);
        \\    }
        \\}
    ;
    const root = try std.process.currentPathAlloc(io, allocator);
    defer allocator.free(root);
    for ([_]bool{ false, true }) |fail_late| {
        const source = try std.mem.concat(allocator, u8, &.{ suites, if (fail_late) failing_suite else passing_suites });
        defer allocator.free(source);
        const input = try std.json.Stringify.valueAlloc(allocator, .{
            .language = "Solidity",
            .sources = .{ .@"Case.sol" = .{ .content = source } },
            .settings = .{ .viaIR = true, .optimizer = .{ .enabled = true } },
        }, .{});
        defer allocator.free(input);
        var overlap: Overlap = undefined;
        var progress: Progress = .{ .io = io, .human = false, .live = false, .started = std.Io.Clock.awake.now(io), .compile_limit = 1 };
        var fixture: Fixture = .{ .overlap = &overlap };
        var services: resources.Services = .{
            .arena = .init(allocator),
            .io = io,
            .project_root = root,
            .read_paths = &.{root},
            .context = &fixture,
            .read = Fixture.read,
            .compile = Fixture.compile,
        };
        defer services.deinit();
        overlap = .{
            .init = .{ .gpa = allocator, .io = io, .arena = undefined, .minimal = undefined, .environ_map = undefined, .preopens = undefined },
            .options = .{
                .runtime = try Runtime.parse("BPO2", null, null),
                .test_jobs = 2,
                .progress = &progress,
                .services = &services,
                .match_contract = null,
                .match_test = null,
                .json = true,
            },
            .arena = .init(allocator),
        };
        defer overlap.deinit();
        _ = overlap.start() orelse return error.ConcurrencyUnavailable;
        var compiler = solidity.CompilerSession.init(allocator);
        defer compiler.deinit();
        var output = try compiler.compile(allocator, .{
            .input = input,
            .solc_version = .v0_8_36,
            .progress = .{ .context = &fixture, .report_fn = Fixture.report },
            .native_test_selection = .{ .artifact_sink = .{ .context = &fixture, .ready = Fixture.ready } },
        });
        defer output.deinit();
        const parsed = try std.json.parseFromSlice(Compilation, allocator, output.bytes, .{ .ignore_unknown_fields = true });
        defer parsed.deinit();
        var compile_failed = false;
        for (parsed.value.errors) |diagnostic| compile_failed = compile_failed or diagnostic.isError();
        overlap.close(!compile_failed);
        if (compile_failed) {
            try overlap.join();
        } else {
            var results = std.heap.ArenaAllocator.init(allocator);
            defer results.deinit();
            var rows: std.ArrayList(Row) = .empty;
            var timing: Timing = .{};
            var options = overlap.options;
            options.overlap = &overlap;
            try runSuites(overlap.init, results.allocator(), options, &parsed.value, .{}, &rows, &timing);
            try std.testing.expect(fixture.normal_suites_finished);
            try std.testing.expectEqual(@as(usize, 5), rows.items.len);
            try std.testing.expectEqual(rows.items.len, progress.test_done);
            try std.testing.expect(progress.test_peak <= options.test_jobs);
            for (rows.items) |row| try std.testing.expectEqual(Status.passed, row.outcome.status);
        }
        try std.testing.expectEqual(fail_late, compile_failed);
        try std.testing.expect(fixture.parked and fixture.finished_early);
        try std.testing.expectEqual(Status.passed, overlap.admitted.get("Case.sol:ReadyTest").?.?.rows.items[0].outcome.status);
        try std.testing.expectEqual(@as(usize, if (fail_late) 0 else 1), fixture.reads);
        try std.testing.expectEqual(!fail_late, overlap.admitted.get("Case.sol:WaitingTest").? != null);
    }
}
