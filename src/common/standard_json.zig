// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2014-2026 The Solidity Authors.
// Copyright (C) 2026 OKcontract Pte. Ltd.

const std = @import("std");
const execution = @import("execution.zig");
const SolcVersion = @import("solc_version.zig").SolcVersion;

pub const SourceReadError = error{
    OutOfMemory,
    InvalidPath,
    InternalFailure,
};

/// An owned response from a Standard JSON source callback.
pub const SourceReadResult = union(enum) {
    contents: []u8,
    failure: []u8,
    unsupported: void,

    pub fn deinit(self: SourceReadResult, allocator: std.mem.Allocator) void {
        switch (self) {
            .contents => |bytes| allocator.free(bytes),
            .failure => |bytes| allocator.free(bytes),
            .unsupported => {},
        }
    }
};

/// Type-erased source loader corresponding to libsolc's read callback.
/// A stateful compiler may retain internal revision locks while invoking a
/// loader. Consult that compiler's API before making reentrant calls.
pub const SourceLoader = struct {
    context: ?*anyopaque,
    read_fn: *const fn (
        context: ?*anyopaque,
        allocator: std.mem.Allocator,
        kind: []const u8,
        data: []const u8,
    ) SourceReadError!SourceReadResult,
    /// Filesystem loaders can also return the directory used to resolve the
    /// source name. The directory is borrowed for the lifetime of the loader.
    read_with_root_fn: ?*const fn (
        context: ?*anyopaque,
        allocator: std.mem.Allocator,
        kind: []const u8,
        data: []const u8,
        lookup_root: *?[]const u8,
    ) SourceReadError!SourceReadResult = null,

    pub fn read(
        self: SourceLoader,
        allocator: std.mem.Allocator,
        kind: []const u8,
        data: []const u8,
    ) SourceReadError!SourceReadResult {
        return self.read_fn(self.context, allocator, kind, data);
    }

    pub fn readWithRoot(
        self: SourceLoader,
        allocator: std.mem.Allocator,
        kind: []const u8,
        data: []const u8,
        lookup_root: *?[]const u8,
    ) SourceReadError!SourceReadResult {
        lookup_root.* = null;
        if (self.read_with_root_fn) |read_fn| return read_fn(self.context, allocator, kind, data, lookup_root);
        return self.read(allocator, kind, data);
    }
};

/// Observable stages of one Standard JSON compilation. Sources and contracts
/// use real item counts; stages without a reliable denominator remain
/// indeterminate rather than reporting guessed percentages.
pub const ProgressStage = enum {
    parsing_sources,
    analyzing_sources,
    generating_contracts,
    compiling_yul,
    writing_output,
};

/// A borrowed, allocation-free progress update. `item_name` remains valid only
/// for the duration of the callback. During semantic analysis it names the pass
/// whose completed source count is being reported.
pub const ProgressUpdate = struct {
    stage: ProgressStage,
    completed_items: usize = 0,
    estimated_total_items: usize = 0,
    item_name: []const u8 = "",
    active_workers: usize = 1,
};

/// Type-erased progress sink for frontends such as the CLI. Compiler behavior
/// and output do not depend on whether a reporter is present.
pub const ProgressReporter = struct {
    /// Callbacks may run on compiler worker threads when parallel compilation is
    /// enabled. Calls are serialized for a compilation, but consumers must be
    /// thread-safe and must not require invocation from the initiating thread.
    /// A stateful compiler may retain revision locks while reporting progress;
    /// consult that compiler's API before making reentrant calls.
    context: ?*anyopaque = null,
    report_fn: *const fn (context: ?*anyopaque, update: ProgressUpdate) void,

    pub fn report(self: ProgressReporter, update: ProgressUpdate) void {
        self.report_fn(self.context, update);
    }
};

/// A runnable suite after whole-project analysis and successful code generation.
/// All fields borrow compiler storage for the duration of the callback.
pub const NativeTestArtifact = struct {
    source: []const u8,
    name: []const u8,
    abi: std.json.Value,
    userdoc: std.json.Value,
    method_identifiers: std.json.Value,
    bytecode: std.json.Value,
};

pub const NativeTestArtifactSink = struct {
    context: *anyopaque,
    /// May run concurrently on compiler threads under revision locks. A sink
    /// must copy anything it retains and return without waiting for a consumer.
    ready: *const fn (*anyopaque, NativeTestArtifact) void,
};

/// Match source-unit names against normalized file and directory paths.
pub const WarningPaths = struct {
    project_root: []const u8 = "",
    ignored: []const []const u8 = &.{},

    pub fn ignores(self: WarningPaths, allocator: std.mem.Allocator, source: []const u8, lookup_root: ?[]const u8) !bool {
        if (self.ignored.len == 0) return false;
        const name = if (lookup_root != null and std.mem.startsWith(u8, source, "file://")) source["file://".len..] else source;
        const path = try std.Io.Dir.path.resolveAlloc(allocator, &.{ lookup_root orelse self.project_root, name });
        defer allocator.free(path);
        for (self.ignored) |prefix| {
            if (prefix.len == 0 or !std.mem.startsWith(u8, path, prefix)) continue;
            if (path.len == prefix.len or std.Io.Dir.path.isSep(prefix[prefix.len - 1]) or
                std.Io.Dir.path.isSep(path[prefix.len])) return true;
        }
        return false;
    }
};

/// Replaces the Standard JSON output selection for a native Solidity test run.
/// Only contracts declared in input sources are suite candidates.
pub const NativeTestSelection = struct {
    match_contract: ?[]const u8 = null,
    match_test: ?[]const u8 = null,
    invariants_enabled: bool = false,
    artifact_sink: ?NativeTestArtifactSink = null,
    warning_paths: WarningPaths = .{},
    /// Discovered test sources omitted from the input by the contract filter.
    /// Their contracts may still appear in the invariant catalog via imports.
    filtered_sources: std.array_hash_map.String(void) = .empty,

    pub fn isInvariant(name: []const u8) bool {
        return std.mem.startsWith(u8, name, "invariant");
    }

    pub fn isTest(name: []const u8) bool {
        return std.mem.startsWith(u8, name, "test") or isInvariant(name);
    }

    pub fn matchesSignature(filter: ?[]const u8, signature: []const u8) bool {
        return isTest(signature) and
            (filter == null or std.mem.find(u8, signature, filter.?) != null);
    }

    pub fn matchesContract(filter: ?[]const u8, allocator: std.mem.Allocator, source: []const u8, contract: []const u8) !bool {
        const pattern = filter orelse return true;
        const qualified = try allocator.print("{s}:{s}", .{ source, contract });
        defer allocator.free(qualified);
        return std.mem.find(u8, qualified, pattern) != null;
    }
};

pub const AdaptiveQueue = @import("adaptive_queue.zig");

pub const Request = struct {
    /// Borrowed UTF-8 Standard Input JSON bytes. A terminator is not required.
    input: []const u8,
    solc_version: SolcVersion = SolcVersion.default,
    /// Caller-selected I/O backend. When absent, compilation retains
    /// the deterministic sequential implementation.
    io: ?std.Io = null,
    /// Optional admission policy for parallel code generation. Does not affect cache keys.
    worker_limit: ?AdaptiveQueue.Limit = null,
    source_loader: ?SourceLoader = null,
    progress: ?ProgressReporter = null,
    native_test_selection: ?NativeTestSelection = null,
};

pub const RequestLanguage = enum {
    unknown,
    solidity,
    yul,
    other,
};

/// Workflow-only features discovered without constructing a Standard JSON DOM.
/// The compiler still performs authoritative envelope and settings validation.
pub const RequestFeatures = struct {
    language: RequestLanguage = .unknown,
    may_load_sources: bool = false,
};

/// Inspects the final top-level `language` and `sources` members.
/// Duplicate top-level members follow the Standard JSON parser's last-wins
/// behavior. Within a source entry, an earlier `urls` member may conservatively
/// produce `may_load_sources = true`; false positives only disable response
/// hits and never suppress a source callback.
pub fn inspectRequestFeatures(
    allocator: std.mem.Allocator,
    input: []const u8,
) !RequestFeatures {
    var scanner = std.json.Scanner.initCompleteInput(allocator, input);
    defer scanner.deinit();
    switch (try scanner.next()) {
        .object_begin => {},
        else => return error.SyntaxError,
    }

    var features: RequestFeatures = .{};
    while (true) {
        switch (try nextFeatureKey(&scanner, allocator, input.len)) {
            .end => break,
            .language => features.language = try inspectLanguage(
                &scanner,
                allocator,
                input.len,
            ),
            .sources => features.may_load_sources = try inspectSourceFeatures(
                &scanner,
                allocator,
                input.len,
            ),
            else => try scanner.skipValue(),
        }
    }
    switch (try scanner.next()) {
        .end_of_document => {},
        else => return error.SyntaxError,
    }
    return features;
}

const FeatureKey = enum {
    end,
    language,
    sources,
    content,
    urls,
    other,
};

fn nextFeatureKey(
    scanner: *std.json.Scanner,
    allocator: std.mem.Allocator,
    max_len: usize,
) !FeatureKey {
    const token = try scanner.nextAllocMax(
        allocator,
        .alloc_if_needed,
        max_len,
    );
    return switch (token) {
        .object_end => .end,
        .string => |key| classifyFeatureKey(key),
        .allocated_string => |key| classified: {
            defer allocator.free(key);
            break :classified classifyFeatureKey(key);
        },
        else => error.SyntaxError,
    };
}

fn classifyFeatureKey(key: []const u8) FeatureKey {
    if (std.mem.eql(u8, key, "language")) return .language;
    if (std.mem.eql(u8, key, "sources")) return .sources;
    if (std.mem.eql(u8, key, "content")) return .content;
    if (std.mem.eql(u8, key, "urls")) return .urls;
    return .other;
}

fn inspectLanguage(
    scanner: *std.json.Scanner,
    allocator: std.mem.Allocator,
    max_len: usize,
) !RequestLanguage {
    if (try scanner.peekNextTokenType() != .string) {
        try scanner.skipValue();
        return .unknown;
    }
    const token = try scanner.nextAllocMax(
        allocator,
        .alloc_if_needed,
        max_len,
    );
    return switch (token) {
        .string => |language| classifyLanguage(language),
        .allocated_string => |language| classified: {
            defer allocator.free(language);
            break :classified classifyLanguage(language);
        },
        else => unreachable,
    };
}

fn classifyLanguage(language: []const u8) RequestLanguage {
    if (std.mem.eql(u8, language, "Solidity")) return .solidity;
    if (std.mem.eql(u8, language, "Yul")) return .yul;
    return .other;
}

fn inspectSourceFeatures(
    scanner: *std.json.Scanner,
    allocator: std.mem.Allocator,
    max_len: usize,
) !bool {
    if (try scanner.peekNextTokenType() != .object_begin) {
        try scanner.skipValue();
        return false;
    }
    _ = try scanner.next();
    var may_load_sources = false;
    while (true) {
        if (try nextFeatureKey(scanner, allocator, max_len) == .end) break;
        may_load_sources = (try inspectSourceEntry(
            scanner,
            allocator,
            max_len,
        )) or may_load_sources;
    }
    return may_load_sources;
}

fn inspectSourceEntry(
    scanner: *std.json.Scanner,
    allocator: std.mem.Allocator,
    max_len: usize,
) !bool {
    if (try scanner.peekNextTokenType() != .object_begin) {
        try scanner.skipValue();
        return false;
    }
    _ = try scanner.next();
    var has_string_content = false;
    var saw_urls = false;
    while (true) {
        switch (try nextFeatureKey(scanner, allocator, max_len)) {
            .end => break,
            .content => {
                has_string_content = try scanner.peekNextTokenType() == .string;
                try scanner.skipValue();
            },
            .urls => {
                saw_urls = true;
                try scanner.skipValue();
            },
            else => try scanner.skipValue(),
        }
    }
    return !has_string_content and saw_urls;
}

/// Owned Standard Output JSON plus machine-visible implementation provenance.
pub const Output = struct {
    allocator: std.mem.Allocator,
    bytes: []u8,
    execution: execution.Execution = .{},

    pub fn deinit(self: *Output) void {
        self.allocator.free(self.bytes);
        self.* = undefined;
    }
};

pub const CompileError = error{
    OutOfMemory,
    InvalidInput,
    UnsupportedInput,
    /// A callback attempted to compile recursively through the same stateful
    /// compiler session. The outer compilation remains valid.
    ReentrantCompilation,
    InternalFailure,
};

pub const ComparisonError = error{OutputMismatch};

/// Compares Standard JSON output byte-for-byte, including field order and the
/// trailing newline. Normalization belongs in an explicitly named comparator.
pub fn compareExact(expected: []const u8, actual: []const u8) ComparisonError!void {
    if (!std.mem.eql(u8, expected, actual)) return error.OutputMismatch;
}

/// Stable type-erased compiler interface. Implementations return owned bytes
/// allocated by the supplied allocator.
pub const Compiler = struct {
    context: *anyopaque,
    compile_fn: *const fn (
        context: *anyopaque,
        allocator: std.mem.Allocator,
        request: Request,
    ) CompileError!Output,

    pub fn compile(
        self: Compiler,
        allocator: std.mem.Allocator,
        request: Request,
    ) CompileError!Output {
        return self.compile_fn(self.context, allocator, request);
    }
};

test "progress reporters receive borrowed allocation-free updates" {
    const Recorder = struct {
        saw_expected_update: bool = false,

        fn report(context: ?*anyopaque, update: ProgressUpdate) void {
            const self: *@This() = @ptrCast(@alignCast(context.?));
            self.saw_expected_update = update.stage == .parsing_sources and
                update.completed_items == 2 and
                update.estimated_total_items == 3 and
                std.mem.eql(u8, update.item_name, "Imported.sol");
        }
    };

    var recorder: Recorder = .{};
    const reporter: ProgressReporter = .{
        .context = &recorder,
        .report_fn = Recorder.report,
    };
    reporter.report(.{
        .stage = .parsing_sources,
        .completed_items = 2,
        .estimated_total_items = 3,
        .item_name = "Imported.sol",
    });

    try std.testing.expect(recorder.saw_expected_update);
}

test "exact output comparison includes whitespace and trailing bytes" {
    try compareExact("{}\n", "{}\n");
    try std.testing.expectError(error.OutputMismatch, compareExact("{}", "{}\n"));
    try std.testing.expectError(error.OutputMismatch, compareExact("{ }\n", "{}\n"));
}

test "request feature inspection follows workflow and callback semantics" {
    const inline_features = try inspectRequestFeatures(std.testing.allocator,
        \\{"language":"Yul","sources":{"A.yul":{"urls":["ignored"],"content":"object {}"}}}
    );
    try std.testing.expectEqual(RequestLanguage.yul, inline_features.language);
    try std.testing.expect(!inline_features.may_load_sources);

    const callback_features = try inspectRequestFeatures(std.testing.allocator,
        \\{"langu\u0061ge":"Solidity","sources":{"A.sol":{"urls":["A.sol"]}}}
    );
    try std.testing.expectEqual(RequestLanguage.solidity, callback_features.language);
    try std.testing.expect(callback_features.may_load_sources);

    const final_members = try inspectRequestFeatures(std.testing.allocator,
        \\{"language":"Solidity","language":"Other","sources":{"A.sol":{"urls":["A.sol"]}},"sources":{"A.sol":{"content":""}}}
    );
    try std.testing.expectEqual(RequestLanguage.other, final_members.language);
    try std.testing.expect(!final_members.may_load_sources);
}

test "request feature inspection rejects incomplete JSON" {
    try std.testing.expectError(
        error.UnexpectedEndOfInput,
        inspectRequestFeatures(std.testing.allocator, "{\"language\":"),
    );
}
