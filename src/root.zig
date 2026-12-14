// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

//! Public Zig API for the Solidity compiler.

const std = @import("std");

pub const standard_json = @import("common").standard_json;
pub const execution = @import("common").execution;
pub const cxx_compat = @import("cxx_compat");
pub const compiler = @import("compiler");

pub const libsolutil = compiler.libsolutil;
pub const liblangutil = compiler.liblangutil;
pub const libevmasm = compiler.libevmasm;
pub const libevm = compiler.libevm;
pub const libyul = compiler.libyul;
pub const libsolidity = compiler.libsolidity;
pub const libsolc = compiler.libsolc;
pub const incremental = compiler.incremental;
/// Independent oksolc product version. See baseline.version for the Solidity target.
pub const version = libsolidity.@"interface/version".OksolcVersion;
pub const SolcVersion = @import("common").SolcVersion;
pub const StandardJsonDispatcher = libsolc.libsolc.Dispatcher;
/// Supported long-lived in-memory Standard JSON compiler session.
pub const CompilerSession = incremental.CompilerSession;
pub const CompilerSessionOptions = incremental.CompilerSessionOptions;
/// Supported long-lived Standard JSON session backed by a disposable SQLite cache.
pub const SqliteCompilerSession = incremental.SqliteCompilerSession;
pub const SqliteCompilerSessionOptions = incremental.SqliteCompilerSessionOptions;
pub const CompilerSessionStatistics = incremental.SessionStatistics;

pub const baseline = struct {
    pub const version = libsolidity.@"interface/version".VersionNumber;
    pub const zig_version = @import("builtin").zig_version_string;
};

test {
    _ = standard_json;
    _ = execution;
    _ = cxx_compat;
    _ = compiler;
}

test "public CompilerSession retains exact Standard JSON responses" {
    const input =
        \\{"language":"Yul","sources":{"A.yul":{"content":"object \"A\" { code { stop() } }"}},"settings":{"outputSelection":{"*":{"*":["evm.bytecode.object"]}}}}
    ;
    var session = CompilerSession.init(std.testing.allocator);
    defer session.deinit();

    var first = try session.compile(std.testing.allocator, .{ .input = input });
    defer first.deinit();
    var second = try session.compile(std.testing.allocator, .{ .input = input });
    defer second.deinit();

    try std.testing.expectEqualStrings(first.bytes, second.bytes);
    const statistics = session.statistics();
    try std.testing.expectEqual(@as(u64, 2), statistics.requests);
    try std.testing.expectEqual(@as(u64, 1), statistics.memory_response_hits);
}

test "public compiler session uses its arithmetic allocator and releases derived values" {
    var accounting = std.testing.FailingAllocator.init(std.testing.allocator, .{});
    {
        var session = CompilerSession.initWithOptions(std.testing.allocator, .{
            .arithmetic_allocator = accounting.allocator(),
        });
        defer session.deinit();
        const input =
            \\{"language":"Solidity","sources":{"A.sol":{"content":"contract A { uint constant x = 2 ** 80; }"}},"settings":{"outputSelection":{"*":{"*":["abi"]}}}}
        ;
        var output = try session.compile(std.testing.allocator, .{ .input = input });
        defer output.deinit();
        try std.testing.expect(std.mem.find(u8, output.bytes, "\"abi\"") != null);
        try std.testing.expect(accounting.allocations > 0);
    }
    try std.testing.expectEqual(accounting.allocated_bytes, accounting.freed_bytes);
}

test "public dependency mask marker exposes explicit collection ownership" {
    const allocator = std.testing.allocator;
    var registry = incremental.SourceRegistry.init(allocator);
    defer registry.deinit();
    _ = try registry.beginRevision();
    const importer = (try registry.upsert("A.sol", "")).id;
    const imported = (try registry.upsert("B.sol", "")).id;
    _ = try registry.finishRevision();
    registry.commitRevision();
    var graph = try incremental.SourceGraph.initAlloc(allocator, &registry, &.{.{ .importer = importer, .imported = imported }});
    defer graph.deinit();
    const revision = try incremental.SemanticRevision.create(allocator, @fromBackingInt(@as(u64, 1)));
    defer revision.destroy();
    var marker: incremental.DependencyMaskMarker = try revision.initializeDependencyMasks(&graph);
    defer marker.deinit();
    marker.mark(importer, imported);
    try std.testing.expectEqual(incremental.semantic_fingerprint.CategoryMask.all, revision.dependencyMasks()[0].categories);
}
