// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

const std = @import("std");
const ipfs = @import("solidity").libsolutil.ipfs_hash;
const abi = @import("native_test_abi.zig");

const Span = struct { start: usize, length: usize };

pub const Bytecode = struct {
    object: []const u8 = "",
    linkReferences: std.json.ArrayHashMap(std.json.Value) = .{},
    immutableReferences: std.json.ArrayHashMap([]const Span) = .{},
};

pub const Artifact = struct {
    abi: []const abi.Entry = &.{},
    metadata: []const u8 = "",
    metadataIpfs: []const u8 = "",
    userdoc: struct {
        notice: []const u8 = "",
        methods: std.json.ArrayHashMap(Notice) = .{},
    } = .{},
    evm: struct {
        bytecode: Bytecode = .{},
        deployedBytecode: Bytecode = .{},
        methodIdentifiers: std.json.ArrayHashMap([]const u8) = .{},
    } = .{},

    const Notice = struct { notice: []const u8 = "" };
};

pub const Diagnostic = struct {
    severity: []const u8,
    formattedMessage: []const u8,
    errorCode: ?[]const u8 = null,
    message: []const u8 = "",

    pub fn isError(self: Diagnostic) bool {
        return std.mem.eql(u8, self.severity, "error");
    }

    pub fn isViewSuggestion(self: Diagnostic) bool {
        return std.mem.eql(u8, self.severity, "warning") and std.mem.eql(u8, self.errorCode orelse "", "2018") and
            std.mem.eql(u8, self.message, "Function state mutability can be restricted to view");
    }
};

pub const Compilation = struct {
    contracts: std.json.ArrayHashMap(std.json.ArrayHashMap(Artifact)) = .{},
    errors: []const Diagnostic = &.{},
};

pub const Record = struct {
    source: []const u8,
    name: []const u8,
    artifact: *const Artifact,

    pub fn matches(self: Record, reference: []const u8) bool {
        if (std.mem.findScalarLast(u8, reference, ':')) |separator| {
            return std.mem.eql(u8, reference[separator + 1 ..], self.name) and
                self.matchesSource(reference[0..separator]);
        }
        if (std.mem.endsWith(u8, reference, ".sol")) {
            const filename = std.Io.Dir.path.basename(reference);
            return std.mem.eql(u8, filename[0 .. filename.len - 4], self.name) and self.matchesSource(reference);
        }
        return std.mem.eql(u8, reference, self.name);
    }

    fn matchesSource(self: Record, source: []const u8) bool {
        return std.mem.eql(u8, self.source, source) or
            std.mem.eql(u8, std.Io.Dir.path.basename(self.source), source);
    }
};

/// A catalog borrows compiler output and uses an arena for its own indexes.
pub const Catalog = struct {
    records: []const Record = &.{},
    by_metadata: std.AutoHashMapUnmanaged(ipfs.Multihash, usize) = .empty,
    runtime: []const Runtime = &.{},

    const Runtime = struct {
        record: usize,
        code: []const u8,
        immutables: []const Span,

        fn matches(self: Runtime, deployed_code: []const u8) bool {
            if (self.code.len != deployed_code.len) return false;
            var offset: usize = 0;
            for (self.immutables) |span| {
                if (!std.mem.eql(u8, self.code[offset..span.start], deployed_code[offset..span.start])) return false;
                offset = span.start + span.length;
            }
            return std.mem.eql(u8, self.code[offset..], deployed_code[offset..]);
        }
    };

    pub const Deployments = struct {
        exact: ?Record = null,
        records: []const Record = &.{},
        runtime: []const Runtime = &.{},
        code: []const u8 = &.{},

        pub fn next(self: *Deployments) ?Record {
            if (self.exact) |record| {
                self.exact = null;
                return record;
            }
            while (self.runtime.len != 0) {
                const candidate = self.runtime[0];
                self.runtime = self.runtime[1..];
                if (candidate.matches(self.code)) return self.records[candidate.record];
            }
            return null;
        }
    };

    pub fn init(arena: std.mem.Allocator, compilation: *const Compilation) !Catalog {
        var result: Catalog = .{};
        errdefer result.by_metadata.deinit(arena);
        var records: std.ArrayList(Record) = .empty;
        errdefer records.deinit(arena);
        var runtime: std.ArrayList(Runtime) = .empty;
        errdefer runtime.deinit(arena);
        var sources = compilation.contracts.map.iterator();
        while (sources.next()) |source| {
            var contracts = source.value_ptr.map.iterator();
            while (contracts.next()) |contract| {
                const artifact = contract.value_ptr;
                const digest: ?ipfs.Multihash = if (artifact.metadataIpfs.len != 0) compact: {
                    var digest: ipfs.Multihash = undefined;
                    if (artifact.metadataIpfs.len != digest.len * 2) return error.InvalidTestArtifact;
                    _ = std.fmt.hexToBytes(&digest, artifact.metadataIpfs) catch return error.InvalidTestArtifact;
                    break :compact digest;
                } else if (artifact.metadata.len != 0) try ipfs.ipfsHash(arena, artifact.metadata) else null;
                if (digest) |key| try result.by_metadata.put(arena, key, records.items.len);
                if (try runtimeCode(arena, artifact.evm.deployedBytecode, records.items.len)) |code|
                    try runtime.append(arena, code);
                try records.append(arena, .{
                    .source = source.key_ptr.*,
                    .name = contract.key_ptr.*,
                    .artifact = artifact,
                });
            }
        }
        result.records = records.items;
        result.runtime = runtime.items;
        return result;
    }

    pub fn lookup(self: Catalog, reference: []const u8) !Record {
        var found: ?Record = null;
        for (self.records) |record| {
            if (!record.matches(reference)) continue;
            if (found != null) return error.AmbiguousTestArtifact;
            found = record;
        }
        return found orelse error.UnknownTestArtifact;
    }

    pub fn deployed(self: Catalog, code: []const u8) Deployments {
        if (metadataDigest(code)) |digest| {
            if (self.by_metadata.get(digest)) |index| return .{ .exact = self.records[index] };
        }
        return .{ .records = self.records, .runtime = self.runtime, .code = code };
    }
};

fn runtimeCode(arena: std.mem.Allocator, bytecode: Bytecode, index: usize) !?Catalog.Runtime {
    if (bytecode.object.len == 0 or bytecode.linkReferences.map.count() != 0) return null;
    const bytes = try arena.alloc(u8, bytecode.object.len / 2);
    errdefer arena.free(bytes);
    _ = std.fmt.hexToBytes(bytes, bytecode.object) catch return error.InvalidTestArtifact;
    var spans: std.ArrayList(Span) = .empty;
    errdefer spans.deinit(arena);
    for (bytecode.immutableReferences.map.values()) |ranges| try spans.appendSlice(arena, ranges);
    std.mem.sort(Span, spans.items, {}, struct {
        fn lessThan(_: void, lhs: Span, rhs: Span) bool {
            return lhs.start < rhs.start;
        }
    }.lessThan);
    var previous_end: usize = 0;
    for (spans.items) |span| {
        if (span.start < previous_end or span.start > bytes.len or span.length > bytes.len - span.start)
            return error.InvalidTestArtifact;
        previous_end = span.start + span.length;
    }
    return .{ .record = index, .code = bytes, .immutables = spans.items };
}

fn metadataDigest(code: []const u8) ?ipfs.Multihash {
    if (code.len < 2) return null;
    const size = std.mem.readInt(u16, code[code.len - 2 ..][0..2], .big);
    const prefix = "\x64ipfs\x58\x22";
    if (size < 1 + prefix.len + ipfs.multihash_size or size > code.len - 2) return null;
    const trailer = code[code.len - 2 - size ..][0..size];
    // The compiler writes an IPFS multihash first in its CBOR metadata map.
    // It is independent of linked addresses and constructor-patched immutables.
    if (trailer[0] != 0xa2 and trailer[0] != 0xa3) return null;
    if (!std.mem.startsWith(u8, trailer[1..], prefix)) return null;
    return trailer[1 + prefix.len ..][0..ipfs.multihash_size].*;
}
