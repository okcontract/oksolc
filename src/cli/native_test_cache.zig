// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

//! Authenticate and validate a one-shot test compiler response against every
//! observed import lookup before reusing it.
const std = @import("std");
const solidity = @import("solidity");
const json = solidity.standard_json;
const phase = solidity.incremental.phase_key;
const store = solidity.incremental.artifact_store;
const Sha256 = std.crypto.hash.sha2.Sha256;
const compression = @import("native_test_compression.zig");
const bytecode_cache = @import("native_test_bytecode_cache.zig");
const compressed_tag: u8 = 1;
const bytecode_tag: u8 = 2;
const format_version = "oksolc-test-response-1";

pub fn reference(request: json.Request) store.ArtifactRef {
    var key = phase.PhaseKeyBuilder.init(.native_test_response, phase.CompilerFingerprint.current());
    key.addInputBytes(format_version);
    key.addInputBytes(@tagName(request.solc_version));
    key.addInputBytes(request.input);
    if (request.native_test_selection) |selection| key.addNativeTestSelection(selection);
    return .{ .kind = .native_test_response, .key = key.finish() };
}

pub const Recorder = struct {
    allocator: std.mem.Allocator,
    loader: json.SourceLoader,
    log: std.ArrayList(u8) = .empty,
    count: u32 = 0,

    pub fn deinit(self: *Recorder) void {
        self.log.deinit(self.allocator);
    }

    pub fn interface(self: *Recorder) json.SourceLoader {
        return .{ .context = self, .read_fn = read, .read_with_root_fn = readWithRoot };
    }

    fn read(context: ?*anyopaque, allocator: std.mem.Allocator, kind: []const u8, path: []const u8) json.SourceReadError!json.SourceReadResult {
        var root: ?[]const u8 = null;
        return readWithRoot(context, allocator, kind, path, &root);
    }

    fn readWithRoot(context: ?*anyopaque, allocator: std.mem.Allocator, kind: []const u8, path: []const u8, root: *?[]const u8) json.SourceReadError!json.SourceReadResult {
        const self: *Recorder = @ptrCast(@alignCast(context.?));
        const result = try self.loader.readWithRoot(allocator, kind, path, root);
        errdefer result.deinit(allocator);
        try appendString(self.allocator, &self.log, kind);
        try appendString(self.allocator, &self.log, path);
        const hash = digest(result, root.*);
        try self.log.appendSlice(self.allocator, &hash);
        self.count += 1;
        return result;
    }

    pub fn save(self: Recorder, backend: store.ArtifactStore, key: store.ArtifactRef, output: []const u8) !void {
        var payload: std.ArrayList(u8) = .empty;
        defer payload.deinit(self.allocator);
        try appendLength(self.allocator, &payload, self.count);
        try payload.appendSlice(self.allocator, self.log.items);
        const eligible = output.len >= 1024 * 1024 and output.len <= bytecode_cache.max_size;
        const packed_code = if (eligible) try bytecode_cache.encode(self.allocator, output) else null;
        const compact = packed_code orelse if (eligible)
            try compression.encodeAlloc(self.allocator, output)
        else
            null;
        defer if (compact) |bytes| self.allocator.free(bytes);
        if (compact) |bytes| {
            try payload.append(self.allocator, if (packed_code != null) bytecode_tag else compressed_tag);
            try payload.appendSlice(self.allocator, bytes);
        } else {
            try payload.appendSlice(self.allocator, output);
        }
        backend.put(key, payload.items, &.{}) catch |err| switch (err) {
            error.OutOfMemory => return err,
            else => {},
        };
    }
};

pub fn load(allocator: std.mem.Allocator, backend: store.ArtifactStore, key: store.ArtifactRef, loader: json.SourceLoader) !?json.Output {
    var entry = (backend.getAlloc(allocator, key) catch |err| switch (err) {
        error.OutOfMemory => return err,
        else => return null,
    }) orelse return null;
    defer entry.deinit();
    var remaining: []const u8 = entry.payload;
    const count = takeLength(&remaining) orelse return null;
    // Every record contains two length words and a digest.
    if (count > remaining.len / (8 + Sha256.digest_length)) return null;
    for (0..count) |_| {
        const kind = takeString(&remaining) orelse return null;
        const path = takeString(&remaining) orelse return null;
        if (remaining.len < Sha256.digest_length) return null;
        const expected = remaining[0..Sha256.digest_length];
        remaining = remaining[Sha256.digest_length..];
        var root: ?[]const u8 = null;
        const current = loader.readWithRoot(allocator, kind, path, &root) catch |err| switch (err) {
            error.OutOfMemory => return err,
            else => return null,
        };
        defer current.deinit(allocator);
        const hash = digest(current, root);
        if (!std.mem.eql(u8, expected, &hash)) return null;
    }
    if (remaining.len == 0) return null;
    const bytes = switch (remaining[0]) {
        '{' => try allocator.dupe(u8, remaining),
        compressed_tag => try compression.decodeAlloc(allocator, remaining[1..]),
        bytecode_tag => try bytecode_cache.decode(allocator, remaining[1..]),
        else => return null,
    };
    return .{ .allocator = allocator, .bytes = bytes };
}

fn digest(result: json.SourceReadResult, root: ?[]const u8) [Sha256.digest_length]u8 {
    var hash = Sha256.init(.{});
    switch (result) {
        .contents => |data| {
            if (root) |directory| {
                // The same bytes found in a different root may carry different diagnostics.
                hash.update(&.{3});
                hash.update(&std.mem.toBytes(std.mem.nativeToLittle(u64, directory.len)));
                hash.update(directory);
            } else hash.update(&.{0});
            hash.update(data);
        },
        .failure => |detail| {
            hash.update(&.{1});
            hash.update(detail);
        },
        .unsupported => hash.update(&.{2}),
    }
    var output: [Sha256.digest_length]u8 = undefined;
    hash.final(&output);
    return output;
}

fn appendLength(allocator: std.mem.Allocator, output: *std.ArrayList(u8), len: u32) !void {
    const bytes = try output.addManyAsSlice(allocator, 4);
    std.mem.writeInt(u32, bytes[0..4], len, .little);
}

fn appendString(allocator: std.mem.Allocator, output: *std.ArrayList(u8), bytes: []const u8) !void {
    try appendLength(allocator, output, @intCast(bytes.len));
    try output.appendSlice(allocator, bytes);
}

fn takeLength(input: *[]const u8) ?usize {
    if (input.len < 4) return null;
    const len = std.mem.readInt(u32, input.*[0..4], .little);
    input.* = input.*[4..];
    return len;
}

fn takeString(input: *[]const u8) ?[]const u8 {
    const len = takeLength(input) orelse return null;
    if (len > input.len) return null;
    const result = input.*[0..len];
    input.* = input.*[len..];
    return result;
}

test "large test responses round-trip through the compressed cache" {
    const a = std.testing.allocator;
    var backend = store.MemoryArtifactStore.init(a);
    defer backend.deinit();
    const cache = backend.artifactStore();
    const key = reference(.{ .input = "large compilation" });
    var recording: Recorder = .{ .allocator = a, .loader = undefined };
    defer recording.deinit();
    const input = try a.alloc(u8, 1024 * 1024);
    defer a.free(input);
    @memset(input, ' ');
    input[0] = '{';
    input[input.len - 1] = '}';
    try recording.save(cache, key, input);
    var record = (try cache.getAlloc(a, key)).?;
    defer record.deinit();
    try std.testing.expect(record.payload.len < input.len / 2);
    var hit = (try load(a, cache, key, recording.loader)).?;
    defer hit.deinit();
    try std.testing.expectEqualSlices(u8, input, hit.bytes);
}

test "test compiler responses verify source contents and missing lookups" {
    const allocator = std.testing.allocator;
    const Loader = struct {
        contents: []const u8 = "original import",
        added: bool = false,

        fn read(context: ?*anyopaque, gpa: std.mem.Allocator, kind: []const u8, path: []const u8) json.SourceReadError!json.SourceReadResult {
            const self: *@This() = @ptrCast(@alignCast(context.?));
            if (!std.mem.eql(u8, kind, "source")) return .unsupported;
            if (std.mem.eql(u8, path, "Import.sol")) return .{ .contents = try gpa.dupe(u8, self.contents) };
            if (self.added) return .{ .contents = try gpa.dupe(u8, "newly resolved") };
            return .{ .failure = try gpa.dupe(u8, "missing") };
        }
    };
    var source: Loader = .{};
    const loader: json.SourceLoader = .{ .context = &source, .read_fn = Loader.read };
    var backend = store.MemoryArtifactStore.init(allocator);
    defer backend.deinit();
    const cache = backend.artifactStore();
    const key = reference(.{ .input = "inputs" });
    var recording: Recorder = .{ .allocator = allocator, .loader = loader };
    defer recording.deinit();
    const observer = recording.interface();
    (try observer.read(allocator, "source", "Import.sol")).deinit(allocator);
    (try observer.read(allocator, "source", "Missing.sol")).deinit(allocator);
    try recording.save(cache, key, "{}");
    var hit = (try load(allocator, cache, key, loader)).?;
    defer hit.deinit();
    try std.testing.expectEqualStrings("{}", hit.bytes);
    source.contents = "edited import";
    try std.testing.expect((try load(allocator, cache, key, loader)) == null);
    source.contents = "original import";
    source.added = true;
    try std.testing.expect((try load(allocator, cache, key, loader)) == null);
}
