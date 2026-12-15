// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

//! Read-only resources a local suite can use, beyond its EVM world.
const std = @import("std");
const artifacts = @import("native_test_artifacts.zig");
const custom_errors = @import("native_test_errors.zig");
const Progress = @import("native_test_progress.zig").Progress;
const contained = @import("project_sources.zig").pathContainedBy;

pub const Query = union(enum) {
    catalog,
    artifact: struct { source: []const u8, name: []const u8 },
};

pub const Readiness = struct {
    ready: std.Io.Event = .unset,
    failed: std.atomic.Value(bool) = .init(false),

    pub fn signal(self: *Readiness, io: std.Io, success: bool) void {
        self.failed.store(!success, .release);
        self.ready.set(io);
    }
};

/// Early workers give up execution capacity before a resource wait. This
/// runs outside the service mutex, which protects the project's shared loader.
pub const WorkerLease = struct {
    io: std.Io,
    readiness: *Readiness,
    slots: *std.Io.Semaphore,
    progress: ?*Progress,

    pub fn acquire(self: *const WorkerLease) void {
        self.slots.waitUncancelable(self.io);
        if (self.progress) |progress| progress.workerStart();
    }

    pub fn release(self: *const WorkerLease) void {
        if (self.progress) |progress| progress.workerStop();
        self.slots.post(self.io);
    }

    pub fn check(self: *const WorkerLease) error{TestCompilationFailed}!void {
        if (self.readiness.failed.load(.acquire)) return error.TestCompilationFailed;
    }

    fn waitForResources(self: *const WorkerLease) !void {
        if (!self.readiness.ready.isSet()) {
            self.release();
            self.readiness.ready.waitUncancelable(self.io);
            self.acquire();
        }
        try self.check();
    }
};

pub const Services = struct {
    arena: std.heap.ArenaAllocator,
    io: std.Io,
    project_root: []const u8,
    read_paths: []const []const u8,
    context: *anyopaque,
    compile: *const fn (*anyopaque, std.mem.Allocator, Query) anyerror![]u8,
    read: *const fn (*anyopaque, std.mem.Allocator, []const u8) anyerror![]u8,
    // A preloaded catalog borrows the owning test command's compiler response.
    catalog: ?artifacts.Catalog = null,
    error_index: ?custom_errors.Index = null,
    compiled: std.AutoHashMapUnmanaged(*const artifacts.Artifact, *const artifacts.Artifact) = .empty,
    files: std.StringHashMapUnmanaged([]const u8) = .empty,
    // Cache entries keep stable arena-owned bytes. Serialize loader and compiler misses.
    mutex: std.Io.Mutex = .init,

    pub fn deinit(self: *Services) void {
        self.arena.deinit();
    }

    pub fn projectPath(self: *const Services, allocator: std.mem.Allocator, path: []const u8) ![]const u8 {
        if (path.len == 0 or path.len > 16 * 1024 or std.mem.findScalar(u8, path, 0) != null)
            return error.InvalidTestFilePath;
        const absolute = try std.Io.Dir.path.resolveAlloc(allocator, &.{ self.project_root, path });
        errdefer allocator.free(absolute);
        if (!contained(self.project_root, absolute)) return error.TestFileReadDenied;
        return absolute;
    }

    pub fn checkReadPath(self: *const Services, absolute: []const u8) !void {
        for (self.read_paths) |allowed| {
            if (contained(allowed, absolute)) return;
        }
        return error.TestFileReadDenied;
    }

    pub fn file(self: *Services, absolute: []const u8, lease: ?*const WorkerLease) ![]const u8 {
        try self.checkReadPath(absolute);
        if (lease) |worker| try worker.waitForResources();
        try self.mutex.lock(self.io);
        defer self.mutex.unlock(self.io);
        if (self.files.get(absolute)) |contents| return contents;
        const allocator = self.arena.allocator();
        const contents = try self.read(self.context, allocator, absolute);
        try self.files.put(allocator, try allocator.dupe(u8, absolute), contents);
        return contents;
    }

    fn loadCatalog(self: *Services) !artifacts.Catalog {
        if (self.catalog) |catalog| return catalog;
        const allocator = self.arena.allocator();
        const json = try self.compile(self.context, allocator, .catalog);
        const document = try parseCompilation(allocator, json);
        self.catalog = try artifacts.Catalog.init(allocator, &document);
        return self.catalog.?;
    }

    pub fn errorDefinition(self: *Services, selector: u32, lease: ?*const WorkerLease) !?custom_errors.Definition {
        if (lease) |worker| try worker.waitForResources();
        try self.mutex.lock(self.io);
        defer self.mutex.unlock(self.io);
        if (self.error_index == null) {
            const catalog = try self.loadCatalog();
            self.error_index = try custom_errors.indexCatalog(self.arena.allocator(), catalog);
        }
        return self.error_index.?.get(selector) orelse null;
    }

    pub fn code(self: *Services, allocator: std.mem.Allocator, reference: []const u8, runtime: bool, lease: ?*const WorkerLease) ![]u8 {
        if (std.mem.endsWith(u8, reference, ".json")) {
            const JsonArtifact = struct {
                bytecode: artifacts.Bytecode = .{},
                deployedBytecode: artifacts.Bytecode = .{},
            };
            const absolute = try self.projectPath(allocator, reference);
            defer allocator.free(absolute);
            var parsed = std.json.parseFromSlice(JsonArtifact, allocator, try self.file(absolute, lease), .{ .ignore_unknown_fields = true }) catch |err| {
                if (err == error.OutOfMemory) return err;
                return error.InvalidTestArtifact;
            };
            defer parsed.deinit();
            return decode(allocator, if (runtime) parsed.value.deployedBytecode else parsed.value.bytecode);
        }
        if (lease) |worker| try worker.waitForResources();
        try self.mutex.lock(self.io);
        defer self.mutex.unlock(self.io);
        const catalog = try self.loadCatalog();
        const record = try catalog.lookup(reference);
        const artifact = self.compiled.get(record.artifact) orelse compiled: {
            const scratch = self.arena.allocator();
            const json = try self.compile(self.context, scratch, .{ .artifact = .{ .source = record.source, .name = record.name } });
            const document = try parseCompilation(scratch, json);
            const contracts = document.contracts.map.get(record.source) orelse return error.UnknownTestArtifact;
            const result = contracts.map.getPtr(record.name) orelse return error.UnknownTestArtifact;
            try self.compiled.put(scratch, record.artifact, result);
            break :compiled result;
        };
        return decode(allocator, if (runtime) artifact.evm.deployedBytecode else artifact.evm.bytecode);
    }
};

fn parseCompilation(allocator: std.mem.Allocator, data: []const u8) !artifacts.Compilation {
    const document = try std.json.parseFromSliceLeaky(artifacts.Compilation, allocator, data, .{ .ignore_unknown_fields = true });
    for (document.errors) |item| {
        if (item.isError()) return error.TestArtifactCompilationFailed;
    }
    return document;
}

fn decode(allocator: std.mem.Allocator, code: artifacts.Bytecode) ![]u8 {
    if (code.linkReferences.map.count() != 0) return error.UnlinkedTestArtifact;
    const object = if (std.mem.startsWith(u8, code.object, "0x")) code.object[2..] else code.object;
    if (object.len == 0) return error.TestArtifactHasNoCode;
    const data = try allocator.alloc(u8, object.len / 2);
    errdefer allocator.free(data);
    _ = std.fmt.hexToBytes(data, object) catch return error.InvalidTestArtifact;
    return data;
}
