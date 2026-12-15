// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

const std = @import("std");
const toml = @import("toml");
const Input = @import("input.zig");
const Skip = @import("native_test_skip.zig");
const MetadataHash = Input.MetadataHash;
const ImportRemapper = @import("solidity").libsolidity.@"interface/import_remapper";
const SolcVersion = @import("solidity").SolcVersion;

pub const config_filename = "foundry.toml";
const default_code_size_limit = std.math.maxInt(usize);

pub const Settings = struct {
    const default_libs: []const []const u8 = &.{ "lib", "node_modules" };
    pub const Endpoints = std.StringHashMapUnmanaged([]const u8);
    rpc_endpoints: Endpoints = .empty,
    test_dir: ?[]const u8 = null,
    skip: []const Skip.Pattern = &.{},
    remappings: []const []const u8 = &.{},
    libs: []const []const u8 = default_libs,
    auto_detect_remappings: bool = true,
    ignored_warnings_from: []const []const u8 = &.{},
    metadata_hash: ?MetadataHash = null,
    cbor_metadata: ?bool = null,
    evm_version: ?[]const u8 = null,
    solc_version: ?SolcVersion = null,
    optimizer_runs: ?u32 = null,
    gas_limit: ?u64 = null,
    code_size_limit: usize = default_code_size_limit,
    allow_internal_expect_revert: ?bool = null,
    legacy_assertions: bool = false,
    isolate: ?bool = null,

    fuzz_runs: ?u32 = null,
    invariant_runs: ?u32 = null,
    invariant_depth: ?u32 = null,
    invariant_fail_on_revert: ?bool = null,

    /// Strings are owned by the command's discovery arena.
    pub fn load(allocator: std.mem.Allocator, io: std.Io, root: []const u8, profile: []const u8) !Settings {
        const path = try std.Io.Dir.path.join(allocator, &.{ root, config_filename });
        const contents = std.Io.Dir.cwd().readFileAlloc(io, path, allocator, .limited(1024 * 1024 + 1)) catch |err| switch (err) {
            error.FileNotFound => return .{},
            else => return err,
        };
        return parse(allocator, contents, profile, root);
    }

    fn parse(allocator: std.mem.Allocator, contents: []const u8, profile: []const u8, project_root: []const u8) !Settings {
        var parser = toml.Parser(toml.Table).init(allocator);
        defer parser.deinit();
        var parsed = parser.parseString(contents) catch |err| switch (err) {
            error.OutOfMemory => return err,
            else => return error.InvalidFoundryTestConfig,
        };
        defer parsed.deinit();
        const root = &parsed.value;
        const profiles = child(root, "profile");
        const entry: Entries = .{ .tables = .{ child(profiles, profile), child(profiles, "default"), root } };
        const fuzz = try entry.section("fuzz");
        const invariant = try entry.section("invariant");
        var endpoints: Endpoints = .empty;
        errdefer endpoints.deinit(allocator);
        if (child(root, "rpc_endpoints")) |table| {
            var it = table.iterator();
            while (it.next()) |pair| {
                if (pair.value_ptr.* != .string) return error.InvalidFoundryTestConfig;
                try endpoints.put(allocator, try allocator.dupe(u8, pair.key_ptr.*), try allocator.dupe(u8, pair.value_ptr.string));
            }
        }
        return .{
            .rpc_endpoints = endpoints,
            .test_dir = if (try entry.string("test")) |dir| try allocator.dupe(u8, dir) else null,
            .skip = try entry.skipPatterns(allocator),
            .remappings = try entry.remappings(allocator),
            .libs = if (entry.get("libs") != null) try entry.paths(allocator, "libs", project_root) else default_libs,
            .auto_detect_remappings = try entry.boolean("auto_detect_remappings") orelse true,
            .ignored_warnings_from = try entry.paths(allocator, "ignored_warnings_from", project_root),
            .metadata_hash = if (try entry.string("bytecode_hash")) |hash| try parseMetadataHash(hash) else null,
            .cbor_metadata = try entry.boolean("cbor_metadata"),
            .evm_version = if (try entry.string("evm_version")) |target| try allocator.dupe(u8, target) else null,
            // Foundry can name an external compiler executable or a version
            // the integrated compiler cannot target. CLI flags can pin it.
            .solc_version = if (try entry.string("solc") orelse try entry.string("solc_version")) |version|
                SolcVersion.parse(version)
            else
                null,
            .optimizer_runs = try entry.unsigned(u32, "optimizer_runs"),
            .gas_limit = try entry.gasLimit(),
            .code_size_limit = try entry.unsigned(usize, "code_size_limit") orelse default_code_size_limit,
            .fuzz_runs = try fuzz.unsigned(u32, "runs"),
            .invariant_runs = try invariant.unsigned(u32, "runs"),
            .invariant_depth = try invariant.unsigned(u32, "depth"),
            .invariant_fail_on_revert = try invariant.boolean("fail_on_revert"),
            .allow_internal_expect_revert = try entry.boolean("allow_internal_expect_revert"),
            .legacy_assertions = try entry.boolean("legacy_assertions") orelse false,
            .isolate = try entry.boolean("isolate"),
        };
    }

    /// Forge gives remappings.txt priority over the active profile. Include
    /// the optional context in the key so scoped imports remain independent.
    pub fn effectiveRemappings(self: Settings, arena: std.mem.Allocator, file: ?[]const u8) !?[]const u8 {
        if (self.remappings.len == 0) return file;
        var seen: std.StringHashMapUnmanaged(void) = .empty;
        defer seen.deinit(arena);
        var merged: std.ArrayList(u8) = .empty;
        errdefer merged.deinit(arena);
        if (file) |text| {
            try merged.appendSlice(arena, text);
            var lines = Input.RemappingLines.init(text);
            while (lines.next()) |line| {
                try seen.put(arena, std.mem.sliceTo(line, '='), {});
            }
        }
        for (self.remappings) |line| {
            const key = std.mem.sliceTo(line, '=');
            if ((try seen.getOrPut(arena, key)).found_existing) continue;
            if (merged.items.len != 0 and merged.items[merged.items.len - 1] != '\n') try merged.append(arena, '\n');
            try merged.appendSlice(arena, line);
        }
        return merged.items;
    }
};

/// Forge merges method settings into each contract profile, then overlays
/// the active profile on the default profile, independently for each key.
pub const Inline = struct {
    profile: []const u8,
    contract: []const u8,
    method: []const u8 = "",

    fn value(self: Inline, comptime name: []const u8) ?[]const u8 {
        var selected: ?[]const u8 = null;
        var fallback: ?[]const u8 = null;
        for ([_][]const u8{ self.contract, self.method }) |notice| {
            var directives = std.mem.splitSequence(u8, notice, "forge-config:");
            _ = directives.next();
            while (directives.next()) |directive| {
                const text = std.mem.trimStart(u8, directive, " \t\r\n");
                const key = std.mem.sliceTo(text, '=');
                const configured_profile = std.mem.cutSuffix(u8, std.mem.trimEnd(u8, key, " \t"), "." ++ name) orelse continue;
                const raw = if (key.len == text.len) "" else std.mem.trimStart(u8, text[key.len + 1 ..], " \t");
                const token = raw[0 .. std.mem.findAny(u8, raw, " \t\r\n#") orelse raw.len];
                if (std.mem.eql(u8, configured_profile, self.profile)) {
                    selected = token;
                } else if (std.mem.eql(u8, configured_profile, "default")) {
                    fallback = token;
                }
            }
        }
        return selected orelse fallback;
    }

    pub fn count(self: Inline, comptime name: []const u8, base: u32) !u32 {
        // A zero campaign limit explicitly disables these tests in oksolc.
        if (base == 0) return 0;
        const text = self.value(name) orelse return base;
        return std.fmt.parseInt(u32, text, 0) catch return error.InvalidInlineCount;
    }

    pub fn boolean(self: Inline, comptime name: []const u8) ?bool {
        const text = self.value(name) orelse return null;
        if (std.mem.eql(u8, text, "true")) return true;
        if (std.mem.eql(u8, text, "false")) return false;
        return null;
    }
};

pub fn inlineBool(notice: []const u8, profile: []const u8, comptime name: []const u8) ?bool {
    const config: Inline = .{ .contract = notice, .profile = profile };
    return config.boolean(name);
}

test "inline fuzz counts merge profiles by key and reject invalid integers" {
    var config: Inline = .{
        .profile = "ci",
        .contract = "forge-config: ci.fuzz.runs = 1_000 forge-config: default.fuzz.runs=5",
        .method = "forge-config: default.fuzz.runs=2",
    };
    try std.testing.expectEqual(1000, try config.count("fuzz.runs", 7));
    config.profile = "other";
    try std.testing.expectEqual(2, try config.count("fuzz.runs", 7));
    config.method = "forge-config: other.fuzz.runs = 0x10 # hex";
    try std.testing.expectEqual(16, try config.count("fuzz.runs", 7));
    try std.testing.expectEqual(0, try config.count("fuzz.runs", 0));
    for ([_][]const u8{ "-1", "4294967296", "true", "", "1.5" }) |invalid| {
        var text: [96]u8 = undefined;
        config.method = try std.mem.print(&text, "forge-config: other.fuzz.runs = {s}", .{invalid});
        try std.testing.expectError(error.InvalidInlineCount, config.count("fuzz.runs", 7));
    }
}

pub fn parseMetadataHash(value: []const u8) !MetadataHash {
    return std.meta.stringToEnum(MetadataHash, value) orelse error.InvalidTestMetadataHash;
}

pub fn environmentBool(value: []const u8) ?bool {
    if (std.ascii.eqlIgnoreCase(value, "true") or std.mem.eql(u8, value, "1")) return true;
    if (std.ascii.eqlIgnoreCase(value, "false") or std.mem.eql(u8, value, "0")) return false;
    return null;
}

pub fn isolationMode(enable: bool, disable: bool, environment: ?[]const u8, configured: ?bool) !bool {
    if (enable and disable) return error.ConflictingIsolationOptions;
    if (enable or disable) return enable;
    if (environment) |value| return environmentBool(value) orelse error.InvalidIsolationSetting;
    return configured orelse true;
}

test "transaction isolation honors flags, environment, profiles and inline settings" {
    const expect = std.testing.expect;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const config = try Settings.parse(arena.allocator(), "[profile.default]\nisolate = true\n[profile.ci]\nisolate = false\n", "ci", ".");
    try expect(try isolationMode(false, false, null, null));
    try expect(!try isolationMode(false, false, null, config.isolate));
    try expect(try isolationMode(false, false, "true", config.isolate));
    try expect(!try isolationMode(false, true, "true", true));
    try std.testing.expectError(error.InvalidIsolationSetting, isolationMode(false, false, "maybe", null));
    try std.testing.expectError(error.ConflictingIsolationOptions, isolationMode(true, true, null, null));
    try expect(!inlineBool("forge-config: default.isolate = true forge-config: ci.isolate = false", "ci", "isolate").?);
}

fn child(table: ?*const toml.Table, name: []const u8) ?*const toml.Table {
    const value = (table orelse return null).get(name) orelse return null;
    return if (value == .table) value.table else null;
}

const Entries = struct {
    // Foundry overlays the selected profile on default and top-level settings.
    tables: [3]?*const toml.Table,

    fn section(self: Entries, name: []const u8) !Entries {
        var result: Entries = .{ .tables = @splat(null) };
        for (self.tables, &result.tables) |parent, *slot| {
            const value = (parent orelse continue).get(name) orelse continue;
            if (value != .table) return error.InvalidFoundryTestConfig;
            slot.* = value.table;
        }
        return result;
    }

    fn get(self: Entries, name: []const u8) ?toml.Value {
        for (self.tables) |table| {
            if ((table orelse continue).get(name)) |value| return value;
        }
        return null;
    }

    fn unsigned(self: Entries, comptime T: type, name: []const u8) !?T {
        const value = self.get(name) orelse return null;
        if (value != .integer) return error.InvalidFoundryTestConfig;
        return std.math.cast(T, value.integer) orelse error.InvalidFoundryTestConfig;
    }

    fn gasLimit(self: Entries) !?u64 {
        const limit = self.get("gas_limit") orelse return null;
        if (limit != .string) return self.unsigned(u64, "gas_limit");
        // Foundry also accepts quoted decimal limits. The engine's block
        // environment and --gas-limit both cap the budget at 2^63 - 1.
        if (std.ascii.eqlIgnoreCase(limit.string, "max")) return std.math.maxInt(i64);
        if (std.mem.findScalar(u8, limit.string, '_') != null) return error.InvalidFoundryTestConfig;
        return std.fmt.parseInt(u64, limit.string, 10) catch return error.InvalidFoundryTestConfig;
    }

    fn string(self: Entries, name: []const u8) !?[]const u8 {
        const value = self.get(name) orelse return null;
        return if (value == .string) value.string else error.InvalidFoundryTestConfig;
    }

    fn skipPatterns(self: Entries, arena: std.mem.Allocator) ![]const Skip.Pattern {
        const value = self.get("skip") orelse return &.{};
        if (value != .array) return error.InvalidFoundryTestConfig;
        const result = try arena.alloc(Skip.Pattern, value.array.items.len);
        for (value.array.items, result) |item, *pattern| {
            if (item != .string) return error.InvalidFoundryTestConfig;
            pattern.* = try Skip.Pattern.parse(arena, try arena.dupe(u8, item.string));
        }
        return result;
    }

    fn remappings(self: Entries, arena: std.mem.Allocator) ![]const []const u8 {
        const value = self.get("remappings") orelse return &.{};
        if (value != .array) return error.InvalidFoundryTestConfig;
        const result = try arena.alloc([]const u8, value.array.items.len);
        for (value.array.items, result) |item, *line| {
            if (item != .string) return error.InvalidFoundryTestConfig;
            const text = std.mem.trim(u8, item.string, " \t");
            const mapping = ImportRemapper.parseRemapping(text) orelse return error.InvalidFoundryTestConfig;
            if (mapping.target.len == 0 or std.mem.findAny(u8, text, "\r\n\x00") != null)
                return error.InvalidFoundryTestConfig;
            // Foundry adds a separator to directory targets, including ones
            // that have not been installed yet.
            line.* = if (std.mem.endsWith(u8, mapping.target, "/") or std.mem.endsWith(u8, mapping.target, ".sol"))
                try arena.dupe(u8, text)
            else
                try std.mem.concat(arena, u8, &.{ text, "/" });
        }
        return result;
    }

    fn paths(self: Entries, arena: std.mem.Allocator, name: []const u8, root: []const u8) ![]const []const u8 {
        const value = self.get(name) orelse return &.{};
        if (value != .array) return error.InvalidFoundryTestConfig;
        const paths_list = try arena.alloc([]const u8, value.array.items.len);
        for (value.array.items, paths_list) |item, *path| {
            if (item != .string) return error.InvalidFoundryTestConfig;
            if (std.mem.eql(u8, name, "libs") and
                (item.string.len == 0 or std.mem.findAny(u8, item.string, "\x00\r\n") != null))
                return error.InvalidFoundryTestConfig;
            path.* = try std.Io.Dir.path.resolveAlloc(arena, &.{ root, item.string });
        }
        return paths_list;
    }

    fn boolean(self: Entries, name: []const u8) !?bool {
        const value = self.get(name) orelse return null;
        return if (value == .boolean) value.boolean else error.InvalidFoundryTestConfig;
    }
};

test "native tests use compiler settings and discovery path from the default Foundry profile" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const settings = try Settings.parse(arena.allocator(),
        \\test = "tests"
        \\[profile.default]
        \\test = "src/test"
        \\bytecode_hash = "none"
        \\solc = "0.8.36"
        \\cbor_metadata = true
        \\evm_version = "cancun"
        \\optimizer_runs = 254
        \\[profile.production]
        \\bytecode_hash = "ipfs"
    , "default", ".");
    try std.testing.expectEqualStrings("src/test", settings.test_dir.?);
    try std.testing.expectEqual(.none, settings.metadata_hash.?);
    try std.testing.expect(settings.cbor_metadata.?);
    try std.testing.expectEqualStrings("cancun", settings.evm_version.?);
    try std.testing.expectEqual(@as(u32, 254), settings.optimizer_runs.?);
    try std.testing.expectEqual(SolcVersion.parse("0.8.36").?, settings.solc_version.?);
}

test "Foundry gas limits accept integers and quoted decimal budgets" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const config =
        \\gas_limit = 1
        \\[profile.default]
        \\gas_limit = 30_000_000
        \\[profile.ci]
        \\gas_limit = "40000000"
        \\[profile.large]
        \\gas_limit = "max"
    ;
    try std.testing.expectEqual(30_000_000, (try Settings.parse(a, config, "other", ".")).gas_limit.?);
    try std.testing.expectEqual(40_000_000, (try Settings.parse(a, config, "ci", ".")).gas_limit.?);
    try std.testing.expectEqual(std.math.maxInt(i64), (try Settings.parse(a, config, "large", ".")).gas_limit.?);
    for ([_][]const u8{ "-1", "false", "1.5", "'-2'", "'30_000'", "'18446744073709551616'" }) |invalid| {
        const contents = try a.print("gas_limit = {s}", .{invalid});
        try std.testing.expectError(error.InvalidFoundryTestConfig, Settings.parse(a, contents, "default", "."));
    }
}

test "Foundry remappings preserve contexts and give remappings.txt priority" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const config =
        \\[profile.default]
        \\remappings = ["pkg/=vendor/default", "test/:pkg/=vendor/local/", "A.sol=src/A.sol"]
        \\[profile.ci]
        \\remappings = ["pkg/=vendor/ci/", "pkg/=ignored/"]
        \\[profile.empty]
        \\remappings = []
    ;
    const inherited = try Settings.parse(a, config, "other", ".");
    try std.testing.expectEqualStrings("pkg/=vendor/default/\ntest/:pkg/=vendor/local/\nA.sol=src/A.sol", (try inherited.effectiveRemappings(a, null)).?);
    const file = " x/=x/ \r\npkg/=lib/";
    try std.testing.expectEqualStrings(file ++ "\ntest/:pkg/=vendor/local/\nA.sol=src/A.sol", (try inherited.effectiveRemappings(a, file)).?);
    const ci = try Settings.parse(a, config, "ci", ".");
    try std.testing.expectEqualStrings("pkg/=vendor/ci/", (try ci.effectiveRemappings(a, null)).?);
    const empty = try Settings.parse(a, config, "empty", ".");
    try std.testing.expect(try empty.effectiveRemappings(a, null) == null);
    for ([_][]const u8{ "1", "[1]", "['bad']", "['=src/']", "['pkg/=']", "[\"x/=y/\\na/=b/\"]" }) |invalid| {
        const contents = try a.print("remappings = {s}", .{invalid});
        try std.testing.expectError(error.InvalidFoundryTestConfig, Settings.parse(a, contents, "default", "."));
    }
}

test "invariant settings merge by key and validate counts and flags" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const config =
        \\[invariant]
        \\runs = 5
        \\depth = 2
        \\fail_on_revert = true
        \\[profile.default.invariant]
        \\runs = 3
        \\[profile.ci.invariant]
        \\depth = 7
        \\fail_on_revert = false
    ;
    const defaults = try Settings.parse(arena.allocator(), config, "default", ".");
    try std.testing.expectEqual(@as(u32, 3), defaults.invariant_runs.?);
    try std.testing.expectEqual(@as(u32, 2), defaults.invariant_depth.?);
    try std.testing.expect(defaults.invariant_fail_on_revert.?);
    const ci = try Settings.parse(arena.allocator(), config, "ci", ".");
    try std.testing.expectEqual(@as(u32, 3), ci.invariant_runs.?);
    try std.testing.expectEqual(@as(u32, 7), ci.invariant_depth.?);
    try std.testing.expect(!ci.invariant_fail_on_revert.?);
    for ([_][]const u8{ "depth = -1", "runs = 4294967296", "fail_on_revert = 1" }) |invalid| {
        const contents = try arena.allocator().print("[invariant]\n{s}", .{invalid});
        try std.testing.expectError(error.InvalidFoundryTestConfig, Settings.parse(arena.allocator(), contents, "default", "."));
    }
}

test "fuzz runs inherit from the default profile and allow a profile override" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const config = "[profile.default.fuzz]\nruns = 7\n[profile.ci.fuzz]\nruns = 512\n";
    for ([_][]const u8{ "default", "ci", "other" }, [_]u32{ 7, 512, 7 }) |profile, expected| {
        const settings = try Settings.parse(arena.allocator(), config, profile, ".");
        try std.testing.expectEqual(expected, settings.fuzz_runs.?);
    }
}
