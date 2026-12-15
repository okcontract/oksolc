// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

//! Foundry skip patterns filter compilation roots. The compiler can still
//! load a skipped file when another source imports it.
const std = @import("std");
const project = @import("project_sources.zig");

const ByteSet = std.bit_set.Static(256);
const Token = union(enum) {
    literal: u8,
    any,
    star,
    directories,
    class: *const ByteSet,
    open,
    alternative,
    close,
};

pub const Pattern = struct {
    text: []const u8,
    tokens: []const Token,
    depth: usize,

    pub fn parse(arena: std.mem.Allocator, input: []const u8) !Pattern {
        const text = std.mem.cutPrefix(u8, input, "./") orelse input;
        if (std.mem.findAny(u8, text, "*?[{}\\") == null)
            return .{ .text = input, .tokens = &.{}, .depth = 0 };
        var tokens: std.ArrayList(Token) = .empty;
        errdefer tokens.deinit(arena);
        var depth: usize = 0;
        var max_depth: usize = 0;
        var i: usize = 0;
        while (i < text.len) : (i += 1) {
            const token: Token = switch (text[i]) {
                '\\' => escaped: {
                    i += 1;
                    if (i == text.len) return error.InvalidFoundryTestConfig;
                    break :escaped .{ .literal = text[i] };
                },
                '?' => .any,
                '*' => star: {
                    if ((i == 0 or text[i - 1] == '/') and std.mem.startsWith(u8, text[i..], "**/")) {
                        i += 2;
                        break :star .directories;
                    }
                    break :star .star;
                },
                '[' => .{ .class = try parseClass(arena, text, &i) },
                '{' => group: {
                    depth += 1;
                    if (depth > 64) return error.InvalidFoundryTestConfig;
                    max_depth = @max(max_depth, depth);
                    break :group .open;
                },
                ',' => if (depth != 0) .alternative else .{ .literal = ',' },
                '}' => group: {
                    if (depth == 0) return error.InvalidFoundryTestConfig;
                    depth -= 1;
                    break :group .close;
                },
                else => .{ .literal = text[i] },
            };
            try tokens.append(arena, token);
        }
        if (depth != 0) return error.InvalidFoundryTestConfig;
        return .{ .text = input, .tokens = tokens.items, .depth = max_depth };
    }

    fn parseClass(arena: std.mem.Allocator, text: []const u8, index: *usize) !*const ByteSet {
        const set = try arena.create(ByteSet);
        set.* = .empty;
        var i = index.* + 1;
        const negated = i < text.len and (text[i] == '!' or text[i] == '^');
        if (negated) i += 1;
        const first = i;
        while (i < text.len) : (i += 1) {
            if (text[i] == ']' and i > first) {
                index.* = i;
                if (negated) set.toggleAll();
                return set;
            }
            if (i + 2 < text.len and text[i + 1] == '-' and text[i + 2] != ']') {
                if (text[i + 2] < text[i]) return error.InvalidFoundryTestConfig;
                for (text[i]..@as(usize, text[i + 2]) + 1) |byte| set.set(byte);
                i += 2;
            } else set.set(text[i]);
        }
        return error.InvalidFoundryTestConfig;
    }

    // Each flag marks a path prefix matched by the tokens so far. Save the
    // input and accumulated results of a brace group instead of expanding
    // every combination or backtracking through wildcard choices.
    fn matches(self: Pattern, path: []const u8, storage: []bool) bool {
        const width = path.len + 1;
        const prefixes = storage[0..width];
        @memset(prefixes, false);
        prefixes[0] = true;
        var level: usize = width;
        for (self.tokens) |token| switch (token) {
            .star, .directories => {
                const first = std.mem.findScalar(bool, prefixes, true) orelse continue;
                for (path[first..], prefixes[first + 1 ..]) |byte, *end| {
                    if (token == .star or byte == '/') end.* = true;
                }
            },
            .open => {
                @memcpy(storage[level..][0..width], prefixes);
                @memset(storage[level + width ..][0..width], false);
                level += 2 * width;
            },
            .alternative, .close => {
                const merged = storage[level - width .. level];
                for (merged, prefixes) |*out, matched| out.* = out.* or matched;
                if (token == .alternative) {
                    @memcpy(prefixes, storage[level - 2 * width ..][0..width]);
                } else {
                    @memcpy(prefixes, merged);
                    level -= 2 * width;
                }
            },
            .literal, .any, .class => {
                var i = path.len;
                while (i > 0) : (i -= 1) {
                    prefixes[i] = prefixes[i - 1] and switch (token) {
                        .literal => |c| c == path[i - 1],
                        .class => |set| set.isSet(path[i - 1]),
                        .any => true,
                        else => unreachable,
                    };
                }
                prefixes[0] = false;
            },
        };
        return prefixes[path.len];
    }
};

pub fn filter(arena: std.mem.Allocator, patterns: []const Pattern, root: []const u8, cwd: []const u8, paths: []const []const u8) ![]const []const u8 {
    if (patterns.len == 0) return paths;
    var kept: std.ArrayList([]const u8) = .empty;
    errdefer kept.deinit(arena);
    var storage: std.ArrayList(bool) = .empty;
    defer storage.deinit(arena);
    next: for (paths) |path| {
        const absolute = try std.Io.Dir.path.resolveAlloc(arena, &.{ cwd, path });
        defer arena.free(absolute);
        const relative = if (project.pathContainedBy(root, absolute))
            std.mem.trimStart(u8, absolute[root.len..], "/\\")
        else
            absolute;
        std.mem.replaceScalar(u8, absolute, '\\', '/');
        const filename = std.Io.Dir.path.basename(absolute);
        for (patterns) |pattern| {
            if (std.mem.find(u8, filename, pattern.text) != null) continue :next;
            if (pattern.tokens.len == 0) {
                const literal = std.mem.cutPrefix(u8, pattern.text, "./") orelse pattern.text;
                if (std.mem.eql(u8, relative, literal) or std.mem.eql(u8, absolute, literal)) continue :next;
                continue;
            }
            try storage.resize(arena, (absolute.len + 1) * (1 + 2 * pattern.depth));
            if (pattern.matches(relative, storage.items) or pattern.matches(absolute, storage.items)) continue :next;
        }
        try kept.append(arena, path);
    }
    return kept.items;
}

test "skip globs match paths, filename fragments and recursive directory components" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const patterns = [_]Pattern{
        try Pattern.parse(a, "./test/**/Foo.t.sol"),
        try Pattern.parse(a, "test/{a,b{1,2}}/[!Z]ar?.sol"),
        try Pattern.parse(a, "/project/test/absolute.sol"),
        try Pattern.parse(a, "Legacy"),
        try Pattern.parse(a, "*.s.sol"),
    };
    const kept = try filter(a, &patterns, "/project", "/project/test", &.{
        "Foo.t.sol",  "a/b/Foo.t.sol", "a/FooFoo.t.sol",   "b1/Bar1.sol",    "b2/Zar1.sol",
        "a/Barx.sol", "absolute.sol",  "MyLegacyTest.sol", "x/script.s.sol",
    });
    try std.testing.expectEqual(2, kept.len);
    try std.testing.expectEqualStrings("a/FooFoo.t.sol", kept[0]);
    try std.testing.expectEqualStrings("b2/Zar1.sol", kept[1]);
    for ([_][]const u8{ "abc\\", "[a", "[z-a]", "{x,y", "x}" }) |invalid|
        try std.testing.expectError(error.InvalidFoundryTestConfig, Pattern.parse(a, invalid));
}
