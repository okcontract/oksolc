// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

const std = @import("std");
const Host = @import("okevm").TestHost;

pub const Mocks = struct {
    entries: std.ArrayList(Entry) = .empty,
    first: usize = 0,

    const Entry = struct {
        target: u160,
        value: ?u256,
        bytes: []u8,
        prefix_len: usize,
        reverted: bool,
    };

    pub const Checkpoint = struct { first: usize, len: usize };

    pub fn checkpoint(self: *const Mocks) Checkpoint {
        return .{ .first = self.first, .len = self.entries.items.len };
    }

    pub fn restore(self: *Mocks, allocator: std.mem.Allocator, mark: Checkpoint) void {
        for (self.entries.items[mark.len..]) |entry| allocator.free(entry.bytes);
        self.entries.items.len = mark.len;
        self.first = mark.first;
    }

    pub fn deinit(self: *Mocks, allocator: std.mem.Allocator) void {
        self.restore(allocator, .{ .first = 0, .len = 0 });
        self.entries.deinit(allocator);
    }

    pub fn clear(self: *Mocks) void {
        // Keep earlier entries available until the fixture checkpoint is restored.
        self.first = self.entries.items.len;
    }

    pub fn add(self: *Mocks, allocator: std.mem.Allocator, target: u160, value: ?u256, data: []const u8, output: []const u8, reverted: bool) !void {
        const bytes = try std.mem.concat(allocator, u8, &.{ data, output });
        errdefer allocator.free(bytes);
        try self.entries.append(allocator, .{ .target = target, .value = value, .bytes = bytes, .prefix_len = data.len, .reverted = reverted });
    }

    pub fn response(self: *const Mocks, call: Host.CallEntry) ?Host.CallResponse {
        const target = call.target orelse return null;
        var matched: ?Entry = null;
        var index = self.entries.items.len;
        while (index > self.first) {
            index -= 1;
            const entry = self.entries.items[index];
            if (entry.target != target or !std.mem.startsWith(u8, call.data, entry.bytes[0..entry.prefix_len])) continue;
            if (entry.value) |value| if (call.value != value) continue;
            if (matched) |current| {
                if (entry.prefix_len < current.prefix_len) continue;
                if (entry.prefix_len == current.prefix_len and (entry.value == null or current.value != null)) continue;
            }
            matched = entry;
        }
        const entry = matched orelse return null;
        return .{ .data = entry.bytes[entry.prefix_len..], .reverted = entry.reverted };
    }
};
