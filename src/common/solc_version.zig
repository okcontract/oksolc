// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

const std = @import("std");

/// Ordered compatibility targets. The `0.8` discriminants are the patch
/// numbers stored in metadata. `0.9.0-pre.1` sorts after every `0.8` target
/// and is not the default.
pub const SolcVersion = enum(u8) {
    v0_8_36 = 36,
    v0_8_37 = 37,
    v0_8_38 = 38,
    v0_8_39 = 39,
    v0_9_0_pre_1 = 90,

    pub const default: SolcVersion = .v0_8_39;

    pub fn atLeast(self: SolcVersion, minimum: SolcVersion) bool {
        return @backingInt(self) >= @backingInt(minimum);
    }

    pub fn isPrerelease(self: SolcVersion) bool {
        return self == .v0_9_0_pre_1;
    }

    pub fn parse(text: []const u8) ?SolcVersion {
        for (std.enums.values(SolcVersion)) |version| {
            if (std.mem.eql(u8, text, version.number())) return version;
        }
        return null;
    }

    pub fn number(self: SolcVersion) []const u8 {
        return switch (self) {
            .v0_8_36 => "0.8.36",
            .v0_8_37 => "0.8.37",
            .v0_8_38 => "0.8.38",
            .v0_8_39 => "0.8.39",
            .v0_9_0_pre_1 => "0.9.0-pre.1",
        };
    }

    pub fn metadataVersion(self: SolcVersion) []const u8 {
        return switch (self) {
            .v0_8_36 => "0.8.36+commit.8a079791",
            .v0_8_37 => "0.8.37+commit.f401782d",
            .v0_8_38 => "0.8.38+commit.1835d247",
            .v0_8_39 => "0.8.39+commit.ce47f2c8",
            .v0_9_0_pre_1 => "0.9.0-pre.1+commit.91c99213",
        };
    }

    pub fn compactBytes(self: SolcVersion) [3]u8 {
        return switch (self) {
            .v0_8_36, .v0_8_37, .v0_8_38, .v0_8_39 => .{ 0, 8, @backingInt(self) },
            // solc's 0.9.0-pre.1 metadata uses the 0.9.0 version triple.
            .v0_9_0_pre_1 => .{ 0, 9, 0 },
        };
    }
};

test "Solidity 0.9 pre-release sorts after 0.8 and keeps release metadata" {
    try std.testing.expectEqual(SolcVersion.v0_9_0_pre_1, SolcVersion.parse("0.9.0-pre.1").?);
    try std.testing.expect(SolcVersion.parse("0.9.0") == null);
    try std.testing.expect(SolcVersion.v0_9_0_pre_1.atLeast(.v0_8_39));
    try std.testing.expect(!SolcVersion.v0_8_39.atLeast(.v0_9_0_pre_1));
    try std.testing.expect(SolcVersion.v0_9_0_pre_1.isPrerelease());
    try std.testing.expect(!SolcVersion.default.isPrerelease());
    try std.testing.expectEqualStrings("0.9.0-pre.1", SolcVersion.v0_9_0_pre_1.number());
    try std.testing.expectEqualStrings("0.9.0-pre.1+commit.91c99213", SolcVersion.v0_9_0_pre_1.metadataVersion());
    try std.testing.expectEqualSlices(u8, &.{ 0, 9, 0 }, &SolcVersion.v0_9_0_pre_1.compactBytes());
    try std.testing.expectEqualSlices(u8, &.{ 0, 8, 39 }, &SolcVersion.v0_8_39.compactBytes());
}
