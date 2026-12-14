// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

const std = @import("std");
const Terminal = std.Io.Terminal;

// Set once at CLI startup, before any compiler or test workers start.
var stdout_mode: Terminal.Mode = .no_color;
var stderr_mode: Terminal.Mode = .no_color;

pub fn configure(init: std.process.Init) !void {
    const no_color: []const u8 = init.environ_map.get("NO_COLOR") orelse "";
    const plain = no_color.len != 0 or
        std.mem.eql(u8, init.environ_map.get("TERM") orelse "", "dumb");
    stdout_mode = try .detect(init.io, .stdout(), plain, false);
    stderr_mode = try .detect(init.io, .stderr(), plain, false);
}

pub fn stdout(writer: *std.Io.Writer) Terminal {
    return .{ .writer = writer, .mode = stdout_mode };
}

pub fn stderr(writer: *std.Io.Writer) Terminal {
    return .{ .writer = writer, .mode = stderr_mode };
}

pub fn styled(term: Terminal, color: Terminal.Color, comptime format: []const u8, args: anytype) !void {
    try term.setColor(color);
    try term.writer.print(format, args);
    try term.setColor(.reset);
}

pub fn message(io: std.Io, color: Terminal.Color, label: []const u8, comptime format: []const u8, args: anytype) !void {
    var buffer: [1024]u8 = undefined;
    const locked = try io.lockStderr(&buffer, stderr_mode);
    defer io.unlockStderr();
    const term = locked.terminal();
    try styled(term, color, "{s}", .{label});
    try term.writer.print("  " ++ format ++ "\n", args);
    try term.writer.flush();
}

pub fn fail(io: std.Io, comptime format: []const u8, args: anytype) !noreturn {
    try message(io, .red, "Error", format, args);
    return error.DiagnosticReported;
}

pub fn elapsed(duration: std.Io.Duration) Elapsed {
    return .{ .seconds = @intCast(@max(0, duration.toSeconds())) };
}

const Elapsed = struct {
    seconds: u64,

    pub fn format(self: Elapsed, writer: *std.Io.Writer) std.Io.Writer.Error!void {
        const hours = self.seconds / 3600;
        if (hours != 0) try writer.print("{d:0>2}:", .{hours});
        try writer.print("{d:0>2}:{d:0>2}", .{ self.seconds / 60 % 60, self.seconds % 60 });
    }
};

test "elapsed time uses whole seconds and adds hours when needed" {
    try std.testing.expectFmt("00:00", "{f}", .{elapsed(.fromMilliseconds(999))});
    try std.testing.expectFmt("01:07", "{f}", .{elapsed(.fromMilliseconds(67_149))});
    try std.testing.expectFmt("59:59", "{f}", .{elapsed(.fromSeconds(3599))});
    try std.testing.expectFmt("01:00:00", "{f}", .{elapsed(.fromSeconds(3600))});
    try std.testing.expectFmt("100:01:02", "{f}", .{elapsed(.fromSeconds(360_062))});
}

/// Keep user-controlled names, revert reasons and console strings on their own line.
pub fn text(value: []const u8) Text {
    return .{ .bytes = value };
}

const Text = struct {
    bytes: []const u8,

    // Consume printable UTF-8 as whole code points. A continuation byte can
    // share its value with a C1 control. Escape unsafe input byte by byte.
    fn printableSequenceLen(bytes: []const u8) usize {
        if (std.ascii.isAscii(bytes[0])) return if (std.ascii.isControl(bytes[0])) 0 else 1;
        const width = std.unicode.utf8ByteSequenceLength(bytes[0]) catch return 0;
        if (width > bytes.len) return 0;
        const codepoint = switch (width) {
            2 => std.unicode.utf8Decode2(bytes[0..2].*) catch return 0,
            3 => std.unicode.utf8Decode3(bytes[0..3].*) catch return 0,
            4 => std.unicode.utf8Decode4(bytes[0..4].*) catch return 0,
            else => unreachable,
        };
        return switch (codepoint) {
            // C1 controls, line separators and bidirectional formatting.
            0x80...0x9f, 0x061c, 0x200e, 0x200f, 0x2028...0x202e, 0x2066...0x2069 => 0,
            else => width,
        };
    }

    pub fn format(self: Text, writer: *std.Io.Writer) std.Io.Writer.Error!void {
        var start: usize = 0;
        var i: usize = 0;
        while (i < self.bytes.len) {
            const width = printableSequenceLen(self.bytes[i..]);
            if (width != 0) {
                i += width;
                continue;
            }
            try writer.writeAll(self.bytes[start..i]);
            try writer.print("\\x{x:0>2}", .{self.bytes[i]});
            i += 1;
            start = i;
        }
        try writer.writeAll(self.bytes[start..]);
    }
};

test "terminal text keeps printable Unicode and escapes controls and malformed UTF-8" {
    try std.testing.expectFmt("lib/数学/Δ.sol", "{f}", .{text("lib/数学/Δ.sol")});
    try std.testing.expectFmt("\\x00\\x09\\x0a\\x0d\\x1b\\x7f", "{f}", .{text("\x00\t\n\r\x1b\x7f")});
    try std.testing.expectFmt("\\x9b\\xc2\\x9b", "{f}", .{text("\x9b\u{009b}")});
    try std.testing.expectFmt("\\xe2\\x80\\xa8\\xe2\\x80\\xae", "{f}", .{text("\u{2028}\u{202e}")});
    try std.testing.expectFmt("\\xffA\\xe2\\x1b\\xc2", "{f}", .{text("\xffA\xe2\x1b\xc2")});
}

/// Render Zig error names as words while preserving initialisms like EVM.
pub fn words(name: []const u8) Words {
    return .{ .name = name };
}

const Words = struct {
    name: []const u8,

    pub fn format(self: Words, writer: *std.Io.Writer) std.Io.Writer.Error!void {
        for (self.name, 0..) |c, i| {
            const starts_word = i > 0 and std.ascii.isUpper(c) and
                (std.ascii.isLower(self.name[i - 1]) or
                    (i + 1 < self.name.len and std.ascii.isLower(self.name[i + 1])));
            if (starts_word) try writer.writeByte(' ');
            const lowercase = starts_word and i + 1 < self.name.len and std.ascii.isLower(self.name[i + 1]);
            try writer.writeByte(if (lowercase) std.ascii.toLower(c) else c);
        }
    }
};
