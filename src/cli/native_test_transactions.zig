// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

const std = @import("std");
const evm = @import("okevm");
const codec = @import("native_test_codec.zig");
const Context = @import("native_test_context.zig").Context;
const Writes = @import("native_test_writes.zig").Writes;

fn haltReason(reason: ?evm.Fault, executor: *const evm.Executor) []const u8 {
    const fault = reason orelse return "EVM exception";
    return switch (fault) {
        .out_of_gas => "OutOfGas",
        .stack_underflow => "StackUnderflow",
        .stack_overflow => "StackOverflow",
        .invalid_jump => "InvalidJump",
        // The engine groups INVALID and unassigned opcodes into one fault.
        .invalid_opcode => if (executor.frames.items.len != 0 and executor.frames.items[0].vm.last_opcode == 0xfe)
            "InvalidFEOpcode"
        else
            "OpcodeNotFound",
        else => @tagName(fault),
    };
}

fn reject(
    allocator: std.mem.Allocator,
    output: *std.ArrayList(u8),
    world: *evm.World,
    tx: evm.tx_rules.Decoded,
    reason: evm.tx_rules.Invalid,
) !void {
    const prefix = "vm.executeTransaction: transaction execution failed: transaction validation error: ";
    const message = switch (reason) {
        .insufficient_balance => try allocator.print(prefix ++ "lack of funds ({d}) for max fee ({d})", .{ world.getBalance(tx.sender), tx.value }),
        .nonce_mismatch => blk: {
            const expected = world.getNonce(tx.sender);
            break :blk try allocator.print(prefix ++ "nonce {d} too {s}, expected {d}", .{ tx.nonce, if (tx.nonce < expected) "low" else "high", expected });
        },
        else => try allocator.print(prefix ++ "{s}", .{@tagName(reason)}),
    };
    defer allocator.free(message);
    try codec.writeCheatcodeError(allocator, output, message);
    return error.TestHostReverted;
}

/// Admit and meter the signed envelope without charging the sender for gas.
pub fn execute(
    tx: *evm.Transaction,
    fixture: *const Context,
    writes: *Writes,
    depth: u16,
    data: []const u8,
    allocator: std.mem.Allocator,
    output: *std.ArrayList(u8),
) !void {
    var signed = try evm.tx_wire.decode(tx.allocator, data);
    defer signed.deinit();
    var block_hashes: [Context.block_hash_window]evm.BlockHash = undefined;
    var staged: evm.transaction.TestState = .{ .world = try tx.world.copyAccounts(tx.allocator) };
    defer staged.deinit();
    var processor = evm.Processor.init(&staged.world, .{ .fork = tx.fork, .profile = tx.profile });
    defer processor.deinit();
    const hashes = fixture.recentBlockHashes(&block_hashes);
    const execution = switch (try processor.executeTest(signed.decoded, &fixture.environment, hashes)) {
        .invalid => |reason| return reject(allocator, output, &staged.world, signed.decoded, reason),
        .executed => |result| result,
    };
    const message = switch (execution.status) {
        .success => {
            try tx.replaceTestState(&staged);
            for (processor.context.?.logs.items) |log| try tx.appendLog(log.address, log.topics[0..log.topic_count], log.data);
            return codec.writeDynamic(allocator, output, execution.output);
        },
        .revert => try allocator.print("vm.executeTransaction: transaction reverted: 0x{x}", .{execution.output}),
        .exception => try allocator.print("vm.executeTransaction: transaction halted: {s}", .{haltReason(execution.reason, &processor.executor)}),
    };
    defer allocator.free(message);
    try codec.writeCheatcodeError(allocator, output, message);

    // Forge keeps the pre-execution nonce and authorizations even when
    // Solidity catches the error. The EVM writes were rolled back.
    try writes.set(tx, depth, signed.decoded.sender, .nonce, signed.decoded.nonce + 1);
    if (signed.decoded.kind == .authorization)
        _ = try evm.authorization.apply(tx, fixture.environment.chain_id, signed.decoded.authorizations);
    // The executor reverts the native frame on TestHostReverted. Keep
    // these entries in its caller's journal so trial abort still undoes them.
    if (depth != 0) {
        const marks = tx.checkpoints.items;
        marks[marks.len - 1].undo_len = tx.undo.items.len;
    }
    return error.TestHostReverted;
}

test "signed transaction admission checks the block gas limit and only admitted transactions consume a nonce" {
    const allocator = std.testing.allocator;
    const encoded = "f86580843b9aca0082520894000000000000000000000000000000000000beef018082f4f5a0d29e2619e842e8aee74369f019733302746b0b0a2e1a9b384a31ccbec94855dca07c53793b91cb6cd962b9e762943f4bc71685bdcc957b59794bc4089344aa0c63";
    var bytes: [encoded.len / 2]u8 = undefined;
    _ = try std.fmt.hexToBytes(&bytes, encoded);
    const sender = 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266;
    var world = evm.World.init(allocator);
    defer world.deinit();
    try world.setBalance(sender, 1);
    var tx = try evm.Transaction.init(&world, .{ .sender = sender, .recipient = null });
    defer tx.deinit();
    var fixture: Context = .{ .environment = .{ .chain_id = 31337, .block_gas_limit = 20_999, .blob_base_fee = 1 } };
    var output: std.ArrayList(u8) = .empty;
    defer output.deinit(allocator);
    var writes: Writes = .{};
    defer writes.deinit(allocator);

    try std.testing.expectError(error.TestHostReverted, execute(&tx, &fixture, &writes, 0, &bytes, allocator, &output));
    try std.testing.expect(std.mem.find(u8, output.items, "block_gas_limit") != null);
    output.clearRetainingCapacity();
    try std.testing.expectEqual(0, world.getNonce(sender));
    fixture.environment.block_gas_limit = 21_000;

    try tx.setCode(0xbeef, &.{0xfe});
    const call = try tx.checkpoint();
    try std.testing.expectError(error.TestHostReverted, execute(&tx, &fixture, &writes, 1, &bytes, allocator, &output));
    try tx.revertCheckpoint(call);
    try std.testing.expectEqual(1, world.getNonce(sender));
    try std.testing.expectEqual(0, world.getBalance(0xbeef));
    try std.testing.expectEqual(1, world.getBalance(sender));
    tx.abort();
    try std.testing.expectEqual(0, world.getNonce(sender));

    try tx.restart(.{ .sender = sender, .recipient = null });
    output.clearRetainingCapacity();
    try execute(&tx, &fixture, &writes, 0, &bytes, allocator, &output);
    try std.testing.expectEqual(1, world.getNonce(sender));
    try std.testing.expectEqual(1, world.getBalance(0xbeef));
    try std.testing.expectEqual(0, world.getBalance(sender));
}
