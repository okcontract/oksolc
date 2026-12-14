// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

const std = @import("std");
const evm = @import("okevm");
const codec = @import("native_test_codec.zig");
const Context = @import("native_test_context.zig").Context;

/// Execute and settle a signed envelope in the local test world. Publishing
/// the staged accounts is part of the enclosing cheatcode checkpoint.
pub fn execute(tx: *evm.Transaction, fixture: *const Context, data: []const u8, allocator: std.mem.Allocator, output: *std.ArrayList(u8)) !void {
    var signed = try evm.tx_wire.decode(tx.allocator, data);
    defer signed.deinit();
    const env = fixture.environment;
    var block_hashes: [Context.block_hash_window]evm.BlockHash = undefined;
    const block: evm.tx_rules.Block = .{
        .chain_id = env.chain_id,
        .number = std.math.cast(u64, env.block_number) orelse return error.InvalidBlockEnvironment,
        .timestamp = std.math.cast(u64, env.timestamp) orelse return error.InvalidBlockEnvironment,
        .coinbase = @truncate(env.coinbase),
        .gas_limit = std.math.cast(u64, env.block_gas_limit) orelse return error.InvalidBlockEnvironment,
        .base_fee = env.base_fee,
        .blob_base_fee = env.blob_base_fee,
        .prev_randao = env.prev_randao,
        .block_hashes = fixture.recentBlockHashes(&block_hashes),
        .fork = tx.fork,
        .profile = tx.profile,
    };
    var staged: evm.transaction.TestState = .{ .world = try tx.world.copyAccounts(tx.allocator) };
    defer staged.deinit();
    var receipt = receipt: {
        var processor = evm.Processor.init(&staged.world, .{ .fork = tx.fork, .profile = tx.profile });
        defer processor.deinit();
        var usage: evm.tx_rules.Usage = .{};
        switch (try processor.execute(signed.decoded, block, &usage)) {
            .invalid => return error.InvalidSignedTestTransaction,
            .executed => |result| break :receipt result,
        }
    };
    defer receipt.deinit();
    try tx.replaceTestState(&staged);
    for (receipt.logs) |log| try tx.appendLog(log.address, log.topics[0..log.topic_count], log.data);
    try codec.writeDynamic(allocator, output, receipt.output);
}

test "signed transaction admission uses the live block gas limit" {
    const allocator = std.testing.allocator;
    const encoded = "f86580843b9aca0082520894000000000000000000000000000000000000beef018082f4f5a0d29e2619e842e8aee74369f019733302746b0b0a2e1a9b384a31ccbec94855dca07c53793b91cb6cd962b9e762943f4bc71685bdcc957b59794bc4089344aa0c63";
    var bytes: [encoded.len / 2]u8 = undefined;
    _ = try std.fmt.hexToBytes(&bytes, encoded);
    const sender = 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266;
    var world = evm.World.init(allocator);
    defer world.deinit();
    try world.setBalance(sender, 21_000_000_000_001);
    var tx = try evm.Transaction.init(&world, .{ .sender = sender, .recipient = null });
    defer tx.deinit();
    var fixture: Context = .{ .environment = .{ .chain_id = 31337, .block_gas_limit = 20_999, .blob_base_fee = 1 } };
    var output: std.ArrayList(u8) = .empty;
    defer output.deinit(allocator);

    try std.testing.expectError(error.InvalidSignedTestTransaction, execute(&tx, &fixture, &bytes, allocator, &output));
    try std.testing.expectEqual(0, world.getNonce(sender));
    fixture.environment.block_gas_limit = 21_000;
    try execute(&tx, &fixture, &bytes, allocator, &output);
    try std.testing.expectEqual(1, world.getNonce(sender));
}
