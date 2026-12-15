// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

const std = @import("std");
const evm = @import("okevm");
const abi = @import("native_test_abi.zig");
const Curve = std.crypto.ecc.Secp256k1;
const Ecdsa = std.crypto.sign.ecdsa.EcdsaSecp256k1Sha256;
const P256 = std.crypto.ecc.P256;
const P256Signer = std.crypto.sign.ecdsa.EcdsaP256Sha256;

/// The runner snapshots test metadata together with the EVM world. Labels
/// append to a short history so a discarded call can restore them in place.
pub const Context = struct {
    pub const block_hash_window = 256;

    environment: evm.TestHost.Environment,
    labels: std.ArrayList(Label) = .empty,
    variables: std.ArrayList(Variable) = .empty,
    block_hashes: std.ArrayList(BlockHashOverride) = .empty,
    block_hash_head: ?usize = null,
    delegations: std.ArrayList(Delegation) = .empty,

    const Label = struct { address: u160, name: []const u8 };
    const Variable = struct { bytes: []const u8, key_len: usize };
    const BlockHashOverride = struct { entry: evm.BlockHash, previous: ?usize };
    const Delegation = struct { authority: u160, nonce: u64 };
    pub const Checkpoint = struct {
        environment: evm.TestHost.Environment,
        labels: usize = 0,
        variables: usize = 0,
        block_hashes: usize = 0,
        block_hash_head: ?usize = null,
        delegations: usize = 0,
    };

    pub fn checkpoint(self: Context) Checkpoint {
        return .{
            .environment = self.environment,
            .labels = self.labels.items.len,
            .variables = self.variables.items.len,
            .block_hashes = self.block_hashes.items.len,
            .block_hash_head = self.block_hash_head,
            .delegations = self.delegations.items.len,
        };
    }

    pub fn restore(self: *Context, allocator: std.mem.Allocator, mark: Checkpoint) void {
        for (self.labels.items[mark.labels..]) |entry| allocator.free(entry.name);
        self.labels.items.len = mark.labels;
        for (self.variables.items[mark.variables..]) |entry| allocator.free(entry.bytes);
        self.variables.items.len = mark.variables;
        self.block_hashes.items.len = mark.block_hashes;
        self.block_hash_head = mark.block_hash_head;
        self.delegations.items.len = mark.delegations;
        self.environment = mark.environment;
    }

    pub fn deinit(self: *Context, allocator: std.mem.Allocator) void {
        self.restore(allocator, .{ .environment = self.environment });
        self.labels.deinit(allocator);
        self.variables.deinit(allocator);
        self.block_hashes.deinit(allocator);
        self.delegations.deinit(allocator);
    }

    const BlockUndo = struct {
        context: *Context,
        fork_environment: ?evm.TestHost.Environment,
        hash_head: ?usize,

        fn finish(opaque_state: *anyopaque, allocator: std.mem.Allocator, reverted: bool) void {
            const undo: *BlockUndo = @ptrCast(@alignCast(opaque_state));
            if (reverted) {
                if (undo.fork_environment) |environment| undo.context.environment = environment;
                undo.context.block_hash_head = undo.hash_head;
            }
            allocator.destroy(undo);
        }
    };

    pub fn journalSnapshotBlock(self: *Context, tx: *evm.Transaction, changes_fork: bool, snapshot_hash_head: ?usize) !void {
        // Same-fork block overrides outlive a reverted call. A fork switch
        // must restore the environment that belongs to the returning world.
        if (!changes_fork and self.block_hash_head == snapshot_hash_head) return;
        const undo = try tx.allocator.create(BlockUndo);
        errdefer tx.allocator.destroy(undo);
        undo.* = .{
            .context = self,
            .fork_environment = if (changes_fork) self.environment else null,
            .hash_head = self.block_hash_head,
        };
        try tx.recordTestHostUndo(.{ .context = undo, .finish = BlockUndo.finish });
    }

    pub fn setLabel(self: *Context, allocator: std.mem.Allocator, address: u160, name: []const u8) !void {
        const owned = try allocator.dupe(u8, name);
        errdefer allocator.free(owned);
        try self.labels.append(allocator, .{ .address = address, .name = owned });
    }

    pub fn label(self: Context, address: u160) ?[]const u8 {
        var index = self.labels.items.len;
        while (index > 0) {
            index -= 1;
            const entry = self.labels.items[index];
            if (entry.address == address) return entry.name;
        }
        return null;
    }

    pub fn setVariable(self: *Context, allocator: std.mem.Allocator, key: []const u8, value: []const u8) !void {
        if (key.len == 0 or std.mem.findAny(u8, key, "=\x00") != null or
            std.mem.findScalar(u8, value, 0) != null) return error.InvalidTestEnvironmentValue;
        const bytes = try std.mem.concat(allocator, u8, &.{ key, value });
        errdefer allocator.free(bytes);
        try self.variables.append(allocator, .{ .bytes = bytes, .key_len = key.len });
    }

    pub fn variable(self: *const Context, key: []const u8) ?[]const u8 {
        var index = self.variables.items.len;
        while (index != 0) {
            index -= 1;
            const entry = self.variables.items[index];
            if (std.mem.eql(u8, entry.bytes[0..entry.key_len], key)) return entry.bytes[entry.key_len..];
        }
        return null;
    }

    pub fn setBlockHash(self: *Context, allocator: std.mem.Allocator, number: u256, hash: u256) !void {
        const current = self.environment.block_number;
        if (number >= current or current - number > block_hash_window) return error.InvalidCheatcodeArguments;
        // Snapshot heads can refer to different branches of this history.
        // Keep each entry alive until its enclosing fixture is discarded.
        const index = self.block_hashes.items.len;
        try self.block_hashes.append(allocator, .{
            .entry = .{ .number = number, .hash = hash },
            .previous = self.block_hash_head,
        });
        self.block_hash_head = index;
    }

    /// Materialize the active snapshot's BLOCKHASH window for a signed message.
    /// Each block appears at most once, with its latest override.
    pub fn recentBlockHashes(self: *const Context, buffer: *[block_hash_window]evm.BlockHash) []const evm.BlockHash {
        const current = self.environment.block_number;
        var seen: std.bit_set.Static(block_hash_window) = .empty;
        var count: usize = 0;
        var head = self.block_hash_head;
        while (head) |index| {
            const override = self.block_hashes.items[index];
            head = override.previous;
            if (override.entry.number >= current) continue;
            const distance = current - override.entry.number;
            if (distance > block_hash_window) continue;
            const offset: usize = @intCast(distance - 1);
            if (seen.isSet(offset)) continue;
            seen.set(offset);
            buffer[count] = override.entry;
            count += 1;
            if (count == buffer.len) break;
        }
        return buffer[0..count];
    }

    pub fn blockHash(context: ?*anyopaque, number: u256) ?u256 {
        const self: *const Context = @ptrCast(@alignCast(context.?));
        var head = self.block_hash_head;
        while (head) |index| {
            const override = self.block_hashes.items[index];
            if (override.entry.number == number) return override.entry.hash;
            head = override.previous;
        }
        return null;
    }

    pub fn delegationNonce(self: *const Context, authority: u160) ?u64 {
        var index = self.delegations.items.len;
        while (index != 0) {
            index -= 1;
            const entry = self.delegations.items[index];
            if (entry.authority == authority) return entry.nonce;
        }
        return null;
    }

    pub fn recordDelegation(self: *Context, allocator: std.mem.Allocator, authority: u160, nonce: u64) !void {
        try self.delegations.append(allocator, .{ .authority = authority, .nonce = nonce });
    }
};

pub const Wallet = struct {
    pair: Ecdsa.KeyPair,
    address: u160,
    x: u256,
    y: u256,

    pub fn init(private_key: u256) !Wallet {
        const secret = try secretBytes(private_key, Curve.scalar.field_order);
        const pair = try Ecdsa.KeyPair.fromSecretKey(try Ecdsa.SecretKey.fromBytes(secret));
        const public = pair.public_key.toUncompressedSec1();
        var digest: [32]u8 = undefined;
        evm.keccak.hash(public[1..], &digest);
        return .{
            .pair = pair,
            .address = std.mem.readInt(u160, digest[12..32], .big),
            .x = std.mem.readInt(u256, public[1..33], .big),
            .y = std.mem.readInt(u256, public[33..65], .big),
        };
    }

    pub fn sign(self: Wallet, digest: [32]u8) ![3]u256 {
        const Scalar = Curve.scalar.Scalar;
        const order = Curve.scalar.field_order;
        const signature = try self.pair.signPrehashed(digest, null);
        const s_value = std.mem.readInt(u256, &signature.s, .big);
        const low_s = @min(s_value, order - s_value);
        var normalized: [32]u8 = undefined;
        std.mem.writeInt(u256, &normalized, low_s, .big);
        var z_bytes: [32]u8 = undefined;
        std.mem.writeInt(u256, &z_bytes, std.mem.readInt(u256, &digest, .big) % order, .big);
        const r = try Scalar.fromBytes(signature.r, .big);
        const secret = try Scalar.fromBytes(self.pair.secret_key.bytes, .big);
        const z = try Scalar.fromBytes(z_bytes, .big);
        const s = try Scalar.fromBytes(normalized, .big);
        // The signature nonce follows from s*k = z + r*d. Its public
        // point gives the recovery parity for the low-s representation.
        const nonce = z.add(r.mul(secret)).mul(s.invert());
        const point = try Curve.basePoint.mul(nonce.toBytes(.big), .big);
        const encoded = point.toUncompressedSec1();
        const r_value = std.mem.readInt(u256, &signature.r, .big);
        if (std.mem.readInt(u256, encoded[1..33], .big) != r_value) return error.InvalidTestSignature;
        return .{ 27 + @as(u256, encoded[64] & 1), r_value, low_s };
    }
};

fn secretBytes(key: u256, order: u256) ![32]u8 {
    if (key == 0 or key >= order) return error.InvalidTestPrivateKey;
    var data: [32]u8 = undefined;
    std.mem.writeInt(u256, &data, key, .big);
    return data;
}

pub fn p256PublicKey(key: u256) ![2]u256 {
    const point = try P256.basePoint.mul(try secretBytes(key, P256.scalar.field_order), .big);
    const bytes = point.toUncompressedSec1();
    return .{ std.mem.readInt(u256, bytes[1..33], .big), std.mem.readInt(u256, bytes[33..65], .big) };
}

pub fn signP256(key: u256, digest: [32]u8) ![2]u256 {
    const secret = try P256Signer.SecretKey.fromBytes(try secretBytes(key, P256.scalar.field_order));
    const pair = try P256Signer.KeyPair.fromSecretKey(secret);
    const signature = try pair.signPrehashed(digest, null);
    const s = std.mem.readInt(u256, &signature.s, .big);
    return .{ std.mem.readInt(u256, &signature.r, .big), @min(s, P256.scalar.field_order - s) };
}

pub fn keyFromLabel(label: []const u8) u256 {
    var hash: [32]u8 = undefined;
    evm.keccak.hash(label, &hash);
    return std.mem.readInt(u256, &hash, .big);
}

pub fn checksumAddress(allocator: std.mem.Allocator, address: u160) ![]u8 {
    var encoded: [20]u8 = undefined;
    std.mem.writeInt(u160, &encoded, address, .big);
    const text = try abi.hexData(allocator, &encoded);
    var hash: [32]u8 = undefined;
    evm.keccak.hash(text[2..], &hash);
    for (text[2..], 0..) |*byte, index| {
        const nibble = if (index % 2 == 0) hash[index / 2] >> 4 else hash[index / 2] & 0xf;
        if (nibble >= 8) byte.* = std.ascii.toUpper(byte.*);
    }
    return text;
}
