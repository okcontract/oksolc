// SPDX-License-Identifier: GPL-3.0
pragma solidity ^0.8.36;

interface IsolationVm {
    struct Gas {
        uint64 limit;
        uint64 used;
        uint64 memoryUsed;
        int64 refund;
        uint64 remaining;
    }
    function prank(address sender, address origin) external;
    function readCallers() external view returns (uint8, address, address);
    function lastCallGas() external view returns (Gas memory);
    function getNonce(address who) external view returns (uint64);
    function expectRevert() external;
}

contract IsolationCounter {
    uint256 stored;
    uint256 transient scratch;

    function write(uint256 value) external returns (uint256 prior, uint256 temporary) {
        prior = stored;
        temporary = scratch;
        stored = value;
        scratch = value;
    }

    function nested() external returns (uint256 temporary) {
        this.write(3);
        (, temporary) = this.write(4);
    }

    function writeThenRevert() external {
        stored = 7;
        revert();
    }
}

contract NativeIsolationTest {
    IsolationVm constant vm = IsolationVm(address(uint160(uint256(keccak256("hevm cheat code")))));

    function readPrankedCallers() external view {
        (uint8 mode, address sender, address origin) = vm.readCallers();
        require(mode == 3 && sender == msg.sender && origin == tx.origin);
    }

    function testReadCallersDuringOneShotPrank() public {
        vm.prank(address(1500), address(1501));
        this.readPrankedCallers();
        (uint8 mode, address sender, address origin) = vm.readCallers();
        require(mode == 0 && sender == tx.origin && origin == tx.origin);
    }

    function testMatchedRevertSkipsCatch() public {
        IsolationCounter counter = new IsolationCounter();
        vm.expectRevert();
        try counter.writeThenRevert() {} catch { revert("matched revert reached catch"); }
        (uint256 prior,) = counter.write(0);
        require(prior == 0);
    }

    function testIsolatedCalls() public {
        IsolationCounter counter = new IsolationCounter();
        uint64 nonce = vm.getNonce(address(this));
        counter.write{gas: 100000}(1);
        uint64 first = vm.lastCallGas().used;
        (uint256 prior, uint256 temporary) = counter.write{gas: 100000}(2);
        uint64 second = vm.lastCallGas().used;
        require(first - second == 17100 && second > 21000);
        require(prior == 1 && temporary == 0 && vm.getNonce(address(this)) == nonce + 2);
        require(counter.nested() == 3);
    }

    /// forge-config: default.isolate = false
    function testSharedTransaction() public {
        IsolationCounter counter = new IsolationCounter();
        uint64 nonce = vm.getNonce(address(this));
        counter.write(1);
        (, uint256 temporary) = counter.write(2);
        require(temporary == 1 && vm.getNonce(address(this)) == nonce);
    }
}

interface SnapshotVm {
    function cool(address target) external;
    function snapshotState() external returns (uint256);
    function revertToState(uint256 id) external returns (bool);
    function revertToStateAndDelete(uint256 id) external returns (bool);
    function deal(address target, uint256 balance) external;
    function etch(address target, bytes calldata code) external;
    function store(address target, bytes32 key, bytes32 value) external;
    function load(address target, bytes32 key) external view returns (bytes32);
    function roll(uint256 number) external;
    function warp(uint256 timestamp) external;
}

contract NativeSnapshotTest {
    SnapshotVm constant vm = SnapshotVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address constant account = address(12345);
    address constant later = address(45678);
    uint256 baseline;
    uint256 transient scratch;

    function setUp() public {
        vm.deal(account, 10);
        vm.etch(account, hex"600100");
        vm.store(account, bytes32(0), bytes32(uint256(1)));
        scratch = 11;
        require(account.balance == 10 && baseline == 0);
        baseline = vm.snapshotState();
    }

    function checkSnapshotAccesses(uint256 id, uint256 expectedScratch) external {
        require(vm.revertToState(id));
        require(scratch == expectedScratch, "wrong transient value");
        uint256 start = gasleft();
        require(account.balance == 10 && baseline == 0);
        // Both reads were warm at the snapshot. Either cold read costs over 2,000 gas.
        require(start - gasleft() < 1000, "lost snapshot warmth");
    }

    function testSnapshotAccesses() public {
        uint256 setupId = baseline;
        require(account.balance == 10);
        scratch = 22;
        uint256 current = vm.snapshotState();
        this.checkSnapshotAccesses(current, 22);
        this.checkSnapshotAccesses(setupId, 0);
    }

    function accessCost(address target) internal view returns (uint256 cost) {
        assembly {
            let start := gas()
            mstore(0, extcodesize(target))
            cost := sub(start, gas())
        }
    }

    function checkSenderCooling() public {
        require(accessCost(msg.sender) < 1000, "sender started cold");
        vm.cool(msg.sender);
        require(accessCost(msg.sender) >= 2500, "sender stayed warm");
        require(accessCost(msg.sender) < 1000, "access did not warm sender");
    }

    function testSenderCooling() public {
        checkSenderCooling();
    }

    function testSelfCallCooling() public {
        // In an isolated self-call, the sender and recipient are the same account.
        this.checkSenderCooling();
    }

    function testSnapshotRecipientWarmth() public {
        require(accessCost(address(this)) < 1000);
        vm.cool(address(this));
        uint256 id = vm.snapshotState();
        require(accessCost(address(this)) >= 2500);
        require(accessCost(address(this)) < 1000);
        require(vm.revertToState(id));
        require(accessCost(address(this)) >= 2500);
    }

    function checkBaseline() internal view {
        require(account.balance == 10 && keccak256(account.code) == keccak256(hex"600100"));
        require(uint256(vm.load(account, bytes32(0))) == 1);
        require(vm.load(account, bytes32(uint256(2))) == bytes32(0) && later.balance == 0);
    }

    function blockContext() external view returns (uint256, uint256) {
        return (block.number, block.timestamp);
    }

    function checkBlock(uint256 height, uint256 timestamp) internal view {
        (uint256 actualHeight, uint256 actualTime) = this.blockContext();
        require(actualHeight == height && actualTime == timestamp, "unexpected block context");
    }

    function restoreThenRevert(uint256 id) external {
        require(vm.revertToState(id));
        checkBlock(1, 100);
        checkBaseline();
        revert("restored");
    }

    function testSnapshotUnderCaughtRevert() public {
        vm.roll(1);
        vm.warp(100);
        uint256 id = vm.snapshotState();
        vm.deal(account, 50);
        vm.etch(account, hex"600200");
        vm.store(account, bytes32(0), bytes32(0));
        vm.store(account, bytes32(uint256(2)), bytes32(uint256(3)));
        vm.deal(later, 2);
        vm.roll(123);
        vm.warp(456);
        checkBlock(123, 456);
        try this.restoreThenRevert(id) { revert(); }
        catch Error(string memory reason) { require(keccak256(bytes(reason)) == keccak256("restored")); }
        checkBlock(1, 100);
        require(account.balance == 50 && later.balance == 2);
        require(keccak256(account.code) == keccak256(hex"600200"));
        require(vm.load(account, bytes32(0)) == bytes32(0) && uint256(vm.load(account, bytes32(uint256(2)))) == 3);
        require(vm.revertToStateAndDelete(id));
        checkBlock(1, 100);
        checkBaseline();
        require(!vm.revertToState(id));
    }

    function testDeleteSetupSnapshot() public {
        uint256 id = baseline;
        vm.deal(account, 0);
        require(vm.revertToStateAndDelete(id));
        checkBaseline();
        require(!vm.revertToState(id));
    }

    function testReuseSetupSnapshot() public {
        uint256 id = baseline;
        vm.deal(account, 1);
        require(vm.revertToState(id));
        checkBaseline();
        vm.deal(account, 2);
        require(vm.revertToState(id));
        checkBaseline();
    }
}
