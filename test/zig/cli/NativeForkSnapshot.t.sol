// SPDX-License-Identifier: GPL-3.0
pragma solidity ^0.8.24;

interface ForkSnapshotVm {
    function envString(string calldata key) external view returns (string memory);
    function createSelectFork(string calldata url, uint256 height) external returns (uint256);
    function activeFork() external view returns (uint256);
    function roll(uint256 height) external;
    function snapshotState() external returns (uint256);
    function revertToStateAndDelete(uint256 snapshot) external returns (bool);
    function load(address account, bytes32 slot) external view returns (bytes32);
    function store(address account, bytes32 slot, bytes32 value) external;
}

// Use a local JSON-RPC chain with blocks 1 and 2.
contract NativeForkSnapshotTest {
    ForkSnapshotVm constant vm = ForkSnapshotVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address constant account = address(0x321321);

    function restoreAndRevert(uint256 snapshot) external {
        vm.store(account, 0, bytes32(uint256(333)));
        require(vm.revertToStateAndDelete(snapshot));
        require(uint256(vm.load(account, 0)) == 111);
        vm.store(account, 0, bytes32(uint256(444)));
        revert("restored");
    }

    function testCaughtRestoreSelectsSnapshotBackend() external {
        string memory rpc = vm.envString("NATIVE_FORK_TEST_RPC");
        uint256 first = vm.createSelectFork(rpc, 1);
        vm.roll(11);
        vm.store(account, 0, bytes32(uint256(111)));
        uint256 snapshot = vm.snapshotState();
        vm.createSelectFork(rpc, 2);
        vm.roll(22);
        vm.store(account, 0, bytes32(uint256(222)));
        try this.restoreAndRevert(snapshot) {
            revert("missing revert");
        } catch Error(string memory reason) {
            require(keccak256(bytes(reason)) == keccak256("restored"));
        }
        require(vm.activeFork() == first && block.number == 11);
        require(uint256(vm.load(account, 0)) == 222);
    }
}
