#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0
# Copyright (C) 2026 OKcontract Pte. Ltd.

import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile


EVENTS = '''
interface Vm {
    function expectEmit() external;
    function expectEmit(address emitter) external;
    function expectEmit(bool, bool, bool, bool, address emitter) external;
}

contract Emitter {
    event Value(uint256 indexed value);
    uint256 count;
    function touch() external { count++; }
    function emitValue(uint256 value) external { emit Value(value); }
    function emitValues(uint256 times) external {
        for (uint256 i; i < times; ++i) emit Value(1);
    }
    function emitPair(uint256 first) external { emit Value(first); emit Value(3 - first); }
}

contract Relay is Emitter {
    Vm constant vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);

    function forward(Emitter target, bool emitActual) public {
        if (emitActual) emit Value(1);
        expectFromTarget(target, 1);
    }

    function expectFromTarget(Emitter target, uint256 times) public {
        vm.expectEmit(address(target)); emit Value(1);
        target.emitValues(times);
    }

    function expectPair(Emitter target, uint256 first, bool anyValue) external {
        if (anyValue) vm.expectEmit(false, false, false, false, address(target));
        else vm.expectEmit(address(target));
        emit Value(2);
        target.emitPair(first);
    }

    function registerOnly(Emitter target, bool callBeforeReturn) external {
        vm.expectEmit(address(target)); emit Value(2);
        if (callBeforeReturn) target.touch();
    }
    function emitLater(Emitter target, bool callBeforeReturn) external {
        this.registerOnly(target, callBeforeReturn);
        target.emitPair(1);
    }

    function forwardAndRevert() external { forward(this, false); revert(); }
    function retry(bool reuseMatchedIndex) external {
        try this.forwardAndRevert() {} catch {}
        if (reuseMatchedIndex) emit Value(0);
        emit Value(1);
    }
}

contract EventTest {
    Vm constant vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
    event Value(uint256 indexed value);
    Emitter target;
    Relay relay;

    constructor() { vm.expectEmit(); emit Value(0); emit Value(0); }
    function setUp() external { target = new Emitter(); relay = new Relay(); }

    function testDirect() external { vm.expectEmit(); emit Value(1); emit Value(1); }

    function testBeforeChild() external {
        vm.expectEmit(); emit Value(1); emit Value(1); target.touch();
    }

    function testSameFrameAndChild() external {
        vm.expectEmit(); emit Value(1);
        vm.expectEmit(address(target)); emit Value(2);
        emit Value(1); target.emitValue(2);
    }

    function emitInsideChild() external { vm.expectEmit(); emit Value(1); emit Value(1); }
    function testNested() external { this.emitInsideChild(); }

    function testNestedTemplateHasWrongEmitter() external {
        vm.expectEmit(address(relay)); emit Value(1);
        relay.forward(target, false);
    }

    function testNestedActualHasRightEmitter() external {
        vm.expectEmit(address(relay)); emit Value(1);
        relay.forward(target, true);
    }

    function testRevertedTemplateIndexIsReusable() external {
        vm.expectEmit(address(relay)); emit Value(1);
        relay.retry(false);
    }

    function testRevertedMatchIndexIsReusable() external {
        vm.expectEmit(address(relay)); emit Value(1);
        relay.retry(true);
    }

    function testNestedOneActualLog() external {
        vm.expectEmit(address(target)); emit Value(1);
        relay.expectFromTarget(target, 1);
    }

    function testNestedTwoActualLogs() external {
        vm.expectEmit(address(target)); emit Value(1);
        relay.expectFromTarget(target, 2);
    }

    function checkPair(uint256 first, bool anyValue) internal {
        vm.expectEmit(address(target)); emit Value(1);
        relay.expectPair(target, first, anyValue);
    }
    function testNestedForwardBroad() external { checkPair(1, true); }
    function testNestedReverseBroad() external { checkPair(2, true); }
    function testNestedForwardExact() external { checkPair(1, false); }
    function testNestedReverseExact() external { checkPair(2, false); }

    function testNestedLaterLogs() external {
        vm.expectEmit(address(target)); emit Value(1);
        relay.emitLater(target, false);
    }
    function testNestedLogsAfterChildDeadline() external {
        vm.expectEmit(address(target)); emit Value(1);
        relay.emitLater(target, true);
    }

    function testOnlyTemplates() external {
        vm.expectEmit(); emit Value(1);
        vm.expectEmit(); emit Value(1);
        emit Value(1);
    }

    function testWrongOrder() external {
        vm.expectEmit(); emit Value(1);
        vm.expectEmit(); emit Value(2);
        emit Value(2); emit Value(1);
    }
}
'''

LARGE_DEPLOYMENT = '''
contract LargeCode { constructor() { assembly { return(0, 25000) } } }
contract DeploymentTest {
    function testLargeDeployment() external {
        require(address(new LargeCode()).code.length == 25000);
    }
}
'''

INLINE_PROFILE = '''
interface Vm { function expectRevert(bytes calldata reason) external; }

/// forge-config: ci.allow_internal_expect_revert = true
/// forge-config: default.allow_internal_expect_revert = false
contract RevertProfileTest {
    Vm constant vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);

    function testContractProfile() external { expectAndRevert(); }

    /// forge-config: default.allow_internal_expect_revert = true
    /// forge-config: ci.allow_internal_expect_revert = false
    function testMethodProfile() external { expectAndRevert(); }

    /// forge-config: default.allow_internal_expect_revert = false
    /// forge-config: other.allow_internal_expect_revert = true
    function testDefaultFallback() external { expectAndRevert(); }

    function expectAndRevert() internal {
        vm.expectRevert(bytes("expected"));
        revert("expected");
    }
}
'''


def write_project(project, source):
    (project / 'test').mkdir(parents=True)
    (project / 'test' / 'Case.t.sol').write_text(
        '// SPDX-License-Identifier: UNLICENSED\npragma solidity >=0.8.0;\n' + source)


def run(compiler, project, env, *options, cwd=None):
    return subprocess.run(
        [compiler, 'test', '--json', '--no-cache', '--base-path', str(project), *options],
        cwd=cwd or project, text=True, capture_output=True, env=env, timeout=90,
    )


def expect_outcomes(result, expected):
    assert result.returncode == int(any(status != 'passed' for status in expected.values())), result
    rows = {test['signature']: test['outcome'] for test in json.loads(result.stdout)['tests']}
    assert {name: outcome['status'] for name, outcome in rows.items()} == expected, rows
    return rows


def check_assertion_flags(compiler, project, env):
    write_project(project, '''
interface Vm {
    function store(address, bytes32, bytes32) external;
    function load(address, bytes32) external view returns (bytes32);
    function snapshotState() external returns (uint256);
    function revertToState(uint256) external returns (bool);
    function expectRevert() external;
}
abstract contract Assertions {
    Vm constant vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
    bool private _failed;
    function fail() internal {
        vm.store(address(vm), bytes32("failed"), bytes32(uint256(1)));
        _failed = true;
    }
    function failed() external view returns (bool) {
        return _failed || vm.load(address(vm), bytes32("failed")) != 0;
    }
    function restoreAfterFailure() internal {
        uint256 id = vm.snapshotState();
        fail();
        require(vm.revertToState(id));
    }
}
contract FlagTest is Assertions {
    function testMarksFailure() external { fail(); }
    function testFuzzFlag(uint256) external { fail(); }
    function testNonzeroFlag() external { vm.store(address(vm), bytes32("failed"), bytes32(uint256(2))); }
    function testClearedFlag() external { fail(); vm.store(address(vm), bytes32("failed"), 0); }
    function testSnapshot() external { restoreAfterFailure(); }
    function testSnapshotFailureBeforeExpectedRevert() external {
        restoreAfterFailure();
        vm.expectRevert();
        revert();
    }
    function testExpectedInternalRevert() external { vm.expectRevert(); revert(); }
    function revertFlag() external { fail(); revert(); }
    function testRevertedChild() external { try this.revertFlag() {} catch {} }
    function testUnmarked() external view { require(!this.failed()); }
}
contract SetupTest is Assertions {
    function setUp() external { fail(); }
    function testSetup() external pure {}
}
contract Handler is Assertions { function mark() external { fail(); } }
contract InvariantTest is Assertions {
    Handler target;
    function setUp() external { target = new Handler(); }
    function invariant_check() external { fail(); }
    function invariant_handler() external pure {}
}
contract RevertingHandler is Assertions {
    bool immutable mark;
    constructor(bool flag) { mark = flag; }
    function act() external {
        if (mark) restoreAfterFailure();
        revert();
    }
}
contract SnapshotInvariant {
    function setUp() external { new RevertingHandler(true); }
    function invariant_snapshot() external pure {}
}
contract IgnoredRevertInvariant {
    function setUp() external { new RevertingHandler(false); }
    function invariant_ignored() external pure {}
}
''')
    env = env.copy()
    env.pop('FOUNDRY_LEGACY_ASSERTIONS', None)
    args = ('--fuzz-runs', '2', '--invariant-runs', '1', '--invariant-depth', '1', '--allow-internal-expect-revert')
    expected = {
        'testMarksFailure()': 'failed', 'testFuzzFlag(uint256)': 'failed',
        'testNonzeroFlag()': 'failed', 'testClearedFlag()': 'passed',
        'testSnapshot()': 'failed', 'testRevertedChild()': 'passed', 'testUnmarked()': 'passed',
        'testSnapshotFailureBeforeExpectedRevert()': 'failed', 'testExpectedInternalRevert()': 'passed',
        'testSetup()': 'failed', 'invariant_check()': 'failed', 'invariant_handler()': 'failed',
        'invariant_snapshot()': 'failed', 'invariant_ignored()': 'passed',
    }
    for mode in ('--isolate', '--no-isolate'):
        rows = expect_outcomes(run(compiler, project, env, *args, mode), expected)
        for row in rows.values():
            if row['status'] == 'failed':
                assert row['detail'] == 'TestAssertionFailed', row
        assert rows['testSetup()']['phase'] == 'setup', rows
        assert rows['testFuzzFlag(uint256)']['fuzz']['counterexample'].startswith('0x'), rows
        assert len(rows['invariant_handler()']['invariant']['counterexample']) == 1, rows
        assert len(rows['invariant_snapshot()']['invariant']['counterexample']) == 1, rows
        assert rows['invariant_snapshot()']['invariant']['reverts'] == 1, rows
        assert rows['invariant_ignored()']['invariant']['reverts'] == 1, rows
    (project / 'foundry.toml').write_text('[profile.default]\nlegacy_assertions = true\n')
    expected['testClearedFlag()'] = 'failed'
    expect_outcomes(run(compiler, project, env, *args), expected)
    env['FOUNDRY_LEGACY_ASSERTIONS'] = 'false'
    expect_outcomes(run(compiler, project, env, '--match-test', 'testClearedFlag'), {'testClearedFlag()': 'passed'})


def check_revert_expectations(compiler, project, env):
    write_project(project, '''
interface Vm {
    function expectRevert() external;
    function expectRevert(bytes calldata) external;
    function expectPartialRevert(bytes4) external;
    function assume(bool) external;
    function skip(bool) external;
}
Vm constant vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
contract ExpectationTest {
    uint256 stored;
    function write() external { stored = 7; }
    function bad() external pure { revert("actual"); }
    function mismatch() internal {
        vm.expectRevert();
        try this.write() { revert("missing failure"); } catch (bytes memory reason) {
            require(bytes4(reason) == bytes4(keccak256("CheatcodeError(string)")));
        }
        require(stored == 7);
    }
    function testCaughtSuccess() external {
        mismatch();
        (bool logged,) = address(0x000000000000000000636F6e736F6c652e6c6f67).staticcall(
            abi.encodeWithSignature("log(string)", "caught expectation error"));
        require(logged);
    }
    function testCaughtWrongReason() external {
        vm.expectRevert(bytes("expected"));
        try this.bad() {} catch {}
    }
    function testCaughtWrongSelector() external {
        vm.expectPartialRevert(0x12345678);
        try this.bad() {} catch {}
    }
    function testIgnoredCall() external {
        vm.expectRevert();
        (bool success,) = address(this).call(abi.encodeCall(this.write, ()));
        require(!success);
    }
    function testLaterExpectedRevert() external { mismatch(); vm.expectRevert(); revert(); }
    function testLaterSkip() external { mismatch(); vm.skip(true); }
    function testLaterAssumption(uint256) external { mismatch(); vm.assume(false); }
    function testMatched() external { vm.expectRevert(bytes("actual")); this.bad(); }
    function testOrdinaryCatch() external { try this.bad() {} catch {} }
}
contract Handler {
    function act() external {
        vm.expectRevert();
        (bool success,) = address(0xbeef).call("");
        require(!success);
        revert();
    }
}
contract InvariantTest {
    function setUp() external { new Handler(); }
    function invariant_mismatch() external pure {}
}
contract InternalHandler {
    bool immutable matches;
    constructor(bool ok) { matches = ok; }
    function act() external {
        vm.expectRevert(matches ? bytes("actual") : bytes("expected"));
        revert("actual");
    }
}
contract WrongReasonInvariant {
    function setUp() external { new InternalHandler(false); }
    function invariant_internalMismatch() external pure {}
}
contract RightReasonInvariant {
    function setUp() external { new InternalHandler(true); }
    function invariant_internalMatch() external pure {}
}
''')
    args = ('--fuzz-runs', '2', '--fuzz-max-rejects', '2', '--invariant-runs', '1',
            '--invariant-depth', '1', '--allow-internal-expect-revert', '--show-logs')
    for mode in ('--isolate', '--no-isolate'):
        result = run(compiler, project, env, *args, mode)
        rows = expect_outcomes(result, {
            'testCaughtSuccess()': 'failed', 'testCaughtWrongReason()': 'failed',
            'testCaughtWrongSelector()': 'failed', 'testIgnoredCall()': 'failed',
            'testLaterExpectedRevert()': 'failed', 'testLaterSkip()': 'failed',
            'testLaterAssumption(uint256)': 'failed', 'invariant_mismatch()': 'failed',
            'invariant_internalMismatch()': 'failed', 'invariant_internalMatch()': 'passed',
            'testMatched()': 'passed', 'testOrdinaryCatch()': 'passed',
        })
        assert 'console caught expectation error' in result.stderr, result
        for name, row in rows.items():
            if name in ('testCaughtWrongReason()', 'testCaughtWrongSelector()'):
                assert row['detail'].startswith('Error != expected error: 0x08c379a0'), row
            elif name == 'invariant_internalMismatch()':
                assert row['detail'] == 'RevertReasonMismatch', row
            elif row['status'] == 'failed':
                assert row['detail'] == 'next call did not revert as expected', row
        fuzz = rows['testLaterAssumption(uint256)']['fuzz']
        assert fuzz['rejects'] == 0 and fuzz['counterexample'].startswith('0x'), fuzz
        for name in ('invariant_mismatch()', 'invariant_internalMismatch()'):
            invariant = rows[name]['invariant']
            assert invariant['reverts'] == 1 and len(invariant['counterexample']) == 1, invariant
        assert rows['invariant_internalMatch()']['invariant']['reverts'] == 0, rows
        expect_outcomes(run(compiler, project, env, *args, mode, '--invariant-fail-on-revert',
                            '--match-test', 'invariant_internal'), {
            'invariant_internalMismatch()': 'failed', 'invariant_internalMatch()': 'passed',
        })


def check_persistent_writes(compiler, project, env):
    write_project(project, '''
interface Vm {
    function deal(address, uint256) external;
    function setNonce(address, uint64) external;
    function setNonceUnsafe(address, uint64) external;
    function getNonce(address) external view returns (uint64);
    function expectRevert() external;
    function snapshotState() external returns (uint256);
    function revertToState(uint256) external returns (bool);
}
contract PersistenceTest {
    Vm constant vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
    address constant target = address(12345);
    uint256 ordinary;

    function mutate(bool undo) external {
        ordinary = 1;
        vm.deal(target, 100);
        vm.setNonce(target, 7);
        vm.setNonceUnsafe(target, 3);
        if (undo) revert();
    }
    function nested(bool undo) external {
        try this.mutate(undo) {} catch {}
        require(target.balance == 100 && vm.getNonce(target) == 3);
        revert();
    }
    function testNested(bool undo) external {
        require(target.balance == 0 && vm.getNonce(target) == 0);
        try this.nested(undo) {} catch {}
        require(target.balance == 100 && vm.getNonce(target) == 3 && ordinary == 0);
    }
    function testExpectedRevert() external {
        vm.expectRevert();
        this.mutate(true);
        require(target.balance == 100 && vm.getNonce(target) == 3 && ordinary == 0);
    }
    function halt() external {
        vm.deal(target, 200);
        vm.setNonce(target, 9);
        assembly { invalid() }
    }
    function testHalt() external {
        try this.halt() {} catch {}
        require(target.balance == 200 && vm.getNonce(target) == 9);
    }
    function transfer() internal {
        (bool sent,) = target.call{value: 10}("");
        require(sent);
    }
    function emptyRevert() external pure { revert(); }
    function testSibling() external {
        this.mutate(false);
        transfer();
        try this.emptyRevert() {} catch {}
        require(target.balance == 110 && vm.getNonce(target) == 3);
    }
    function transferAndDeal() external {
        transfer();
        vm.deal(target, 0);
        vm.deal(target, 50);
        revert();
    }
    function testTransferRollsBack() external {
        try this.transferAndDeal() {} catch {}
        require(target.balance == 40);
    }
    function restoreAndRevert(uint256 id) external {
        require(vm.revertToState(id));
        vm.deal(target, 20);
        vm.setNonce(target, 4);
        revert();
    }
    function testSnapshot() external {
        uint256 id = vm.snapshotState();
        vm.deal(target, 50);
        vm.setNonce(target, 8);
        try this.restoreAndRevert(id) {} catch {}
        require(target.balance == 20 && vm.getNonce(target) == 4);
        require(vm.revertToState(id));
        require(target.balance == 0 && vm.getNonce(target) == 0);
    }
}
''')
    expected = {name: 'passed' for name in (
        'testNested(bool)', 'testExpectedRevert()', 'testHalt()', 'testSibling()',
        'testTransferRollsBack()', 'testSnapshot()',
    )}
    for mode in ('--isolate', '--no-isolate'):
        rows = expect_outcomes(run(compiler, project, env, mode, '--fuzz-runs', '8'), expected)
        assert rows['testNested(bool)']['fuzz']['runs'] == 8, rows


def check_snapshot_lifecycle(compiler, project, env):
    write_project(project, '''
interface Vm {
    function snapshotState() external returns (uint256);
    function revertToState(uint256) external returns (bool);
    function getNonce(address) external view returns (uint64);
    function load(address, bytes32) external view returns (bytes32);
    function etch(address, bytes calldata) external;
}
contract Temporary {
    uint256 public value = 42;
    function destroy() external { selfdestruct(payable(msg.sender)); }
}
contract SnapshotLifecycleTest {
    Vm constant vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
    address victim;
    uint256 beforeDestruction;
    uint256 point;
    // Keep creation and destruction in the same transaction even under --isolate.
    function setUp() external { this.prepare(); }
    function prepare() external {
        Temporary target = new Temporary();
        victim = address(target);
        beforeDestruction = vm.snapshotState();
        target.destroy();
        uint256 id = vm.snapshotState();
        require(vm.revertToState(id));
        require(victim.code.length != 0 && target.value() == 42, "premature deletion");
        point = id;
    }
    function testInheritedDeletion() external {
        address target = victim;
        uint256 original = beforeDestruction;
        uint256 id = point;
        require(target.code.length == 0, "setup deletion");
        for (uint256 i; i < 2; ++i) {
            vm.etch(target, hex"fe");
            require(vm.revertToState(id));
            require(target.code.length == 0 && vm.getNonce(target) == 0, "account restored");
            require(vm.load(target, 0) == 0, "storage restored");
        }
        require(vm.revertToState(original));
        require(Temporary(target).value() == 42, "earlier snapshot lost its contract");
    }
}
''')
    for mode in ('--isolate', '--no-isolate'):
        for fork in ('Shanghai', 'Cancun'):
            expect_outcomes(run(compiler, project, env, mode, '--fork', fork, '--evm-version', 'shanghai'),
                            {'testInheritedDeletion()': 'passed'})


def check_signed_transactions(compiler, project, env):
    write_project(project, '''
interface Vm {
    function computeCreateAddress(address, uint256) external pure returns (address);
    function cool(address) external;
    function deal(address, uint256) external;
    function etch(address, bytes calldata) external;
    function executeTransaction(bytes calldata) external returns (bytes memory);
    function fee(uint256) external;
    function txGasPrice(uint256) external;
    function getNonce(address) external view returns (uint64);
    function setNonceUnsafe(address, uint64) external;
    function load(address, bytes32) external view returns (bytes32);
    function snapshotState() external returns (uint256);
    function revertToState(uint256) external returns (bool);
    function store(address, bytes32, bytes32) external;
}
function accessCost(address account) view returns (uint256 cost) {
    assembly {
        let start := gas()
        mstore(0, extcodesize(account))
        cost := sub(start, gas())
    }
}
contract SetupRestorer {
    function restore(Vm vm, uint256 id, bytes calldata payment) external {
        require(vm.revertToState(id));
        vm.cool(address(this));
        vm.executeTransaction(payment);
        require(accessCost(address(this)) >= 2500, "signed payment warmed the helper");
    }
}
contract SignedTest {
    Vm constant vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
    // Chain 31337, nonce zero. The 21k transaction sends one wei to 0xbeef.
    address constant payer = 0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266;
    bytes constant payment = hex"f86580843b9aca0082520894000000000000000000000000000000000000beef018082f4f5a0d29e2619e842e8aee74369f019733302746b0b0a2e1a9b384a31ccbec94855dca07c53793b91cb6cd962b9e762943f4bc71685bdcc957b59794bc4089344aa0c63";
    // The 100k transaction calls 0x2345 with enough gas to write storage.
    address constant sender = 0x7E5F4552091A69125d5DfCb7b8C2659029395Bdf;
    bytes constant request = hex"f8628001830186a0940000000000000000000000000000000000002345808082f4f6a06fb79c0399752dd2247df5c4d98196823041bcff7d20d0fed52b14bcd0093706a03c422cfb91e0a65349e816ddb1a9ce0b1d7f7d1aa4d7ac2510649f1aa38ddcad";
    address constant target = address(0x2345);
    bytes constant revert42 = hex"6001600055602a60005260206000fd";
    // From sender at nonce zero. The constructor stores 42 and deploys code returning 42.
    bytes constant creation = hex"02f86c827a69800107830249f080809b602a600055600a6011600039600a6000f3602a60005260206000f3c080a019e81921e63a1a160f559686498b772b0fb31219e3839db9dce6d54a451b7658a01a74871d0cd7db79598632f509f461ecdfe391c05639a8b116638ebcd61176a7";
    // The signed type-4 call to target delegates authority to 0x4567.
    address constant authority = 0x2B5AD5c4795c026514f8317c7a215E218DcCD6cF;
    bytes constant authorized = hex"04f8c5827a69800107830249f09400000000000000000000000000000000000023458080c0f85ef85c827a699400000000000000000000000000000000000045678080a0c3c3b8c41ef0af161ebd85085e4473d91734faa0e4ee30338c93ec3c1bc42332a012dc9b82cea762cea4a90121c43dd0b9dfa2ccb4f107af863ac5f634b6602f5c80a059df2ea3a241c4eebfceea65ddf0c565c1bbd87aae7d05c67b6e522790a16de8a05a96b5186107d969a804478eb25df30368eff0c16470365bb175bce8fe88ed00";
    uint256 parentValue;
    uint256 setupSnapshot;

    function setUp() external {
        vm.deal(payer, 1 ether);
        vm.deal(sender, 1 ether);
        setupSnapshot = vm.snapshotState();
    }
    function testHalt() external {
        vm.etch(address(0xbeef), hex"fe");
        vm.executeTransaction(payment);
    }
    function testRevert() external {
        vm.etch(target, revert42);
        vm.executeTransaction(request);
    }
    function testCaughtHalt() external {
        vm.etch(address(0xbeef), hex"6000");
        try vm.executeTransaction(payment) { revert(); } catch (bytes memory reason) {
            require(keccak256(reason) == keccak256(abi.encodeWithSignature(
                "CheatcodeError(string)", "vm.executeTransaction: transaction halted: OutOfGas")));
        }
        require(vm.getNonce(payer) == 1 && payer.balance == 1 ether && address(0xbeef).balance == 0);
    }
    function testCaughtRevert() public {
        vm.etch(target, revert42);
        try vm.executeTransaction(request) { revert(); } catch (bytes memory reason) {
            require(keccak256(reason) == keccak256(abi.encodeWithSignature(
                "CheatcodeError(string)", "vm.executeTransaction: transaction reverted: 0x000000000000000000000000000000000000000000000000000000000000002a")));
        }
        require(vm.getNonce(sender) == 1 && sender.balance == 1 ether && vm.load(target, 0) == 0);
    }
    function testEnclosingRevert() external {
        try this.testRevert() { revert(); } catch {}
        require(vm.getNonce(sender) == 1 && target.code.length == 0);
    }
    function payThenRevert() external {
        parentValue = 7;
        (bool sent,) = address(0xbeef).call{value: 10}("");
        require(sent);
        vm.executeTransaction(payment);
        revert("parent");
    }
    function testSuccessfulTransactionSurvivesParentRevert() external {
        try this.payThenRevert() { revert(); } catch Error(string memory reason) {
            require(keccak256(bytes(reason)) == keccak256("parent"));
        }
        require(parentValue == 0 && vm.getNonce(payer) == 1);
        require(payer.balance == 1 ether - 1 && address(0xbeef).balance == 1);
    }
    function fundAndPayThenRevert() external {
        (bool sent,) = payer.call{value: 1}("");
        require(sent);
        vm.executeTransaction(payment);
        revert("undo");
    }
    function testReplayRevertedFunding() external {
        vm.deal(payer, 0);
        try this.fundAndPayThenRevert() { revert(); } catch {}
    }
    function testReplayIndependentFunding() external {
        vm.deal(payer, 1);
        uint256 funds = address(this).balance;
        try this.fundAndPayThenRevert() { revert(); } catch Error(string memory reason) {
            require(keccak256(bytes(reason)) == keccak256("undo"));
        }
        require(address(this).balance == funds && vm.getNonce(payer) == 1);
        require(payer.balance == 0 && address(0xbeef).balance == 1);
    }
    function executeThenRevert(bytes calldata envelope) external {
        parentValue = 7;
        vm.executeTransaction(envelope);
        revert("parent");
    }
    function testStorageSurvivesParentRevert() external {
        vm.store(target, 0, bytes32(uint256(5)));
        vm.etch(target, hex"6000600055600960015500");
        try this.executeThenRevert(request) { revert(); } catch {}
        require(parentValue == 0 && vm.getNonce(sender) == 1);
        require(vm.load(target, 0) == 0 && uint256(vm.load(target, bytes32(uint256(1)))) == 9);
    }
    function writeTwice() external {
        vm.etch(target, hex"600160005500");
        vm.executeTransaction(request);
        vm.setNonceUnsafe(sender, 0);
        vm.etch(target, hex"600260005500");
        vm.executeTransaction(request);
        revert();
    }
    function testOrderedWritesAndSnapshot() external {
        uint256 id = vm.snapshotState();
        try this.writeTwice() { revert(); } catch {}
        require(target.code.length == 0 && uint256(vm.load(target, 0)) == 2);
        require(vm.getNonce(sender) == 1);
        require(vm.revertToState(id));
        require(vm.getNonce(sender) == 0 && vm.load(target, 0) == 0);
    }
    function restoreExecuteAndRevert(uint256 id, bytes calldata envelope) external {
        require(vm.revertToState(id));
        vm.executeTransaction(envelope);
        revert();
    }
    function testSignedNonceAfterSnapshotRollback() external {
        uint256 id = vm.snapshotState();
        vm.setNonceUnsafe(sender, 5);
        try this.restoreExecuteAndRevert(id, request) { revert(); } catch {}
        require(vm.getNonce(sender) == 6);
    }
    function testSignedPaymentAfterSnapshotRollback() external {
        uint256 id = vm.snapshotState();
        vm.deal(payer, 80);
        vm.deal(address(0xbeef), 10);
        try this.restoreExecuteAndRevert(id, payment) { revert(); } catch {}
        require(payer.balance == 79 && address(0xbeef).balance == 11);
    }
    function testReplayMissingFunds() external {
        uint256 id = vm.snapshotState();
        vm.deal(payer, 0);
        try this.restoreExecuteAndRevert(id, payment) {} catch {}
    }
    function testReplayRecipientFull() external {
        uint256 id = vm.snapshotState();
        vm.deal(address(0xbeef), type(uint256).max);
        try this.restoreExecuteAndRevert(id, payment) {} catch {}
    }
    function testReplayExactLimits() external {
        uint256 id = vm.snapshotState();
        vm.deal(payer, 1);
        vm.deal(address(0xbeef), type(uint256).max - 1);
        try this.restoreExecuteAndRevert(id, payment) { revert(); } catch {}
        require(payer.balance == 0 && address(0xbeef).balance == type(uint256).max);
        require(vm.getNonce(payer) == 1);
    }
    function testAuthorizationAfterSnapshotRollback() external {
        vm.etch(target, revert42);
        uint256 id = vm.snapshotState();
        vm.setNonceUnsafe(sender, 5);
        vm.setNonceUnsafe(authority, 2);
        try this.restoreExecuteAndRevert(id, authorized) { revert(); } catch {}
        require(vm.getNonce(sender) == 6 && vm.getNonce(authority) == 3);
    }
    function dealAndPay(bool undo) external {
        vm.deal(address(0xbeef), 20);
        (bool sent,) = address(0xbeef).call{value: 10}("");
        require(sent);
        vm.executeTransaction(payment);
        if (undo) revert();
    }
    function restoreAndCallChild(uint256 id, bool undo) external {
        require(vm.revertToState(id));
        try this.dealAndPay(undo) {} catch {}
        revert();
    }
    function testNestedPaymentAfterSnapshotRollback(bool undo) external {
        uint256 id = vm.snapshotState();
        vm.setNonceUnsafe(payer, 7);
        vm.deal(payer, 80);
        vm.deal(address(0xbeef), 10);
        try this.restoreAndCallChild(id, undo) { revert(); } catch {}
        // The deal and signed credit persist. The ordinary transfer rolls back.
        require(address(0xbeef).balance == 21 && payer.balance == 79 && vm.getNonce(payer) == 8);
    }
    function deploy(bool undo) external {
        vm.executeTransaction(creation);
        if (undo) revert();
    }
    function nestedCreate(bool undo) external {
        try this.deploy(undo) {} catch {}
        require(vm.getNonce(sender) == 1);
        revert("parent");
    }
    function testNestedCreate(bool undo) external {
        address created = vm.computeCreateAddress(sender, 0);
        require(created.code.length == 0 && vm.getNonce(sender) == 0);
        try this.nestedCreate(undo) { revert(); } catch Error(string memory reason) {
            require(keccak256(bytes(reason)) == keccak256("parent"));
        }
        require(vm.getNonce(sender) == 1 && vm.getNonce(created) == 1);
        require(keccak256(created.code) == keccak256(hex"602a60005260206000f3"));
        require(uint256(vm.load(created, 0)) == 42);
    }
    function checkAuthorization(bytes memory code, string memory message) internal {
        vm.etch(target, code);
        try this.executeThenRevert(authorized) { revert(); } catch (bytes memory reason) {
            require(keccak256(reason) == keccak256(abi.encodeWithSignature("CheatcodeError(string)", message)));
        }
        require(parentValue == 0 && vm.load(target, 0) == 0);
        require(vm.getNonce(sender) == 1 && vm.getNonce(authority) == 1);
        require(keccak256(authority.code) == keccak256(abi.encodePacked(hex"ef0100", address(0x4567))));
    }
    function testAuthorizationSurvivesReverts() external {
        checkAuthorization(revert42, "vm.executeTransaction: transaction reverted: 0x000000000000000000000000000000000000000000000000000000000000002a");
    }
    function testAuthorizationSurvivesHalt() external {
        checkAuthorization(hex"fe", "vm.executeTransaction: transaction halted: InvalidFEOpcode");
    }
    function testTransactionWarmth() external {
        require(address(0xbeef).code.length == 0);
        vm.cool(address(0xbeef));
        try this.executeThenRevert(payment) { revert(); } catch {}
        // Address constants can add different instruction costs around EXTCODESIZE.
        require(accessCost(payer) < 1000);
        require(accessCost(address(0xbeef)) >= 2500);
    }
    function ping() external pure returns (uint256) { return 42; }
    function snapshotInChild() external returns (uint256) { return vm.snapshotState(); }
    function checkCooledHarness(bool useStaticCall) internal {
        // From sender at nonce zero, calling ping() at the default suite address.
        bytes memory envelope = hex"f8668001830186a0947fa9385be102ac3eac297483dd6233d62b3e149680845c36b18682f4f6a016acb2fd1fc9eb28872042648fc3703c9d45ed152d3173c4b433019a73fc1139a00b2d9e4afee9beea1dde90b46e4910c4690bb1a83c831d1f668438693595722a";
        if (useStaticCall) require(this.ping() == 42);
        else vm.cool(address(this));
        require(abi.decode(vm.executeTransaction(envelope), (uint256)) == 42);
        require(accessCost(address(this)) >= 2500, "signed call warmed the harness");
        require(accessCost(address(this)) < 1000, "access did not warm the harness");
    }
    function testCooledHarness() external {
        checkCooledHarness(false);
    }
    /// forge-config: default.isolate = true
    function testCooledHarnessAfterStaticCall() external {
        checkCooledHarness(true);
    }
    function testCooledHarnessAfterRestore() external {
        uint256 id = this.snapshotInChild();
        require(vm.revertToState(id));
        checkCooledHarness(false);
    }
    function restoreAndCheckHarness(uint256 id) public {
        require(vm.revertToState(id));
        checkCooledHarness(false);
    }
    function testCooledHarnessAfterSetupRestore() external {
        restoreAndCheckHarness(setupSnapshot);
    }
    function testCooledHarnessInSelfCall() external {
        this.restoreAndCheckHarness(setupSnapshot);
    }
    function testCooledCallersAfterHelperRestore() external {
        // Restoration removes the helper's temporary code before the 21k payment.
        vm.etch(address(0xbeef), type(SetupRestorer).runtimeCode);
        SetupRestorer(address(0xbeef)).restore(vm, setupSnapshot, payment);
        checkCooledHarness(false);
    }
    function testSetupLoadsExpire() external {
        require(vm.revertToState(setupSnapshot));
        // Only setUp loaded the sender, so the signed call should warm it.
        vm.cool(sender);
        vm.executeTransaction(request);
        require(accessCost(sender) < 1000, "setup loaded history carried over");
    }
    function testValueOnly() external {
        vm.deal(payer, 1);
        vm.executeTransaction(payment);
        require(payer.balance == 0 && address(0xbeef).balance == 1 && vm.getNonce(payer) == 1);
    }
    function testInsufficientValue() external {
        vm.deal(payer, 0);
        try vm.executeTransaction(payment) { revert(); } catch (bytes memory reason) {
            require(keccak256(reason) == keccak256(abi.encodeWithSignature(
                "CheatcodeError(string)", "vm.executeTransaction: transaction execution failed: transaction validation error: lack of funds (0) for max fee (1)")));
        }
        require(vm.getNonce(payer) == 0 && address(0xbeef).balance == 0);
    }
    function testFeeEnvironment() external {
        vm.fee(123 gwei);
        // Return BASEFEE, GASPRICE and the sender balance during execution.
        vm.etch(target, hex"486000523a602052333160405260606000f3");
        (uint256 base, uint256 price, uint256 balance) =
            abi.decode(vm.executeTransaction(request), (uint256, uint256, uint256));
        require(base == 123 gwei && price == 1 && balance == 1 ether);
        require(block.basefee == 123 gwei && sender.balance == 1 ether);
    }
    function testZeroPriceOverride() external {
        vm.txGasPrice(0);
        vm.etch(target, hex"3a60005260206000f3");
        require(abi.decode(vm.executeTransaction(request), (uint256)) == 0);
    }
    function testRejectReplay() external {
        vm.executeTransaction(payment);
        try vm.executeTransaction(payment) { revert(); } catch (bytes memory reason) {
            require(keccak256(reason) == keccak256(abi.encodeWithSignature(
                "CheatcodeError(string)", "vm.executeTransaction: transaction execution failed: transaction validation error: nonce 0 too low, expected 1")));
        }
        require(vm.getNonce(payer) == 1 && address(0xbeef).balance == 1);
    }
    function testSuccess() external {
        vm.executeTransaction(payment);
        require(address(0xbeef).balance == 1 && payer.balance == 1 ether - 1);
        vm.etch(target, hex"6001600055602a60005260206000f3");
        require(abi.decode(vm.executeTransaction(request), (uint256)) == 42);
        require(vm.getNonce(sender) == 1 && uint256(vm.load(target, 0)) == 1);
    }
}
''')
    expected = {
        'testHalt()': 'failed', 'testRevert()': 'failed',
        'testCaughtHalt()': 'passed', 'testCaughtRevert()': 'passed',
        'testEnclosingRevert()': 'passed', 'testSuccess()': 'passed',
        'testValueOnly()': 'passed', 'testInsufficientValue()': 'passed',
        'testReplayRevertedFunding()': 'failed', 'testReplayIndependentFunding()': 'passed',
        'testFeeEnvironment()': 'passed', 'testZeroPriceOverride()': 'passed',
        'testRejectReplay()': 'passed',
        'testSuccessfulTransactionSurvivesParentRevert()': 'passed',
        'testStorageSurvivesParentRevert()': 'passed', 'testNestedCreate(bool)': 'passed',
        'testOrderedWritesAndSnapshot()': 'passed', 'testTransactionWarmth()': 'passed',
        'testCooledHarness()': 'passed', 'testCooledHarnessAfterRestore()': 'passed',
        'testCooledHarnessAfterSetupRestore()': 'passed', 'testSetupLoadsExpire()': 'passed',
        'testCooledHarnessInSelfCall()': 'passed', 'testCooledCallersAfterHelperRestore()': 'passed',
        'testCooledHarnessAfterStaticCall()': 'passed',
        'testSignedNonceAfterSnapshotRollback()': 'passed', 'testSignedPaymentAfterSnapshotRollback()': 'passed',
        'testReplayMissingFunds()': 'failed', 'testReplayRecipientFull()': 'failed', 'testReplayExactLimits()': 'passed',
        'testAuthorizationAfterSnapshotRollback()': 'passed', 'testNestedPaymentAfterSnapshotRollback(bool)': 'passed',
        'testAuthorizationSurvivesReverts()': 'passed', 'testAuthorizationSurvivesHalt()': 'passed',
    }
    for mode in ('--isolate', '--no-isolate'):
        rows = expect_outcomes(run(compiler, project, env, mode, '--fuzz-runs', '8'), expected)
        assert rows['testNestedCreate(bool)']['fuzz']['runs'] == 8, rows
        assert rows['testNestedPaymentAfterSnapshotRollback(bool)']['fuzz']['runs'] == 8, rows
        for name in ('testReplayMissingFunds()', 'testReplayRevertedFunding()'):
            assert 'would overdraw' in rows[name]['detail'], rows
        assert 'would overflow' in rows['testReplayRecipientFull()']['detail'], rows
        assert rows['testHalt()']['detail'] == 'vm.executeTransaction: transaction halted: InvalidFEOpcode', rows
        assert rows['testRevert()']['detail'] == f'vm.executeTransaction: transaction reverted: 0x{42:064x}', rows
    for name in ('testHalt', 'testRevert'):
        expect_outcomes(run(compiler, project, env, '--match-test', name), {name + '()': 'failed'})


def check_events(compiler, project, env):
    write_project(project, EVENTS)
    rows = expect_outcomes(run(compiler, project, env), {
        'testDirect()': 'passed',
        'testBeforeChild()': 'passed',
        'testSameFrameAndChild()': 'passed',
        'testNested()': 'passed',
        'testNestedTemplateHasWrongEmitter()': 'failed',
        'testNestedActualHasRightEmitter()': 'passed',
        'testRevertedTemplateIndexIsReusable()': 'passed',
        'testRevertedMatchIndexIsReusable()': 'passed',
        'testNestedOneActualLog()': 'failed',
        'testNestedTwoActualLogs()': 'passed',
        'testNestedForwardBroad()': 'passed',
        'testNestedReverseBroad()': 'failed',
        'testNestedForwardExact()': 'passed',
        'testNestedReverseExact()': 'failed',
        'testNestedLaterLogs()': 'passed',
        'testNestedLogsAfterChildDeadline()': 'failed',
        'testOnlyTemplates()': 'failed',
        'testWrongOrder()': 'failed',
    })
    for name in ('testOnlyTemplates()', 'testWrongOrder()', 'testNestedTemplateHasWrongEmitter()', 'testNestedOneActualLog()'):
        assert rows[name]['detail'] == 'ExpectedEventNotObserved', rows[name]


def check_deployment_limit(compiler, project, env):
    write_project(project, LARGE_DEPLOYMENT)
    expected = {'testLargeDeployment()': 'passed'}
    expect_outcomes(run(compiler, project, env), expected)
    config = project / 'foundry.toml'
    config.write_text('')
    expect_outcomes(run(compiler, project, env), expected)
    config.write_text('[profile.default]\ncode_size_limit = 24576\n')
    expect_outcomes(run(compiler, project, env), {'testLargeDeployment()': 'failed'})


def check_deployment_warnings(compiler, project, env):
    payload = hashlib.shake_256(b'deployment size fixture').hexdigest(50_000)
    write_project(project, '''
import "./Checks.sol";
contract Production is Payload { bool public constant IS_TEST = false; function touch() external {} }
contract Invariants {
    Production handler;
    function setUp() external { uint unused; handler = new Production(); }
    function invariant_ready() external view { require(address(handler) != address(0)); }
}
''')
    header = '// SPDX-License-Identifier: UNLICENSED\npragma solidity >=0.8.0;\n'
    (project / 'test/Checks.sol').write_text(header + '''
import "../src/Payload.sol";
abstract contract BaseCase { function testInherited() external pure {} }
contract Checks is BaseCase, Payload {}
''')
    (project / 'src').mkdir()
    (project / 'src/Payload.sol').write_text(header + '''
abstract contract Payload {
    function payload() external pure returns (bytes memory) { return hex"PAYLOAD"; }
}
contract Inspector is Payload { bool public IS_SCRIPT = false; function testConnection() external pure {} }
abstract contract ForgeBase { bool public IS_TEST = true; }
contract Symbolic is ForgeBase, Payload { function check_value() external pure {} }
abstract contract ScriptBase { bool public IS_SCRIPT = true; }
contract Deploy is ScriptBase { function run() external returns (Inspector) { return new Inspector(); } }
'''.replace('PAYLOAD', payload))
    # Without metadata, the invariant catalog compiles runtime code for every contract.
    args = ('--no-cbor-metadata', '--invariant-runs', '1', '--invariant-depth', '1')
    serial = run(compiler, project, env, *args)
    expect_outcomes(serial, {'testInherited()': 'passed', 'invariant_ready()': 'passed'})
    (project / 'oksolc.toml').write_text('parallel = true\njobs = 2\n')
    filtered = run(compiler, project, env, *args, '--match-contract', 'Invariants')
    expect_outcomes(filtered, {'invariant_ready()': 'passed'})
    for result in (serial, filtered):
        warnings = [w for w in result.stderr.split('Warning: ') if w.startswith(('Contract code size', 'Contract initcode size'))]
        expected = {(name, kind) for name in ('Production', 'Inspector') for kind in ('code', 'initcode')}
        assert len(warnings) == len(expected), result.stderr
        assert {(re.search(r'\| contract (\w+)', w)[1], w.split()[1]) for w in warnings} == expected, result.stderr
        assert 'Unused local variable' in result.stderr, result.stderr

    compiled = subprocess.run([compiler, 'compile', '--no-cache', '--solc-version', '0.8.36', 'test/Case.t.sol'],
                              cwd=project, env=env, text=True, capture_output=True, check=True, timeout=90)
    warnings = json.loads(compiled.stdout)['errors']
    for name in ('Production', 'Inspector', 'Checks', 'Symbolic', 'Invariants', 'Deploy'):
        codes = {w['errorCode'] for w in warnings if f'contract {name} ' in w['formattedMessage']}
        assert {'5574', '3860'} <= codes, (name, codes)


def check_warning_output(compiler, project, env):
    write_project(project, '''
import "../lib/Vendor.sol";
import "../lib-extra/Own.sol";
import "../fixtures/Hidden.sol";
import "Included.sol";
contract Cases {
    uint n;
    function testFirst() external { require(n == 0); }
    function testSecond() external { require(n == 0); }
    function testPure() external { require(1 == 1); }
}
''')
    (project / '.git').mkdir()
    header = '// SPDX-License-Identifier: UNLICENSED\npragma solidity >=0.8.0;\n'
    for directory, name in [('lib', 'Vendor'), ('lib-extra', 'Own'), ('fixtures', 'Hidden')]:
        folder = project / directory
        folder.mkdir()
        (folder / f'{name}.sol').write_text(header + f'contract {name} {{ function f() external pure {{ uint unused; }} }}')
    hidden = project / 'fixtures/Hidden.sol'
    included = project / 'lib/Included.sol'
    included.write_text(header + 'contract Included { function f() external pure { uint unused; } }')
    config = project / 'foundry.toml'
    config.write_text('[profile.default]\nignored_warnings_from = ["./lib/", ' + json.dumps(str(hidden)) +
                      ']\n[profile.ci]\nignored_warnings_from = []\n')

    def execute(*args, profile='default'):
        return subprocess.run([compiler, 'test', '--base-path', str(project), '--include-path', str(project / 'lib'), *args],
                              cwd=project / 'test', env={**env, 'FOUNDRY_PROFILE': profile},
                              text=True, capture_output=True, timeout=90)

    view = 'Function state mutability can be restricted to view'
    compact = execute()
    assert compact.returncode == 0 and '2 functions can be marked view' in compact.stderr, compact
    assert view not in compact.stderr and 'can be restricted to pure' in compact.stderr, compact
    verbose = execute('--verbose')
    result = execute('--json')
    assert 'Compile cached' in verbose.stdout and verbose.stderr.count(view) == result.stderr.count(view) == 2, verbose
    assert json.loads(result.stdout)['summary']['passed'] == 3, result
    for output in (compact, verbose, result):
        assert 'lib-extra/Own.sol' in output.stderr and 'lib/Vendor.sol' not in output.stderr and 'fixtures/Hidden.sol' not in output.stderr
        assert 'Included.sol' not in output.stderr, output
    unfiltered = execute('--verbose', profile='ci')
    assert unfiltered.returncode == 0 and 'lib/Vendor.sol' in unfiltered.stderr and 'fixtures/Hidden.sol' in unfiltered.stderr
    assert 'Compile cached' in execute().stdout

    # The same source-unit name and bytes can resolve to a different file.
    shadow = project / included.name
    shadow.write_bytes(included.read_bytes())
    assert 'Included.sol' in execute().stderr
    assert 'Compile cached' in execute().stdout
    shadow.unlink()
    assert 'Included.sol' not in execute().stderr

    vendor = project / 'lib/Vendor.sol'
    # Hidden diagnostics must not exhaust the compiler's 256-warning limit.
    locals_ = ''.join(f'uint unused{i};' for i in range(270))
    vendor.write_text(header + 'contract Vendor { function f() external pure {' + locals_ + '} }')
    noisy = execute()
    assert noisy.returncode == 0 and 'lib-extra/Own.sol' in noisy.stderr and '256 warnings' not in noisy.stderr, noisy
    vendor.write_text(header + 'contract Vendor { function f() external { missing(); } }')
    broken = execute('--json')
    assert broken.returncode == 1 and json.loads(broken.stdout)['compile_errors'] and 'lib/Vendor.sol' in broken.stderr, broken


def check_zero_limits(compiler, project, env):
    write_project(project, '''
contract Limits {
    function testUnit() external pure {}
    function testFuzz(uint256) external pure {}
    function invariant_ok() external pure {}
}
''')
    for flag in ('--invariant-runs', '--invariant-depth'):
        expect_outcomes(run(compiler, project, env, '--fuzz-runs', '0', flag, '0'), {
            'testUnit()': 'passed', 'testFuzz(uint256)': 'unsupported', 'invariant_ok()': 'unsupported',
        })
    expect_outcomes(run(compiler, project, env, '--match-test', 'testUnit', '--fuzz-runs', '0',
                        '--invariant-runs', '0'), {'testUnit()': 'passed'})


def check_inline_fuzz(compiler, project, env):
    write_project(project, '''
/// forge-config: default.fuzz.runs = 4
/// forge-config: ci.fuzz.runs = 5
contract Inline {
    function testContract(uint256) external pure {}
    /// forge-config: default.fuzz.runs = 2
    function testMethod(uint256) external pure {}
    /// forge-config: ci.fuzz.runs=1
    function testCi(uint256) external pure {}
}
contract Other {
    function testPlain(uint256) external pure {}
    /// forge-config: default.fuzz.runs = 3
    function testFallback(uint256) external pure {}
}
''')
    (project / 'foundry.toml').write_text('[profile.default.fuzz]\nruns = 7\n[profile.ci.fuzz]\nruns = 8\n')
    names = ['testContract', 'testMethod', 'testCi', 'testPlain', 'testFallback']
    expected = {name + '(uint256)': 'passed' for name in names}
    for profile, flags, counts in [
        ('default', [], [4, 2, 4, 7, 3]),
        ('ci', ['--test-jobs', '2', '--overlap'], [5, 5, 1, 8, 3]),
        ('ci', ['--fuzz-runs', '9'], [5, 5, 1, 9, 3]),
    ]:
        rows = expect_outcomes(run(compiler, project, dict(env, FOUNDRY_PROFILE=profile), *flags), expected)
        assert [rows[k]['fuzz']['runs'] for k in expected] == counts, rows
    expect_outcomes(run(compiler, project, env, '--fuzz-runs', '0'), dict.fromkeys(expected, 'unsupported'))
    (project / 'test' / 'Invalid.t.sol').write_text('''
contract Invalid {
    /// forge-config: default.fuzz.runs = 4294967296
    function testInvalid(uint256) external pure {}
    /// forge-config: default.fuzz.runs = 0
    function testDisabled(uint256) external pure {}
}''')
    rows = expect_outcomes(run(compiler, project, env, '--match-contract', 'Invalid'), {
        'testInvalid(uint256)': 'failed', 'testDisabled(uint256)': 'unsupported',
    })
    assert 'fuzz.runs' in rows['testInvalid(uint256)']['detail'], rows


def check_inline_invariants(compiler, project, env):
    write_project(project, '''
contract Handler {
    uint256 public count;
    function act() external { ++count; }
}
/// forge-config: default.invariant.runs = 2
/// forge-config: ci.invariant.depth = 5
contract Counts {
    Handler handler;
    function setUp() external { handler = new Handler(); }
    function invariant_contract() external view { require(handler.count() <= 5); }
    /// forge-config: default.invariant.depth = 3
    /// forge-config: ci.invariant.runs = 1
    function invariant_method() external view { require(handler.count() <= 5); }
    /// forge-config: default.invariant.runs = 3
    /// forge-config: default.invariant.depth = 2
    /// forge-config: ci.invariant.depth = 1
    function invariant_both() external view { require(handler.count() <= 2); }
}
''')
    (project / 'foundry.toml').write_text(
        '[profile.default.invariant]\nruns = 7\ndepth = 4\n[profile.ci.invariant]\nruns = 8\n')
    expected = {f'invariant_{name}()': 'passed' for name in ('contract', 'method', 'both')}
    for profile, flags, counts in [
        ('default', ['--test-jobs', '1'], [(2, 8), (2, 6), (3, 6)]),
        ('ci', ['--test-jobs', '3', '--overlap'], [(2, 10), (1, 5), (3, 3)]),
        ('default', ['--invariant-runs', '9', '--invariant-depth', '1'], [(2, 2), (2, 6), (3, 6)]),
    ]:
        rows = expect_outcomes(run(compiler, project, dict(env, FOUNDRY_PROFILE=profile), *flags), expected)
        stats = [rows[k]['invariant'] for k in expected]
        assert [(s['runs'], s['calls']) for s in stats] == counts, rows
    for flag in ('--invariant-runs', '--invariant-depth'):
        expect_outcomes(run(compiler, project, env, flag, '0'), dict.fromkeys(expected, 'unsupported'))
    (project / 'test' / 'Invalid.t.sol').write_text('''
contract Invalid {
    /// forge-config: default.invariant.runs = -1
    function invariant_runs() external pure {}
    /// forge-config: default.invariant.depth = 4294967296
    function invariant_depth() external pure {}
    /// forge-config: default.invariant.depth = 0
    function invariant_disabled() external pure {}
}''')
    rows = expect_outcomes(run(compiler, project, env, '--match-contract', 'Invalid'), {
        'invariant_runs()': 'failed', 'invariant_depth()': 'failed', 'invariant_disabled()': 'unsupported',
    })
    for key in ('runs', 'depth'):
        assert f'invariant.{key}' in rows[f'invariant_{key}()']['detail'], rows


def check_shared_invariants(compiler, project, env):
    write_project(project, '''
function mark(uint256 n) view {
    (bool ok,) = address(uint160(uint88(bytes11("console.log")))).staticcall(
        abi.encodeWithSignature("log(uint256)", n));
    require(ok);
}
contract Handler {
    uint256 public n;
    function act(uint256) external { mark(7001); ++n; }
}
contract Shared {
    Handler h;
    bool dirty;
    function setUp() external { h = new Handler(); }
    function invariant_initial() external pure { revert("initial"); }
    function invariant_pairA() external { dirty = true; require(h.n() < 2, "first"); }
    function invariant_pairB() external view { require(!dirty); require(h.n() < 2, "second"); }
    /// forge-config: split.invariant.depth = 3
    function invariant_third() external view { require(h.n() < 3, "third"); }
    function invariant_valid() external view { require(!dirty && h.n() <= 4); }
    function afterInvariant() external view { mark(7002); require(h.n() == 4); }
    function testBaseline() external view { require(!dirty && h.n() == 0); }
}
''')
    (project / '.git').mkdir()
    (project / 'foundry.toml').write_text('[profile.default.invariant]\nruns=2\ndepth=4\n[profile.split]\n')
    opts = ('--fuzz-seed', '123')
    failures = {f'invariant_{name}()': 'failed' for name in ('initial', 'pairA', 'pairB', 'third')}
    expected = {**failures, 'invariant_valid()': 'passed', 'testBaseline()': 'passed'}
    serial = run(compiler, project, env, *opts, '--show-logs')
    rows = expect_outcomes(serial, expected)
    assert serial.stderr.count('console 7001') == 8 and serial.stderr.count('console 7002') == 2, serial
    assert rows['invariant_valid()']['invariant']['calls'] == 8, rows
    traces = [rows[name]['invariant']['counterexample'] for name in failures]
    assert [len(t) for t in traces] == [0, 2, 2, 3], rows
    assert traces[1] == traces[2] == traces[3][:2], rows
    for name, reason in zip(failures, ('initial', 'first', 'second', 'third')):
        assert rows[name]['detail'] == reason, rows
    parallel = run(compiler, project, env, *opts, '--overlap', '--test-jobs', '3')
    assert expect_outcomes(parallel, expected) == rows, parallel
    replay = expect_outcomes(run(compiler, project, env, '--rerun-failed'), failures)
    assert replay == {k: rows[k] for k in failures}, replay
    for flags in (('--match-test', 'invariant_third'), ('--rerun', 'test/Case.t.sol:Shared.invariant_third()')):
        only = expect_outcomes(run(compiler, project, env, *opts, *flags), {'invariant_third()': 'failed'})
        assert only['invariant_third()'] == rows['invariant_third()'], only

    # Different depths split the selected suite. Filtering out that method
    # allows the remaining two predicates to share again.
    split = dict(env, FOUNDRY_PROFILE='split')
    separate = run(compiler, project, split, *opts, '--show-logs')
    expect_outcomes(separate, expected)
    assert separate.stderr.count('console 7001') == 15, separate
    pair = run(compiler, project, split, *opts, '--show-logs', '--match-test', 'invariant_pair')
    expect_outcomes(pair, {k: v for k, v in failures.items() if 'pair' in k})
    assert pair.stderr.count('console 7001') == 2, pair

    (project / 'test/Case.t.sol').write_text('''
contract Reverter { function act() external { revert("handler"); } }
contract Policies {
    Reverter h;
    function setUp() public { h = new Reverter(); }
    function invariant_early() public pure { revert("early"); }
    function invariant_first() public pure {}
    /// forge-config: split.invariant.fail_on_revert = true
    function invariant_second() public pure {}
}''')
    strict = expect_outcomes(run(compiler, project, env, '--invariant-fail-on-revert'), {
        'invariant_early()': 'failed', 'invariant_first()': 'failed', 'invariant_second()': 'failed',
    })
    assert strict['invariant_early()']['detail'] == 'early', strict
    assert strict['invariant_first()'] == strict['invariant_second()'], strict
    assert strict['invariant_second()']['detail'] == 'handler', strict
    policies = expect_outcomes(run(compiler, project, split), {
        'invariant_early()': 'failed', 'invariant_first()': 'passed', 'invariant_second()': 'failed',
    })
    assert policies['invariant_first()']['invariant']['reverts'] == 8, policies
    assert policies['invariant_second()']['invariant']['reverts'] == 1, policies


def check_gas_limit(compiler, project, env):
    write_project(project, '''
contract GasTest {
    constructor() { require(gasleft() > 30_000_000); }
    function testGasBudget() external view {
        require(block.gaslimit == 1_073_741_824 && gasleft() > 30_000_000);
    }
}
''')
    expect_outcomes(run(compiler, project, env), {'testGasBudget()': 'passed'})
    rows = expect_outcomes(run(compiler, project, env, '--gas-limit', '30000000'), {'testGasBudget()': 'failed'})
    assert rows['testGasBudget()']['phase'] == 'deploy', rows
    config = project / 'foundry.toml'
    config.write_text('[profile.default]\ngas_limit = 30_000_000\n[profile.ci]\ngas_limit = "1073741824"\n')
    rows = expect_outcomes(run(compiler, project, env), {'testGasBudget()': 'failed'})
    assert rows['testGasBudget()']['phase'] == 'deploy', rows
    expect_outcomes(run(compiler, project, dict(env, FOUNDRY_PROFILE='ci')), {'testGasBudget()': 'passed'})
    expect_outcomes(run(compiler, project, env, '--gas-limit', '1073741824'), {'testGasBudget()': 'passed'})
    (project / 'test' / 'Case.t.sol').write_text('''
contract GasTest {
    function setUp() external view { require(block.gaslimit == 30_000_000); }
    function testGasBudget() external view {
        require(gasleft() <= 30_000_000 && gasleft() > 29_000_000);
        require(block.gaslimit == 30_000_000);
    }
}''')
    expect_outcomes(run(compiler, project, env, cwd=project / 'test'), {'testGasBudget()': 'passed'})
    for invalid in ('0', '"9223372036854775808"'):
        config.write_text(f'gas_limit = {invalid}\n')
        result = run(compiler, project, env)
        assert result.returncode == 1 and 'InvalidGasLimit' in result.stderr, result


def check_skip(compiler, project, env):
    write_project(project, '''
import {Value} from "./Skipped.t.sol";
contract Included {
    function testImport() external pure { require(Value.number() == 42); }
}''')
    (project / '.git').mkdir()
    tests = project / 'test'
    (tests / 'Skipped.t.sol').write_text('''
library Value { function number() internal pure returns (uint256) { return 42; } }
contract Excluded { function testExcluded() public pure { revert(); } }
''')
    nested = tests / 'nested'
    nested.mkdir()
    (nested / 'Broken.t.sol').write_text('contract Broken { function invalid( }')
    (nested / 'LegacyCase.sol').write_text('contract Legacy { function testLegacy() external pure { revert(); } }')
    config = project / 'foundry.toml'
    config.write_text('''[profile.default]
skip = ["./test/Skipped.t.sol", "**/Broken.t.sol", "Legacy"]
[profile.ci]
skip = ["test/nested/**"]
''')
    expected = {'testImport()': 'passed'}
    expect_outcomes(run(compiler, project, env, '--test-jobs', '2', '--overlap'), expected)
    expect_outcomes(run(compiler, project, env, 'Case.t.sol', 'Skipped.t.sol', 'nested/Broken.t.sol',
                        cwd=tests), expected)
    expect_outcomes(run(compiler, project, dict(env, FOUNDRY_PROFILE='ci')),
                    {**expected, 'testExcluded()': 'failed'})
    # Applying a new skip list during replay must retain the missing ID.
    retry = run(compiler, project, env, '--rerun-failed')
    report = json.loads(retry.stdout)
    assert retry.returncode == 1 and not report['tests'] and len(report['unresolved']) == 1, retry
    assert report['unresolved'][0]['signature'] == 'testExcluded()', report
    config.write_text('skip = ["test/**"]\n')
    empty = run(compiler, project, env)
    report = json.loads(empty.stdout)
    assert not report['compile_errors'] and not report['tests'], empty
    for invalid in ('"file"', '[true]', '["[unclosed"]'):
        config.write_text(f'skip = {invalid}\n')
        bad = run(compiler, project, env)
        assert bad.returncode == 1 and 'InvalidFoundryTestConfig' in bad.stderr, bad


def check_remappings(compiler, project, env):
    write_project(project, '''
import "pkg/Value.sol";
contract Remapped {
    function testValue() external pure { assert(Value.number() == 1); }
}
''')
    for name, number in [('first', 1), ('second', 2)]:
        directory = project / 'vendor' / name
        directory.mkdir(parents=True)
        (directory / 'Value.sol').write_text(
            f'library Value {{ function number() internal pure returns (uint) {{ return {number}; }} }}')
    (project / 'foundry.toml').write_text('''[profile.default]
remappings = ["pkg/=vendor/first"]
[profile.ci]
remappings = ["pkg/=vendor/second/"]
''')
    ci = {**env, 'FOUNDRY_PROFILE': 'ci'}
    expect_outcomes(run(compiler, project, env, cwd=project / 'test'), {'testValue()': 'passed'})
    expect_outcomes(run(compiler, project, ci), {'testValue()': 'failed'})
    (project / 'remappings.txt').write_text('pkg/=vendor/first/')
    expect_outcomes(run(compiler, project, ci), {'testValue()': 'passed'})


def check_auto_remappings(compiler, project, env):
    write_project(project, '''
import {Number} from "sample/Number.sol";
import {Nested} from "outer/Nested.sol";
import {Version} from "release/Number.sol";
import {Flat} from "flat/Number.sol";
import {Token} from "@scope/token/contracts/Number.sol";
contract Imports {
    function testNumbers() public pure {
        require(Number.get() == 1 && Nested.get() == 2 && Version.get() == 3);
        require(Flat.get() == 4 && Token.get() == 5);
    }
}''')
    def install(location, name, value):
        directory = project / location
        directory.mkdir(parents=True, exist_ok=True)
        (directory / 'Number.sol').write_text(
            f'library {name} {{ function get() internal pure returns (uint) {{ return {value}; }} }}')

    install('lib/sample/src', 'Number', 1)
    install('lib/outer/lib/sample/src', 'Number', 2)
    install('lib/release/contracts', 'Version', 3)
    install('lib/flat', 'Flat', 4)
    install('node_modules/@scope/token/contracts', 'Token', 5)
    install('vendor/sample/src', 'Number', 6)
    install('lib/sample/test', 'Number', 7)
    nested = project / 'lib/outer/src'
    nested.mkdir()
    (nested / 'Nested.sol').write_text('''
import {Number} from "sample/Number.sol";
library Nested { function get() internal pure returns (uint) { return Number.get(); } }
''')
    expect_outcomes(run(compiler, project, env, cwd=project / 'test'), {'testNumbers()': 'passed'})
    config = project / 'foundry.toml'
    config.write_text('''[profile.default]
libs = ["vendor"]
[profile.off]
auto_detect_remappings = false
[profile.empty]
libs = []
''')
    (project / 'test/Case.t.sol').write_text('''
import {Number} from "sample/Number.sol";
contract Imports { function testCustom() public pure { require(Number.get() == 6); } }
''')
    expect_outcomes(run(compiler, project, env), {'testCustom()': 'passed'})
    for profile in ('empty', 'off'):
        missing = run(compiler, project, dict(env, FOUNDRY_PROFILE=profile))
        assert missing.returncode == 1 and 'sample/Number.sol' in missing.stderr, missing
    config.write_text('remappings = ["sample/=vendor/sample/src/"]\n')
    expect_outcomes(run(compiler, project, env), {'testCustom()': 'passed'})
    (project / 'remappings.txt').write_text('sample/=lib/sample/src/\n')
    expect_outcomes(run(compiler, project, env), {'testCustom()': 'failed'})


def check_inline_profile(compiler, project, env):
    write_project(project, INLINE_PROFILE)
    (project / 'foundry.toml').write_text('[profile.ci]\noptimizer_runs = 201\n')
    expect_outcomes(run(compiler, project, dict(env, FOUNDRY_PROFILE='ci')), {
        'testContractProfile()': 'passed',
        'testMethodProfile()': 'failed',
        'testDefaultFallback()': 'failed',
    })
    expect_outcomes(run(compiler, project, env), {
        'testContractProfile()': 'failed',
        'testMethodProfile()': 'passed',
        'testDefaultFallback()': 'failed',
    })


def check_optimizer_report(compiler, project, env):
    write_project(project, 'contract ReportTest { function testBasic() external pure {} }')
    invalid = run(compiler, project, env, '--profile-optimizer', '-')
    assert invalid.returncode == 1 and not invalid.stdout, invalid
    assert 'InvalidProfilePath' in invalid.stderr, invalid

    report = project / 'optimizer.json'
    result = run(compiler, project, env, '--profile-optimizer', str(report))
    expect_outcomes(result, {'testBasic()': 'passed'})
    assert json.loads(report.read_text())
    if os.name == 'posix':
        (project / 'reports').symlink_to(project.parent, target_is_directory=True)
        rejected = run(compiler, project, env, '--profile-optimizer', 'reports/redirected.json')
        assert rejected.returncode == 1 and 'UnsafeOutputDirectory' in rejected.stderr, rejected
        assert not (project.parent / 'redirected.json').exists()


def check_reporting_and_overlap(compiler, project, env):
    write_project(project, '''
interface Vm {
    function getCode(string calldata) external returns (bytes memory);
    function readFile(string calldata) external returns (string memory);
    function skip(bool, string calldata) external;
}
interface Console { function log(string calldata) external view; }
contract UnitTest {
    Vm constant vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
    function testPass() external view {
        Console(0x000000000000000000636F6e736F6c652e6c6f67).log("test log");
    }
    function testSkip() external { vm.skip(true, "fixture skipped"); }
    function testResources() external {
        require(vm.getCode("Handler").length != 0);
        require(keccak256(bytes(vm.readFile("fixture.txt"))) == keccak256("ready"));
    }
}
contract FuzzTest {
    function testCounterexample(uint256 value) external {
        Vm vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
        require(vm.getCode("SiblingDependency").length != 0);
        require(value < 1, "out of range");
    }
}
contract Handler {
    uint256 public count;
    function increment() external { count++; }
}
contract InvariantTest {
    Handler handler;
    function setUp() external { handler = new Handler(); }
    function invariant_count() external view { require(handler.count() <= 4); }
}
''')
    (project / 'test' / 'Sibling.sol').write_text('contract SiblingDependency {}')
    (project / 'fixture.txt').write_text('ready')
    (project / 'oksolc.toml').write_text('parallel = true\njobs = 3\n')
    options = ('--allow-read', '.', '--fuzz-seed', '12', '--fuzz-runs', '8',
               '--invariant-runs', '4', '--invariant-depth', '4')
    baseline = run(compiler, project, env, *options)
    overlapping = run(compiler, project, env, *options, '--overlap')
    adaptive = run(compiler, project, env, *options, '--adaptive', '--overlap')
    ordered_logs = run(compiler, project, env, *options, '--overlap', '--show-logs')
    expected = {'testPass()': 'passed', 'testSkip()': 'skipped', 'testResources()': 'passed',
                'testCounterexample(uint256)': 'failed', 'invariant_count()': 'passed'}
    expect_outcomes(baseline, expected)
    for result in (overlapping, adaptive, ordered_logs):
        expect_outcomes(result, expected)
        for key in ('tests', 'summary', 'passed', 'compile_errors'):
            assert json.loads(result.stdout)[key] == json.loads(baseline.stdout)[key], result
        assert '\x1b' not in result.stdout + result.stderr, result
    assert 'console test log' in ordered_logs.stderr, ordered_logs

    command = [compiler, 'test', '--no-cache', *options, '--allow-read', '--', '--test-env', 'PRIVATE=test-marker']
    preview = subprocess.run(command, cwd=project, env=env, text=True, capture_output=True, timeout=90)
    assert preview.returncode == 1, preview
    assert '3 passed, 1 failed, 1 skipped' in preview.stdout, preview
    assert re.search(r'Compile finished in \d{2}:\d{2} ', preview.stdout), preview
    assert re.search(r'\d{2}:\d{2} total\n', preview.stdout), preview
    assert re.search(r'first result at \d{2}:\d{2}\n', preview.stdout), preview
    assert 'out of range' in preview.stdout and 'counterexample 0x' in preview.stdout, preview
    assert "--rerun 'test/Case.t.sol:FuzzTest.testCounterexample(uint256)' --fuzz-seed 0xc" in preview.stdout, preview
    assert 'PRIVATE=test-marker' not in preview.stdout, preview
    assert 'peak test workers' in preview.stdout and '  PASS  ' not in preview.stdout, preview
    assert 'Compile (up to 3 workers)' in preview.stderr and 'Test 5 cases' in preview.stderr, preview
    assert '\x1b' not in preview.stdout + preview.stderr, preview
    rerun = next(line.removeprefix('  Rerun  ') for line in preview.stdout.splitlines() if line.startswith('  Rerun  '))
    replay = subprocess.run([compiler, *shlex.split(rerun)[1:], '--json'], cwd=project,
                            env=env, text=True, capture_output=True, timeout=90)
    replayed = expect_outcomes(replay, {'testCounterexample(uint256)': 'failed'})
    original = expect_outcomes(baseline, expected)
    assert replayed['testCounterexample(uint256)'] == original['testCounterexample(uint256)'], replay

    verbose = subprocess.run([*command, '--verbose', '--no-progress'], cwd=project,
                             env=env, text=True, capture_output=True, timeout=90)
    assert 'UnitTest  test/Case.t.sol' in verbose.stdout and '  PASS  testPass()' in verbose.stdout, verbose
    assert '  SKIP  testSkip()' in verbose.stdout and 'fixture skipped' in verbose.stdout, verbose
    assert 'Compile (up to' not in verbose.stderr and 'Test 5 cases' not in verbose.stderr, verbose

    (project / 'test' / 'Broken.sol').write_text('contract Broken { function mistake( }')
    blocked = run(compiler, project, env, '--overlap', *options)
    document = json.loads(blocked.stdout)
    assert blocked.returncode == 1 and document['compile_errors'] and not document['tests'], blocked


def failure_history(project, env):
    key = hashlib.sha256(os.fsencode(project)).hexdigest()
    return Path(env['XDG_CACHE_HOME']) / 'oksolc/projects-v2' / key / 'last-test-failures-v1.json'


def check_rerun_failed(compiler, project, env):
    write_project(project, """
contract SuiteA {
    function testSame() public pure { revert(); }
    function testOverload() public pure {}
    function testOverload(uint256) public pure { revert(); }
}
contract RetryTarget { uint public value; function bump() external { ++value; } }
contract SuiteB {
    RetryTarget target;
    function setUp() public { target = new RetryTarget(); }
    function testSame() public pure {}
    function testOther() public pure { revert(); }
    function invariant_broken() public pure { revert(); }
}
""")
    (project / '.git').mkdir()
    (project / 'oksolc.toml').write_text('parallel = true\njobs = 3\n')
    config = project.parent / 'retry-config/oksolc'
    config.mkdir(parents=True)
    (config / 'config.toml').write_text('cache = true\n')
    env = {**env, 'XDG_CONFIG_HOME': str(config.parent)}

    def execute(*args, cwd=project, profile=None):
        environment = env.copy()
        environment.pop('FOUNDRY_PROFILE', None)
        if profile is not None:
            environment['FOUNDRY_PROFILE'] = profile
        return subprocess.run([compiler, 'test', *args], cwd=cwd, env=environment, text=True, capture_output=True, timeout=90)

    def cases(result):
        return {(r['contract'], r['signature']): r['outcome'] for r in json.loads(result.stdout)['tests']}

    missing = execute('--rerun-failed')
    assert missing.returncode == 1 and 'Run oksolc test once' in missing.stderr, missing
    source = project / 'test/Case.t.sol'
    original = source.read_text()
    initial = execute('--json', '--match-contract', 'Suite', '--optimizer-runs', '12', '--fuzz-seed', '17',
                      '--invariant-runs', '1', '--invariant-depth', '1', '--allow-read', 'test',
                      '--test-env', 'PRIVATE=history-secret', 'test/Case.t.sol', profile='ci')
    assert initial.returncode == 1, initial
    history = failure_history(project, env)
    assert 'history-secret' not in history.read_text()
    other = project.parent / 'independent-project'
    (other / '.git').mkdir(parents=True)
    unrelated = execute('--rerun-failed', cwd=other)
    assert unrelated.returncode == 1 and 'Run oksolc test once' in unrelated.stderr, unrelated
    failed = {key: row for key, row in cases(initial).items() if row['status'] == 'failed'}
    assert set(failed) == {('SuiteA', 'testSame()'), ('SuiteA', 'testOverload(uint256)'),
                           ('SuiteB', 'testOther()'), ('SuiteB', 'invariant_broken()')}, initial
    retry = execute('--rerun-failed', '--verbose', cwd=source.parent)
    assert retry.returncode == 1 and 'Compile cached' in retry.stdout and 'Tests  4 failed' in retry.stdout, retry
    exact = next(line for line in retry.stdout.splitlines() if line.startswith('  Rerun  '))
    assert '--rerun-failed' not in exact and 'FOUNDRY_PROFILE=ci' in exact and '--allow-read test' in exact, exact
    assert cases(execute('--rerun-failed', '--json')) == failed

    source.write_text(original + '\ncontract Broken {')
    broken = execute('--rerun-failed', '--json')
    assert broken.returncode == 1 and json.loads(broken.stdout)['compile_errors'], broken
    source.write_text(original)
    assert cases(execute('--rerun-failed', '--overlap', '--no-cache', '--json')) == failed

    source.write_text(original.replace('revert();', ''))
    fixed = execute('--rerun-failed', '--json')
    assert fixed.returncode == 0 and set(cases(fixed)) == set(failed), fixed
    source.write_text('invalid Solidity')
    empty = execute('--rerun-failed', '--json')
    report = json.loads(empty.stdout)
    assert empty.returncode == 0 and report['passed'] and not report['tests'] and report['timings']['compile_ns'] == 0, empty
    conflict = execute('--rerun-failed', '--rerun', 'test/Case.t.sol:SuiteA.testSame()')
    assert conflict.returncode == 1 and 'Choose either' in conflict.stderr, conflict


def check_incomplete_replay(compiler, project, env):
    write_project(project, """
contract Suite {
    function testA() public pure { revert(); }
    function testB() public pure { revert(); }
}
""")
    source = project / 'test/Case.t.sol'
    original = source.read_text()
    missing = [{'source': 'test/Case.t.sol', 'contract': 'Suite', 'signature': 'testB()'}]
    both = {'testA()': 'failed', 'testB()': 'failed'}
    expect_outcomes(run(compiler, project, env), both)

    # A partial selection must retain both current and unresolved failures
    # without narrowing subsequent retries.
    partial = run(compiler, project, env, '--rerun-failed', '--match-test', 'testA')
    expect_outcomes(partial, {'testA()': 'failed'})
    assert json.loads(partial.stdout)['unresolved'] == missing, partial
    expect_outcomes(run(compiler, project, env, '--rerun-failed'), both)

    source.write_text(original.replace('revert();', '', 1).replace('testB', 'testRenamed'))
    retry = run(compiler, project, env, '--rerun-failed', '--overlap')
    report = json.loads(retry.stdout)
    assert retry.returncode == 1 and not report['passed'] and report['unresolved'] == missing, retry
    assert [(r['signature'], r['outcome']['status']) for r in report['tests']] == [('testA()', 'passed')], retry
    retry = subprocess.run([compiler, 'test', '--no-cache', '--rerun-failed', '--base-path', str(project)],
                           cwd=project, env=env, text=True, capture_output=True, timeout=90)
    assert retry.returncode == 1 and 'Incomplete replay' in retry.stdout and 'test/Case.t.sol:Suite.testB()' in retry.stdout, retry

    source.unlink()
    empty = run(compiler, project, env, '--rerun-failed')
    assert empty.returncode == 1 and json.loads(empty.stdout)['unresolved'] == missing, empty
    history = failure_history(project, env)
    saved = history.read_bytes()
    source.parent.rmdir()
    removed = run(compiler, project, env, '--rerun-failed')
    report = json.loads(removed.stdout)
    assert removed.returncode == 1 and not report['passed'] and not report['compile_errors'], removed
    assert report['unresolved'] == missing and not report['tests'], removed
    ordinary = run(compiler, project, env)
    assert ordinary.returncode == 1 and 'Cannot open test directory' in ordinary.stderr, ordinary
    assert history.read_bytes() == saved
    source.parent.mkdir()
    source.write_text(original.replace('revert();', ''))
    expect_outcomes(run(compiler, project, env, '--rerun-failed'), {'testB()': 'passed'})
    expect_outcomes(run(compiler, project, env, '--rerun-failed'), {})


def check_partial_replay_options(compiler, project, env):
    write_project(project, 'contract SuiteA { function testA(uint256) public pure { revert(); } }')
    (project / 'test/Other.t.sol').write_text('contract SuiteB { function testB(uint256) public pure { revert(); } }')
    sources = ['test/Case.t.sol', 'test/Other.t.sol']
    both = {'testA(uint256)': 'failed', 'testB(uint256)': 'failed'}
    initial = run(compiler, project, env, '--match-contract', 'Suite', '--fuzz-seed', '1',
                  '--optimizer-runs', '10', *sources)
    expect_outcomes(initial, both)

    # Narrow the selection from a different directory and change the campaign.
    (project / 'test/vendor').mkdir()
    partial = run(compiler, project, env, '--rerun-failed', '--match-contract', 'SuiteA',
                  '--match-test', 'testA', '--fuzz-seed', '2', '--optimizer-runs', '20',
                  '--invariant-depth', '7', '--no-isolate', '--include-path', 'vendor',
                  'Case.t.sol', cwd=project / 'test')
    failed = expect_outcomes(partial, {'testA(uint256)': 'failed'})
    assert failed['testA(uint256)']['fuzz']['seed'] == 2, partial
    saved = json.loads(failure_history(project, env).read_text())
    assert saved['options'] == {'match-contract': 'Suite', 'fuzz-seed': 2, 'optimizer-runs': 20,
                                'invariant-depth': 7}, saved
    assert saved['isolate'] is False, saved
    assert [Path(saved['cwd'], path).resolve() for path in saved['include_paths']] == [project / 'test/vendor'], saved
    assert [Path(saved['cwd'], path).resolve() for path in saved['sources']] == [project / path for path in sources], saved

    retried = expect_outcomes(run(compiler, project, env, '--rerun-failed'), both)
    assert retried['testA(uint256)'] == failed['testA(uint256)'], retried
    assert retried['testB(uint256)']['fuzz']['seed'] == 2, retried


def check_fork_authorization(compiler, project, env):
    write_project(project, '''
interface Vm {
    function createFork(string calldata) external returns (uint256);
    function createFork(string calldata, uint256) external returns (uint256);
    function createSelectFork(string calldata) external returns (uint256);
    function createSelectFork(string calldata, uint256) external returns (uint256);
    function setEnv(string calldata, string calldata) external;
}
contract Suite {
    Vm constant vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
    function testRaw() public { vm.createFork("https://raw.invalid"); }
    function testAlias() public { vm.createSelectFork("literal", 1); }
    function testSuffix() public { vm.createFork("extended", 1); }
    function testOverride() public {
        vm.setEnv("TEST_RPC", "https://different.invalid");
        vm.createSelectFork("configured");
    }
}
''')
    (project / 'foundry.toml').write_text('''
[rpc_endpoints]
literal = "http://project.invalid"
configured = "${TEST_RPC}"
extended = "${TEST_RPC}/extra"
''')
    env = dict(env, RUN_FORK_TESTS='false')
    options = ['--test-env', 'TEST_RPC=https://approved.invalid']
    expected = {f'test{name}()': 'unsupported' for name in ('Raw', 'Alias', 'Suffix', 'Override')}
    for extra in ([], ['--trust-fork-rpc', '--allow-fork-rpc', 'https://other.invalid']):
        rows = expect_outcomes(run(compiler, project, env, *options, *extra), expected)
        assert all(row['detail'].startswith('ForkRpcNotAllowed') for row in rows.values()), rows

    # A grant for an unrelated endpoint must stay out of output and replay history.
    url = 'https://private.invalid/token'
    preview = subprocess.run([compiler, 'test', '--no-cache', '--match-test', 'testRaw',
                              '--allow-fork-rpc', url], cwd=project, env=env,
                             text=True, capture_output=True, timeout=90)
    assert preview.returncode == 1 and 'ForkRpcNotAllowed' in preview.stdout, preview
    assert '--allow-fork-rpc' in preview.stdout and url not in preview.stdout + preview.stderr, preview
    assert url not in failure_history(project, env).read_text()
    source = project / 'test/Case.t.sol'
    source.write_text(source.read_text().replace('https://raw.invalid', url))
    rows = expect_outcomes(run(compiler, project, env, '--rerun-failed'), {'testRaw()': 'unsupported'})
    assert rows['testRaw()']['detail'].startswith('ForkRpcNotAllowed'), rows


def check_trusted_replay(compiler, project, env):
    write_project(project, 'contract Suite { function testA() public pure { revert(); } }')
    failed = {'testA()': 'failed'}
    expect_outcomes(run(compiler, project, env, '--trust-fork-rpc'), failed)
    history = failure_history(project, env)
    saved = history.read_bytes()
    assert json.loads(saved)['trust_fork_rpc'] is True
    blocked = run(compiler, project, env, '--rerun-failed')
    assert blocked.returncode == 1 and 'Repeat --trust-fork-rpc' in blocked.stderr, blocked
    assert history.read_bytes() == saved
    expect_outcomes(run(compiler, project, env, '--rerun-failed', '--trust-fork-rpc'), failed)

    # Histories saved before the mode was recorded replay with proof verification.
    legacy = json.loads(saved)
    del legacy['trust_fork_rpc']
    history.write_text(json.dumps(legacy))
    expect_outcomes(run(compiler, project, env, '--rerun-failed'), failed)
    assert json.loads(history.read_bytes())['trust_fork_rpc'] is False

    source = project / 'test/Case.t.sol'
    source.write_text(source.read_text().replace('revert();', ''))
    expect_outcomes(run(compiler, project, env, '--rerun-failed', '--trust-fork-rpc'), {'testA()': 'passed'})
    expect_outcomes(run(compiler, project, env, '--rerun-failed'), {})


def check_warm_progress(compiler, project, env):
    write_project(project, '''
import "../Value.sol";
contract CachedTest { function testImport() external pure { require(Value.get() == 1); } }
''')
    (project / '.git').mkdir()
    dependency = project / 'Value.sol'
    dependency.write_text('library Value { function get() internal pure returns (uint256) { return 1; } }')
    command = [compiler, 'test', '--overlap', '--test-jobs', '2']

    def execute():
        return subprocess.run(command, cwd=project, env=env, text=True, capture_output=True, timeout=90)

    cold, warm = execute(), execute()
    assert cold.returncode == warm.returncode == 0, (cold, warm)
    assert 'Compile finished' in cold.stdout and 'Compile cached' in warm.stdout, (cold, warm)
    dependency.write_text(dependency.read_text().replace('return 1', 'return 2'))
    changed = execute()
    assert changed.returncode == 1 and 'Compile finished' in changed.stdout, changed
    assert '1 failed' in changed.stdout, changed


def terminal_run(command, project, env, *, stream):
    """Give only the selected stream a terminal and capture both independently."""
    import errno
    import fcntl
    import pty
    import select
    import struct
    import termios
    import time

    master, slave = pty.openpty()
    try:
        fcntl.ioctl(slave, termios.TIOCSWINSZ, struct.pack('HHHH', 30, 120, 0, 0))
        with subprocess.Popen(command, cwd=project, env=env, stdin=subprocess.DEVNULL,
                              stdout=slave if stream == 'stdout' else subprocess.PIPE,
                              stderr=slave if stream == 'stderr' else subprocess.PIPE) as child:
            os.close(slave)
            slave = None
            captures = bytearray()
            deadline = time.monotonic() + 90
            while time.monotonic() < deadline and select.select([master], [], [], max(0, deadline - time.monotonic()))[0]:
                try:
                    chunk = os.read(master, 65536)
                except OSError as error:
                    if error.errno == errno.EIO:
                        break  # The child closed the terminal.
                    raise
                if not chunk:
                    break
                captures.extend(chunk)
            if child.poll() is None and time.monotonic() >= deadline:
                child.kill()
            stdout, stderr = child.communicate(timeout=10)
            return child.returncode, bytes(captures), stderr if stream == 'stdout' else stdout
    finally:
        os.close(master)
        if slave is not None:
            os.close(slave)


def check_terminal_progress(compiler, project, env):
    if os.name != 'posix':
        return
    write_project(project, '''
contract CampaignTest {
    function testCampaign(uint256 value) external pure {
        for (uint256 i; i < 2_048; ++i) value = uint256(keccak256(abi.encode(value, i)));
        assert(value != 42);
    }
}
''')
    color_env = dict(env, TERM='xterm-256color')
    color_env.pop('NO_COLOR', None)
    command = [compiler, 'test', '--base-path', str(project), '--no-cache', '--fuzz-runs', '1024']
    code, captures, stdout = terminal_run(command, project, color_env, stream='stderr')
    assert code == 0, (stdout, captures[-2000:])
    assert re.search(rb'Compile \[##########\] done  \d{2}:\d{2} ', captures), captures[-2000:]
    assert re.search(rb'Test\s+\[[.#]+\]\s+0/1', captures), captures[-2000:]
    assert b'CampaignTest.testCampaign(uint256)' in captures, captures[-2000:]
    assert b'1 passed' in stdout and b'\x1b' not in stdout, stdout

    short = [compiler, 'test', '--base-path', str(project), '--no-cache', '--no-progress', '--fuzz-runs', '1']
    code, report, stderr = terminal_run(short, project, color_env, stream='stdout')
    assert code == 0 and b'\x1b[32m1 passed' in report and b'\x1b' not in stderr, (report, stderr)
    for override in ({'NO_COLOR': '1'}, {'TERM': 'dumb'}):
        code, report, _ = terminal_run(short, project, dict(color_env, **override), stream='stdout')
        assert code == 0 and b'1 passed' in report and b'\x1b' not in report, report
    code, document, _ = terminal_run([*short, '--json'], project, color_env, stream='stdout')
    assert code == 0 and json.loads(document) and b'\x1b' not in document, document
    code, error, stdout = terminal_run([compiler, 'test', '--bad-flag'], project, color_env, stream='stderr')
    assert code == 1 and b'\x1b[31mError' in error and b'--bad-flag' in error, error
    assert not stdout and len(error.splitlines()) == 1, (stdout, error)
    code, help_text, _ = terminal_run([compiler, 'test', '--help'], project, color_env, stream='stdout')
    assert code == 0 and b'usage: oksolc test' in help_text and b'\x1b' in help_text, help_text


def check_shared_failures(compiler, project, env):
    write_project(project, '''
interface Vm { function readFile(string calldata) external returns (string memory); }
contract FixtureTest {
    Vm constant vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
    function setUp() external { vm.readFile("fixture.txt"); }
    function testFirst() external pure {}
    function testSecond() external pure {}
}
contract GasTest {
    constructor() { assembly { mstore(0xffffffff, 1) } }
    function testFirst() external pure {}
    function testSecond() external pure {}
}
contract IndependentTest {
    function testFirst() external pure { revert("out_of_gas"); }
    function testSecond() external pure { revert("out_of_gas"); }
}
''')
    (project / 'fixture.txt').write_text('ready')
    cmd = [compiler, 'test', '--base-path', str(project), '--no-cache', '--no-progress',
           '--gas-limit', '30000000', '--allow-read', 'test']

    def run_text(*args):
        return subprocess.run([*cmd, *args], cwd=project, env=env, text=True,
                              capture_output=True, timeout=90)

    plain = run_text()
    assert plain.returncode == 1, plain
    assert plain.stdout.count('2 tests blocked') == 2 and plain.stdout.count('out of gas  ·  30,000,000 gas') == 1, plain
    assert plain.stdout.count('file read denied') == 1 and 'vm.readFile' in plain.stdout, plain
    assert '--allow-read' in plain.stdout and '--fuzz-seed 0x0' not in plain.stdout, plain
    assert plain.stdout.count('out_of_gas') == 2 and plain.stdout.count('  Rerun  ') == 3, plain
    assert '4 failed, 2 unsupported' in plain.stdout, plain
    verbose = run_text('--verbose')
    assert verbose.returncode == 1 and verbose.stdout.count('  Rerun  ') == 6, verbose
    document = json.loads(run_text('--json').stdout)
    assert len(document['tests']) == 6 and document['summary']['unsupported'] == 2, document
    for row in document['tests']:
        if row['contract'] in ('GasTest', 'IndependentTest'):
            assert row['outcome']['detail'] == 'out_of_gas', row
    permitted = run_text('--match-contract', 'FixtureTest', '--allow-read', 'fixture.txt')
    assert permitted.returncode == 0 and '2 passed' in permitted.stdout, permitted


def check_job_defaults(compiler, project, env):
    write_project(project, '''
contract A { function testA() external pure {} }
contract B { function testB() external pure {} }
contract C { function testC() external pure {} }
''')

    def execute(*flags):
        result = subprocess.run([compiler, 'test', *flags], cwd=project, text=True,
                                env=env, capture_output=True, timeout=90)
        assert result.returncode == 0 and '3 passed' in result.stdout, result
        return result

    cold = execute()
    defaults = re.search(r'Compile \(up to ([12]) worker', cold.stderr)
    assert defaults and f'Test 3 cases (up to {defaults[1]} worker' in cold.stderr, cold
    assert 'Compile cached' in execute('--jobs', '1').stdout
    assert 'Compile cached' in execute('--adaptive').stdout
    serial = execute('-j', '1', '--no-cache')
    assert 'Compile (up to 1 worker)' in serial.stderr and 'Test 3 cases (up to 1 worker)' in serial.stderr, serial
    (project / 'oksolc.toml').write_text('jobs = 3\ncache = false\n')
    configured = execute('--test-jobs', '2')
    assert 'Compile (up to 3 workers)' in configured.stderr, configured
    assert 'Test 3 cases (up to 2 workers)' in configured.stderr, configured
    (project / 'oksolc.toml').write_text('parallel = false\n')
    assert execute('--no-cache').stderr.count('up to 1 worker)') == 2
    assert execute('--jobs', '3', '--no-cache').stderr.count('up to 3 workers)') == 2

    # The host can impose a tighter ceiling, including serial execution.
    def limits(*flags):
        report = execute('--no-cache', *flags)
        matches = re.findall(r'up to (\d+) worker', report.stderr)
        assert len(matches) == 2, report
        return tuple(map(int, matches))

    assert limits('--adaptive', '-j', '1') == (1, 1)
    ceiling, tests = limits('--adaptive', '-j', '24', '--test-jobs', '2')
    assert 1 <= ceiling <= 8 and 1 <= tests <= min(ceiling, 2)
    assert limits('--adaptive', '--show-logs')[1] == 1
    (project / 'oksolc.toml').write_text('adaptive = true\njobs = 12\n')
    assert limits()[0] == ceiling
    assert limits('--jobs', '9') == (9, 3)
    assert limits('--parallel') == (12, 3)
    assert limits('--adaptive', '--jobs', '2')[0] <= 2
    (project / 'oksolc.toml').write_text('parallel = false\nadaptive = true\n')
    assert limits() == (1, 1)


def check_file_lines(compiler, project, env):
    write_project(project, r'''
interface Vm {
    function readLine(string calldata) external view returns (string memory);
    function closeFile(string calldata) external;
    function readFile(string calldata) external view returns (string memory);
    function writeFile(string calldata, string calldata) external;
    function removeFile(string calldata) external;
    function snapshotState() external returns (uint256);
    function revertToState(uint256) external returns (bool);
}
contract Lines {
    Vm constant vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
    function line(string memory path, string memory value) internal view {
        require(keccak256(bytes(vm.readLine(path))) == keccak256(bytes(value)), value);
    }
    function setUp() external {
        line("lines", "first");
        vm.writeFile("virtual", "a\nb\n");
        line("virtual", "a");
    }
    function testLines() external {
        vm.closeFile("missing");
        line("lines", "first");
        line("virtual", "a");
        line("./lines", unicode"café");
        require(bytes(vm.readFile("lines")).length > 0);
        line("lines", "");
        line("lines", "end\r");
        line("lines", "");
        line("lines", "");
        vm.closeFile("./lines");
        vm.closeFile("lines");
        line("lines", "first");
        line("virtual", "b");
        line("virtual", "");
    }
    function checkError(string memory path) internal view {
        try vm.readLine(path) returns (string memory) { revert("read should fail"); }
        catch (bytes memory data) { require(bytes4(data) == bytes4(keccak256("CheatcodeError(string)"))); }
    }
    function testErrors() external view {
        checkError("missing");
        line("invalid", "valid");
        checkError("invalid");
        line("invalid", "next");
    }
    function testVirtual() external {
        line("virtual", "a");
        vm.removeFile("./virtual");
        checkError("virtual");
        vm.writeFile("virtual", "new\ncontents");
        line("virtual", "new");
        vm.closeFile("virtual");
        line("./virtual", "new");
    }
    function readThenRevert() external view { vm.readLine("lines"); revert(); }
    function testRevert() external {
        try this.readThenRevert() {} catch {}
        uint256 id = vm.snapshotState();
        line("lines", unicode"café");
        require(vm.revertToState(id));
        line("lines", "");
        line("lines", "end\r");
    }
    function testFuzz(uint256) external view {
        line("lines", "first");
        line("virtual", "a");
    }
}
contract Peer {
    function testPeer() external view {
        Vm vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
        require(keccak256(bytes(vm.readLine("lines"))) == keccak256("first"));
    }
}
''')
    (project / 'lines').write_bytes('first\r\ncafé\n\nend\r'.encode())
    (project / 'invalid').write_bytes(b'valid\n\xff\nnext\n')
    for options in (('--isolate', '--test-jobs', '1'), ('--no-isolate', '--test-jobs', '2', '--overlap')):
        rows = expect_outcomes(run(compiler, project, env, *options, '--fuzz-runs', '4'), {
            'testLines()': 'passed', 'testErrors()': 'passed', 'testVirtual()': 'passed',
            'testRevert()': 'passed', 'testFuzz(uint256)': 'passed', 'testPeer()': 'passed',
        })
        assert rows['testFuzz(uint256)']['fuzz']['runs'] == 4, rows
    assert not (project / 'virtual').exists()


def check_file_read_defaults(compiler, project, env):
    write_project(project, '''
interface Vm {
    function readFile(string calldata) external view returns (string memory);
    function readFileBinary(string calldata) external view returns (bytes memory);
    function readLine(string calldata) external view returns (string memory);
    function closeFile(string calldata) external;
    function getCode(string calldata) external returns (bytes memory);
}
contract FileTest {
    Vm constant vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
    function testText() external view {
        require(keccak256(bytes(vm.readFile("root.txt"))) == keccak256("ready"));
    }
    function testLine() external view {
        require(keccak256(bytes(vm.readLine("root.txt"))) == keccak256("ready"));
    }
    function testClose() external { vm.closeFile("./root.txt"); }
    function testBinary() external view {
        require(keccak256(vm.readFileBinary("fixtures/nested/input.bin")) == keccak256(hex"ff00"));
    }
    function testOutsideArtifact() external { vm.getCode("../outside.json"); }
}
''')
    fixtures = project / 'fixtures'
    (fixtures / 'nested').mkdir(parents=True)
    (fixtures / 'nested/input.bin').write_bytes(b'\xff\x00')
    (project / 'root.txt').write_text('ready')
    (project.parent / 'outside.json').write_text('{"bytecode":{"object":"60"}}')
    unrelated = project.parent / 'other'
    unrelated.mkdir()

    def check(cwd, text, binary, *options):
        result = run(compiler, project, env, '--include-path', str(project.parent), *options, cwd=cwd)
        rows = expect_outcomes(result, {
            'testText()': text, 'testLine()': text, 'testClose()': text,
            'testBinary()': binary, 'testOutsideArtifact()': 'unsupported',
        })
        for outcome in rows.values():
            if outcome['status'] == 'unsupported':
                assert outcome['detail'].startswith('TestFileReadDenied'), outcome

    check(project, 'passed', 'passed')
    check(project.parent, 'passed', 'passed')
    check(fixtures, 'unsupported', 'passed')
    check(unrelated, 'unsupported', 'unsupported')
    check(fixtures, 'passed', 'unsupported', '--allow-read', 'root.txt')
    check(unrelated, 'passed', 'passed', '--allow-read', '.')
    if os.name == 'posix':
        (fixtures / 'nested/input.bin').unlink()
        (fixtures / 'nested/input.bin').symlink_to(project / 'root.txt')
        check(fixtures, 'unsupported', 'unsupported')


def check_halmos_discovery(compiler, project, env):
    directory = project / 'src/test/halmos'
    directory.mkdir(parents=True)
    (project / 'foundry.toml').write_text('[profile.default]\ntest = "src/test"\n')
    (directory / 'Mixed.t.sol').write_text('''contract Mixed {
        function check_symbolic(uint256 n) public pure { assert(n == 42); }
        function testConcrete() public pure {}
    }''')
    expect_outcomes(run(compiler, project, env), {'testConcrete()': 'passed'})


def main():
    compiler = str(Path(sys.argv[1]).resolve())
    with tempfile.TemporaryDirectory(prefix='oksolc-native-test-') as directory:
        root = Path(directory).resolve()
        env = dict(os.environ, XDG_CONFIG_HOME=str(root / 'config'),
                   XDG_CACHE_HOME=str(root / 'cache'), FOUNDRY_PROFILE='default')
        env.pop('OKSOLC_CACHE_AUTH_KEY', None)
        check_job_defaults(compiler, root / 'defaults', env)
        check_assertion_flags(compiler, root / 'assertions', env)
        check_revert_expectations(compiler, root / 'revert-expectations', env)
        check_persistent_writes(compiler, root / 'writes', env)
        check_snapshot_lifecycle(compiler, root / 'snapshot-lifecycle', env)
        check_signed_transactions(compiler, root / 'transactions', env)
        check_events(compiler, root / 'events', env)
        check_deployment_limit(compiler, root / 'deployment', env)
        check_deployment_warnings(compiler, root / 'deployment-warnings', env)
        check_warning_output(compiler, root / 'warning-output', env)
        check_zero_limits(compiler, root / 'limits', env)
        check_inline_fuzz(compiler, root / 'inline-fuzz', env)
        check_inline_invariants(compiler, root / 'inline-invariants', env)
        check_shared_invariants(compiler, root / 'shared-invariants', env)
        check_gas_limit(compiler, root / 'gas', env)
        check_skip(compiler, root / 'skip', env)
        check_remappings(compiler, root / 'remappings', env)
        check_auto_remappings(compiler, root / 'automatic', env)
        check_inline_profile(compiler, root / 'profiles', env)
        check_optimizer_report(compiler, root / 'optimizer', env)
        check_reporting_and_overlap(compiler, root / 'reporting', env)
        check_terminal_progress(compiler, root / 'terminal', env)
        check_shared_failures(compiler, root / 'shared', env)
        check_file_lines(compiler, root / 'lines', env)
        check_file_read_defaults(compiler, root / 'reads', env)
        check_halmos_discovery(compiler, root / 'halmos', env)
        check_rerun_failed(compiler, root / 'retry', env)
        check_incomplete_replay(compiler, root / 'incomplete-replay', env)
        check_partial_replay_options(compiler, root / 'partial-replay', env)
        check_fork_authorization(compiler, root / 'fork-authorization', env)
        check_trusted_replay(compiler, root / 'trusted-replay', env)
        check_warm_progress(compiler, root / 'warm', env)


if __name__ == '__main__':
    main()
