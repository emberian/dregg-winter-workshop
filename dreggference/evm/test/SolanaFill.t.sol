// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

import {DreggFiTypes, IDreggFiVault} from "../src/DreggFiTypes.sol";
import {TestBase} from "./DreggFiTestHelpers.sol";

interface LogRecorder {
    struct Log {
        bytes32[] topics;
        bytes data;
        address emitter;
    }
    function recordLogs() external;
    function getRecordedLogs() external returns (Log[] memory);
}

/// Compare signed scopes and wire digests with solana_fill.rs on the Lean runtime.
/// Covers EVM escrow, proceeds note and log. Solana finality is outside this test.
contract SolanaFillTest is TestBase {
    uint256 constant REP = type(uint256).max / 255;
    bytes32 constant PAYOUT = 0xfffefdfcfbfaf9f8f7f6f5f4f3f2f1f0efeeedecebeae9e8e7e6e5e4e3e2e1e0;

    function _assertDelivery(IDreggFiVault vault, uint256 amount, uint256 leaves) private view {
        assertEq(address(this).balance, 100 - amount);
        assertEq(address(vault).balance, amount);
        assertEq(vault.vaultLiability(bytes32(0)), amount);
        assertEq(vault.nextLeafIndex(), leaves);
    }

    function test_FullSolanaPayoutAndActualDelivery() public {
        vm.chainId(11155111);
        vm.warp(99);
        vm.deal(address(this), 100);
        IDreggFiVault vault = IDreggFiVault(address(uint160(4 * REP)));
        bytes memory runtime = vm.readFileBinary("artifacts/DreggFiVault.bin");
        assertTrue(runtime.length <= 24576);
        vm.etch(address(vault), runtime);
        vault.initialize(bytes32(5 * REP), address(1), address(2), bytes32(uint256(1)), bytes32(uint256(2)), 10);
        DreggFiTypes.CrossChainCoReceiptTerms memory t;
        t.originChainScope = keccak256(abi.encodePacked("DRGPOOL5/SCOPE/v1", REP, 2 * REP, 3 * REP));
        t.targetChainScope = vault.poolScope();
        t.originNullifier = bytes32(8 * REP);
        t.sellAsset = bytes32(9 * REP);
        t.sellAmount = 73;
        t.minBuyAmount = 19;
        t.receivePrecommit = bytes32(10 * REP);
        t.ownerRoot = bytes32(11 * REP);
        t.expiryTimestamp = 100;
        t.drglinkBusCommitLo = 0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f;
        t.drglinkBusCommitHi = 0x202122232425262728292a2b2c2d2e2f;
        t.nonce =
            keccak256(abi.encodePacked("DRGXC/SOLANA-EVM/OPEN/v1", t.originChainScope, t.targetChainScope, 7 * REP));
        vm.expectRevert(IDreggFiVault.InvalidTerms.selector);
        vault.fillSolanaIntentOnTarget{value: 21}(t, 19, bytes32(0));
        assertEq(
            keccak256(abi.encodeCall(vault.fillSolanaIntentOnTarget, (t, 19, PAYOUT))),
            0x09488458a73ed5a244e6a166cb56f23beff5c8d1ec831d63fd102c857f60766e
        );
        _assertDelivery(vault, 0, 0);
        LogRecorder recorder = LogRecorder(address(vm));
        recorder.recordLogs();
        (bytes32 id, bytes32 key, bytes32 cm) = vault.fillSolanaIntentOnTarget{value: 21}(t, 19, PAYOUT);
        LogRecorder.Log[] memory logs = recorder.getRecordedLogs();
        // The EVM recipient gets a shielded note for actual value, including the 2 wei over minimum.
        _assertDelivery(vault, 21, 1);
        bytes24 salt = DreggFiTypes.deriveProceedsSalt(key, t.originNullifier, t.targetChainScope);
        assertEq(cm, DreggFiTypes.noteCommitment(t.buyAsset, 21, t.receivePrecommit, bytes32(0), salt));
        assertEq(logs.length, 2);
        assertEq(logs[0].emitter, address(vault));
        assertEq(logs[0].topics[0], keccak256("NoteInserted(uint32,bytes32)"));
        assertEq(logs[0].topics[1], bytes32(0));
        assertEq(logs[0].topics[2], cm);
        LogRecorder.Log memory item = logs[logs.length - 1];
        assertEq(item.emitter, address(vault));
        assertEq(item.topics.length, 4);
        assertEq(item.topics[1], id);
        assertEq(item.topics[2], key);
        assertEq(item.topics[3], t.originChainScope);
        assertEq(
            keccak256(abi.encodePacked(item.topics, item.data)),
            0xb64577029434a258f291c20c048479ff245ef60495457f8ecc6c3c2754caf2ef
        );
        (bytes32 account, uint128 delivered, bytes32 note, uint64 timestamp) =
            abi.decode(item.data, (bytes32, uint128, bytes32, uint64));
        assertEq(account, PAYOUT);
        assertEq(delivered, 21);
        assertEq(note, cm);
        assertEq(timestamp, 99);
        DreggFiTypes.OutboxPayoutClaim memory c;
        c.spineScope = bytes32(6 * REP);
        c.targetChainScope = t.targetChainScope;
        c.intentId = id;
        c.fillKey = key;
        c.asset = t.sellAsset;
        c.payoutNonce = key;
        c.fillTimestamp = timestamp;
        c.drglinkBusCommitLo = t.drglinkBusCommitLo;
        c.drglinkBusCommitHi = t.drglinkBusCommitHi;
        assertEq(
            keccak256(abi.encodePacked("DRGXC/SOLANA-EVM/FILL/v1", DreggFiTypes.outboxLeafHash(c), account)),
            0xcd5be8943cf9706ca9f7cb00c13d904a8af996d32304d975433c6e04aad869c9
        );
        assertTrue(vault.targetChainFilled(key));
        vm.expectRevert(IDreggFiVault.IntentAlreadyFilled.selector);
        vault.fillCrossChainIntentOnTarget{value: 21}(t, 19, address(10));
        _assertDelivery(vault, 21, 1);
    }
}
