// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

import {DreggFiTypes, IDreggFiVault} from "../src/DreggFiTypes.sol";
import {DreggFiLeanFixture} from "./DreggFiTestHelpers.sol";

interface VmSettlement {
    function expectEmit(bool, bool, bool, bool, address) external;
    // Only the first two fields of Foundry's Gas tuple are needed.
    function lastCallGas() external view returns (uint64 gasLimit, uint64 gasTotalUsed);
    function cool(address target) external;
}

/// @notice Gross execution gas of the Lean vault's spendPrivate frame, less the nested
///         KeccakReceiptVerifier frame. Includes proof copying and the cold STATICCALL,
///         excludes transaction intrinsic/calldata gas, refunds and a later commitRoot.
///         Run with -vv for the measurements. The registered receipt stands in for a proof.
contract DreggFiSettlementCostTest is DreggFiLeanFixture {
    VmSettlement private constant meter = VmSettlement(address(vm));
    uint256 private constant CAP = 131_072;
    bytes32 private constant OWNER = keccak256("settlement.owner");
    bytes32 private constant SK = keccak256("settlement.sk");

    IDreggFiVault.SpendParams private transfer;
    IDreggFiVault.SpendParams private withdrawal;
    bytes private transferReceipt;
    bytes private withdrawalReceipt;

    event log_named_uint(string key, uint256 val);

    function setUp() public {
        _deployFixture();
        vm.startPrank(MAKER);
        (, bytes32 a) = vault.depositEth{value: 1 ether}(OWNER, 0, bytes24("a"));
        (, bytes32 b) = vault.depositEth{value: 2 ether}(OWNER, 0, bytes24("b"));
        vm.stopPrank();

        IDreggFiVault.SpendParams memory p;
        p.poolRoot = vault.commitRoot();
        p.nf0 = DreggFiTypes.noteNullifier(SK, a, 0, vault.poolScope());
        p.nf1 = DreggFiTypes.noteNullifier(SK, b, 1, vault.poolScope());
        p.pubAsset = DreggFiTypes.NATIVE_ASSET;
        p.memoHash = keccak256("settlement.memo");
        p.pubOut = 3 ether;
        p.recipient = RECIPIENT;
        // The JoinSplit still commits all three output notes on a full withdrawal.
        for (uint256 i; i < 3; ++i) {
            p.cmOut[i] = DreggFiTypes.noteCommitment(p.pubAsset, 0, OWNER, 0, bytes24(keccak256(abi.encode(i))));
        }
        withdrawal = p;
        withdrawalReceipt = _makeSingleReceiptProof(SPEND_VK, vault.spendStatementsRoot(p));

        p.pubOut = 0;
        p.recipient = address(0);
        for (uint256 i; i < 3; ++i) {
            p.cmOut[i] = DreggFiTypes.noteCommitment(p.pubAsset, 1 ether, OWNER, 0, bytes24(keccak256(abi.encode(i))));
        }
        transfer = p;
        transferReceipt = _makeSingleReceiptProof(SPEND_VK, vault.spendStatementsRoot(p));
    }

    function _measure(IDreggFiVault.SpendParams memory p, bytes memory proof) private {
        bytes32 statement = vault.spendStatementsRoot(p);
        meter.cool(address(verifier));
        assertTrue(verifier.verifyReceipt(SPEND_VK, statement, proof));
        (, uint256 verifierGas) = meter.lastCallGas();

        // Restore cold storage after reading the statement and measuring the verifier.
        meter.cool(address(verifier));
        meter.cool(address(vault));
        vault.spendPrivate(p, proof);
        (, uint256 spendGas) = meter.lastCallGas();
        emit log_named_uint("proof bytes", proof.length);
        emit log_named_uint("spendPrivate gross gas", spendGas);
        emit log_named_uint("receipt verifier gas", verifierGas);
        emit log_named_uint("settlement gas excluding verifier", spendGas - verifierGas);

        assertTrue(vault.nullifiers(p.nf0));
        assertTrue(vault.nullifiers(p.nf1));
        assertEq(vault.nextLeafIndex(), 5);
        assertEq(vault.committedLeafCount(), 2);
        assertEq(vault.vaultLiability(p.pubAsset), 3 ether - p.pubOut);
        assertEq(address(vault).balance, 3 ether - p.pubOut);
        assertEq(RECIPIENT.balance, p.pubOut);
    }

    function test_ProofBoundMemoIsRecoverableFromLogs() public {
        meter.expectEmit(true, false, false, true, address(vault));
        emit IDreggFiVault.SpendMemo(transfer.nf0, transfer.memoHash);
        vault.spendPrivate(transfer, transferReceipt);
    }

    function test_TransferTwoInputsThreeCommitments() public {
        _measure(transfer, transferReceipt);
    }

    function test_WithdrawTwoInputsToEth() public {
        _measure(withdrawal, withdrawalReceipt);
    }

    // The receipt verifier permits trailing bytes. Padding exercises the vault's proof
    // forwarding costs independently of the cryptographic contents.
    function test_TransferAtSmallWireUpperBound() public {
        _measure(transfer, bytes.concat(transferReceipt, new bytes(108040 - transferReceipt.length)));
    }

    function test_TransferAccepts131072ProofBytes() public {
        _measure(transfer, bytes.concat(transferReceipt, new bytes(CAP - transferReceipt.length)));
    }

    function test_TransferRejects131073ProofBytes() public {
        bytes memory proof = bytes.concat(transferReceipt, new bytes(CAP + 1 - transferReceipt.length));
        IDreggFiVault.SpendParams memory p = transfer;
        assertTrue(verifier.verifyReceipt(SPEND_VK, vault.spendStatementsRoot(p), proof));
        vm.expectRevert(IDreggFiVault.InvalidProof.selector);
        vault.spendPrivate(p, proof);
        assertFalse(vault.nullifiers(p.nf0));
        assertFalse(vault.nullifiers(p.nf1));
        assertEq(vault.nextLeafIndex(), 2);
    }
}
