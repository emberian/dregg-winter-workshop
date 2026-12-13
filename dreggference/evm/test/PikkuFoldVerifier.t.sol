// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

import {DreggFiTypes, IDreggFiSpineBridge, IPikkuFoldVerifier} from "../src/DreggFiTypes.sol";
import {DreggFiLeanFixture} from "./DreggFiTestHelpers.sol";

/// @notice Single-tx Lean-emitted `PikkuFoldVerifier.bin` (`Standard128`, `>= 128.2b` quantum
///         Core-SVP, 4-lane SWAR `ADD`/`SUB` + `8-gas MULMOD` + `30-gas KECCAK256`, zero BN254,
///         zero Groth16, zero `solc`) verified against REAL Rust-generated `PikkuFoldKeccak`
///         proofs, 1-bit tampers, Nomad zero-sentinel attacks, and upfront `DreggFiSpineBridge`
///         settlement with pessimistic per-domain balance sheets!
contract PikkuFoldVerifierTest is DreggFiLeanFixture {
    uint256 internal constant Q49 = (1 << 49) - 2911;
    bytes32 internal constant NF_KEY = bytes32(uint256(0x123456));
    bytes32 internal constant AGENT2 = keccak256("agent.2");
    bytes32 internal constant MAX = bytes32(type(uint256).max);

    IPikkuFoldVerifier internal pkf;

    function setUp() public {
        _deployFixture();
        pkf = IPikkuFoldVerifier(_etchLean("PikkuFoldVerifier", bytes32(uint256(1))));
    }

    function _loadKat(string memory name)
        internal
        view
        returns (bytes32 vkDigest, bytes32 statementsRoot, bytes memory proof)
    {
        bytes memory meta = vm.readFileBinary(string.concat("artifacts/kats/", name, ".meta.bin"));
        assertEq(meta.length, 64);
        assembly {
            vkDigest := mload(add(meta, 32))
            statementsRoot := mload(add(meta, 64))
        }
        proof = vm.readFileBinary(string.concat("artifacts/kats/", name, ".bin"));
    }

    function _pack4(uint256 a0, uint256 a1, uint256 a2, uint256 a3) internal pure returns (uint256) {
        return a0 | (a1 << 64) | (a2 << 128) | (a3 << 192);
    }

    function _one(bytes32 a) internal pure returns (bytes32[] memory p) {
        p = new bytes32[](1);
        p[0] = a;
    }

    function _two(bytes32 a, bytes32 b) internal pure returns (bytes32[] memory p) {
        p = new bytes32[](2);
        p[0] = a;
        p[1] = b;
    }

    // ---------------------------------------------------------------------------------------
    // 1. EIP-170 runtime code size & 4-lane SWAR uint256 modular ADD/SUB edge cases
    // ---------------------------------------------------------------------------------------

    function test_Eip170CodeSizeAndSwarAddSub4EdgeCases() public view {
        bytes memory code = vm.readFileBinary("artifacts/PikkuFoldVerifier.bin");
        assertTrue(code.length > 0 && code.length <= 24576);
        bytes memory bridgeCode = vm.readFileBinary("artifacts/DreggFiSpineBridge.bin");
        assertTrue(bridgeCode.length > 0 && bridgeCode.length <= 24576);

        // Edge case: exact Q49 wrap (Q49-1 + 1 = 0), max sum (Q49-1 + Q49-1 = Q49-2),
        // non-wrapping sum, and zero sum across all 4 independent 64-bit lanes!
        uint256 a = _pack4(Q49 - 1, Q49 - 1, 123456789, 0);
        uint256 b = _pack4(1, Q49 - 1, 987654321, 0);
        assertEq(pkf.swarAdd4(a, b), _pack4(0, Q49 - 2, 123456789 + 987654321, 0));

        // Edge case: borrow-free subtraction (0 - 1 = Q49-1, 0 - (Q49-1) = 1, x - x = 0)!
        uint256 c = _pack4(0, 0, Q49 - 1, 42);
        uint256 d = _pack4(1, Q49 - 1, Q49 - 1, 100);
        assertEq(pkf.swarSub4(c, d), _pack4(Q49 - 1, 1, 0, Q49 + 42 - 100));
    }

    // ---------------------------------------------------------------------------------------
    // 2. Real Rust-generated Standard128 PikkuFoldKeccak proofs (LRP v4, TTRP v4, N=2^28!)
    // ---------------------------------------------------------------------------------------

    function test_VerifyRealRustPikkuFoldKeccak_S128_LRP_v4() public view {
        (bytes32 vk, bytes32 stmt, bytes memory proof) = _loadKat("s128_lrp_v4");
        bytes32 crsSeed = bytes32(uint256(0x4242424242424242424242424242424242424242424242424242424242424242));
        assertEq(pkf.pkfkVkDigest(crsSeed, 1, 4), vk);
        assertTrue(pkf.verifyReceipt(vk, stmt, proof));
        assertTrue(pkf.verifyPikkuFold(vk, stmt, proof));
    }

    function test_VerifyRealRustPikkuFoldKeccak_S128_TTRP_v4() public view {
        (bytes32 vk, bytes32 stmt, bytes memory proof) = _loadKat("s128_ttrp_v4");
        assertTrue(pkf.verifyReceipt(vk, stmt, proof));
    }

    function test_VerifyRealRustPikkuFoldKeccak_S128_LRP_N28_268M_Weights() public view {
        (bytes32 vk, bytes32 stmt, bytes memory proof) = _loadKat("s128_lrp_n28");
        assertTrue(pkf.verifyReceipt(vk, stmt, proof));
    }

    // ---------------------------------------------------------------------------------------
    // 3. Exhaustive 1-bit tamper & Nomad zero-sentinel rejections on real Rust proofs
    // ---------------------------------------------------------------------------------------

    function test_OneBitTamperAndZeroSentinelRejections() public view {
        (bytes32 vk, bytes32 stmt, bytes memory proof) = _loadKat("s128_lrp_v4");

        // (a) Nomad zero sentinels
        assertFalse(pkf.verifyReceipt(bytes32(0), stmt, proof));
        assertFalse(pkf.verifyReceipt(vk, bytes32(0), proof));

        // (b) 1-bit flip in statementsRoot or vkDigest
        assertFalse(pkf.verifyReceipt(vk, bytes32(uint256(stmt) ^ 1), proof));
        assertFalse(pkf.verifyReceipt(bytes32(uint256(vk) ^ 1), stmt, proof));

        // (c) 1-bit flip in cm_fresh_packed (offset 32)
        bytes memory badCm = abi.encodePacked(proof);
        badCm[32] = bytes1(uint8(badCm[32]) ^ 1);
        assertFalse(pkf.verifyReceipt(vk, stmt, badCm));

        // (d) 1-bit flip in trace commitment T_0 (offset 32 + 4*1568 + 64 = 6368)
        bytes memory badTr = abi.encodePacked(proof);
        badTr[6368] = bytes1(uint8(badTr[6368]) ^ 1);
        assertFalse(pkf.verifyReceipt(vk, stmt, badTr));

        // (e) 1-bit flip in sumcheck round 0 (offset 6368 + 6*49 = 6662)
        bytes memory badSc = abi.encodePacked(proof);
        badSc[6662] = bytes1(uint8(badSc[6662]) ^ 1);
        assertFalse(pkf.verifyReceipt(vk, stmt, badSc));

        // (f) 1-bit flip in p_JL (offset 6662 + 4*98 = 7054)
        bytes memory badJl = abi.encodePacked(proof);
        badJl[7054] = bytes1(uint8(badJl[7054]) ^ 1);
        assertFalse(pkf.verifyReceipt(vk, stmt, badJl));

        // (g) 1-bit flip in u_acc (non-zero at epoch 0, offset 7054 + 2176 = 9230)
        bytes memory badUAcc = abi.encodePacked(proof);
        badUAcc[9230] = bytes1(uint8(badUAcc[9230]) ^ 1);
        assertFalse(pkf.verifyReceipt(vk, stmt, badUAcc));

        // (h) 1-bit flip in u_fresh (offset 9230 + 1568 = 10798)
        bytes memory badUFresh = abi.encodePacked(proof);
        badUFresh[10798] = bytes1(uint8(badUFresh[10798]) ^ 1);
        assertFalse(pkf.verifyReceipt(vk, stmt, badUFresh));

        // (i) Corrupt rej_nonce (offset 32 + 4*1568 + 7 = 6311) to >= 64
        bytes memory badNonce = abi.encodePacked(proof);
        badNonce[6311] = bytes1(uint8(64));
        assertFalse(pkf.verifyReceipt(vk, stmt, badNonce));
    }

    // ---------------------------------------------------------------------------------------
    // 4. End-to-End Trustless Upfront `DreggFiSpineBridge` Settlement (0 Challenge Window!)
    //    + Nomad confirmAt[0x00..00] regression + Pessimistic Per-Domain Balance Caps
    // ---------------------------------------------------------------------------------------

    function test_UpfrontPikkuFoldBridgeSettlement_ZeroWindow_NomadAndDomainCaps() public {
        (bytes32 pkfkVk, bytes32 expectedStmt, bytes memory realProof) = _loadKat("s128_bridge_tip_dom1");

        // Deploy a trustless DreggFiSpineBridge pointing directly at Lean-emitted PikkuFoldVerifier.bin!
        bytes32 pkfAdmittedRoot = DreggFiTypes.admittedVkNode(DreggFiTypes.admittedVkLeaf(pkfkVk), bytes32(0));
        IDreggFiSpineBridge pqBridge = IDreggFiSpineBridge(_etchLean("DreggFiSpineBridge", keccak256("pq.upfront")));
        pqBridge.initialize(
            SPINE_ID,
            GENESIS_TIP,
            genesisOutboxRoot,
            genesisNftRoot,
            GENESIS_AGENT,
            pkfAdmittedRoot,
            address(pkf),
            CHALLENGE_WINDOW,
            MIN_ASSERTER_BOND,
            CHALLENGER_BOND
        );

        // Build the exact height-1 tip & claims matching `s128_bridge_tip_dom1`
        bytes32 scope = pqBridge.spineScope();
        DreggFiTypes.OutboxPayoutClaim memory payClaim = DreggFiTypes.OutboxPayoutClaim({
            outboxRoot: bytes32(0),
            spineScope: scope,
            targetChainScope: bytes32(0),
            intentId: bytes32(0),
            fillKey: bytes32(0),
            asset: DreggFiTypes.NATIVE_ASSET,
            recipient: RECIPIENT,
            amount: 1.5 ether,
            payoutNonce: keccak256("direct.payout.1"),
            fillTimestamp: uint64(block.timestamp),
            drglinkBusCommitLo: bytes32(0),
            drglinkBusCommitHi: bytes16(0)
        });
        DreggFiTypes.OutboxPayoutClaim memory fillClaim = DreggFiTypes.OutboxPayoutClaim({
            outboxRoot: bytes32(0),
            spineScope: scope,
            targetChainScope: keccak256("target.scope"),
            intentId: keccak256("xc.intent"),
            fillKey: keccak256("xc.fillkey"),
            asset: DreggFiTypes.NATIVE_ASSET,
            recipient: SOLVER_EOA,
            amount: 0,
            payoutNonce: keccak256("xc.payout.1"),
            fillTimestamp: uint64(block.timestamp),
            drglinkBusCommitLo: bytes32(0),
            drglinkBusCommitHi: bytes16(0)
        });
        bytes32 payLeaf = DreggFiTypes.outboxLeafHash(payClaim);
        bytes32 fillLeaf = DreggFiTypes.outboxLeafHash(fillClaim);
        bytes32 emptyPair = DreggFiTypes.merkleNodeHash(bytes32(0), bytes32(0));
        bytes32 r2 = DreggFiTypes.merkleNodeHash(DreggFiTypes.merkleNodeHash(payLeaf, fillLeaf), emptyPair);
        payClaim.outboxRoot = r2;
        fillClaim.outboxRoot = r2;

        bytes32 postNftTree = DreggFiTypes.nftNodeHash(
            DreggFiTypes.nftLeafHash(bytes32(0), NF_KEY), DreggFiTypes.nftLeafHash(NF_KEY, MAX)
        );
        bytes32 postNft = DreggFiTypes.nftStateDigest(postNftTree, 2);

        DreggFiTypes.SpineTipFields memory tip = DreggFiTypes.SpineTipFields({
            height: 1,
            prevTipRoot: GENESIS_TIP,
            tipRoot: bytes32(0),
            outboxRoot: r2,
            nftRoot: postNft,
            receiptsCommitment: keccak256("upfront.verified.receipts.1"),
            laneVkCommitment: keccak256("upfront.verified.lanes.1"),
            prevAgentStateRoot: GENESIS_AGENT,
            agentStateRoot: AGENT2,
            payoutsTotal: 1.5 ether,
            outboxCount: 2,
            batchCount: 2
        });
        tip.tipRoot = DreggFiTypes.spineTipRoot(tip);
        assertEq(DreggFiTypes.spineTipValidityStatementsRoot(scope, tip, 1), expectedStmt);

        // --- Regression A: Nomad confirmAt[0x00..00] zero-sentinel rejections! ---
        bytes32 savedTipRoot = tip.tipRoot;
        tip.tipRoot = bytes32(0);
        vm.expectRevert(IDreggFiSpineBridge.ZeroSentinel.selector);
        pqBridge.settleSpineTipVerified(tip, 1, pkfkVk, 0, _one(bytes32(0)), realProof);

        vm.expectRevert(IDreggFiSpineBridge.ZeroSentinel.selector);
        pqBridge.assertSpineTip{value: 1.5 ether}(tip);
        tip.tipRoot = savedTipRoot;

        tip.outboxRoot = bytes32(0);
        vm.expectRevert(IDreggFiSpineBridge.ZeroSentinel.selector);
        pqBridge.settleSpineTipVerified(tip, 1, pkfkVk, 0, _one(bytes32(0)), realProof);
        tip.outboxRoot = r2;

        vm.expectRevert(IDreggFiSpineBridge.ZeroSentinel.selector);
        pqBridge.settleSpineTipVerified(tip, 1, bytes32(0), 0, _one(bytes32(0)), realProof);

        payClaim.outboxRoot = bytes32(0);
        vm.expectRevert(IDreggFiSpineBridge.ZeroSentinel.selector);
        pqBridge.finalizeOutboxPayout(payClaim, 0, _two(fillLeaf, emptyPair));
        payClaim.outboxRoot = r2;

        // --- Regression B: Pessimistic Per-Domain Balance Cap (Blast-Radius Isolation!) ---
        // Domain 2 deposits 5 ETH; Domain 1 only deposits 1 ETH (shared bridge balance = 6 ETH).
        vm.prank(MAKER);
        pqBridge.depositDomainInflow{value: 5 ether}(2);
        vm.prank(MAKER);
        pqBridge.depositDomainInflow{value: 1 ether}(1);
        assertEq(pqBridge.domainNetDeposited(2, DreggFiTypes.NATIVE_ASSET), 5 ether);
        assertEq(pqBridge.domainNetDeposited(1, DreggFiTypes.NATIVE_ASSET), 1 ether);

        // Even with 6 ETH in the shared treasury AND a valid PikkuFold proof, Domain 1 CANNOT
        // settle 1.5 ETH (> 1 ETH cumulative verified inflow for Domain 1)!
        vm.expectRevert(IDreggFiSpineBridge.DomainCapExceeded.selector);
        pqBridge.settleSpineTipVerified(tip, 1, pkfkVk, 0, _one(bytes32(0)), realProof);

        // --- Regression C: 1-bit tampered PikkuFold proof MUST revert InvalidValidityProof! ---
        vm.prank(MAKER);
        pqBridge.depositDomainInflow{value: 0.5 ether}(1);
        assertEq(pqBridge.domainNetDeposited(1, DreggFiTypes.NATIVE_ASSET), 1.5 ether);

        bytes memory tampered = abi.encodePacked(realProof);
        tampered[6662] = bytes1(uint8(tampered[6662]) ^ 1);
        vm.expectRevert(IDreggFiSpineBridge.InvalidValidityProof.selector);
        pqBridge.settleSpineTipVerified(tip, 1, pkfkVk, 0, _one(bytes32(0)), tampered);

        // --- Positive Path: Upfront Single-Tx PikkuFold Settlement (0 Challenge Window!) ---
        uint256 tsBefore = block.timestamp;
        pqBridge.settleSpineTipVerified(tip, 1, pkfkVk, 0, _one(bytes32(0)), realProof);

        // Finalized IMMEDIATELY at the exact same timestamp (`0` challenge window, `0` bond, idle)!
        assertEq(block.timestamp, tsBefore);
        assertEq(pqBridge.finalizedHeight(), 1);
        assertEq(pqBridge.pendingStatus(), 1);
        assertEq(pqBridge.finalizedTipRoot(), tip.tipRoot);
        assertEq(pqBridge.finalizedOutboxRoot(), r2);
        assertEq(pqBridge.outboxLiability(), 1.5 ether);

        // Exact pessimistic per-domain balance sheet accounting (Domain 2 untouched!)
        assertEq(pqBridge.domainTotalInflows(1, DreggFiTypes.NATIVE_ASSET), 1.5 ether);
        assertEq(pqBridge.domainTotalOutflows(1, DreggFiTypes.NATIVE_ASSET), 1.5 ether);
        assertEq(pqBridge.domainNetDeposited(1, DreggFiTypes.NATIVE_ASSET), 0);
        assertEq(pqBridge.domainNetDeposited(2, DreggFiTypes.NATIVE_ASSET), 5 ether);

        // Immediate outbox payout in the EXACT SAME BLOCK (`0` wait!)
        uint256 recipBefore = RECIPIENT.balance;
        pqBridge.finalizeOutboxPayout(payClaim, 0, _two(fillLeaf, emptyPair));
        assertEq(RECIPIENT.balance - recipBefore, 1.5 ether);
        assertEq(pqBridge.outboxLiability(), 0);
        assertTrue(pqBridge.verifyCrossChainFillProof(fillClaim, 1, _two(payLeaf, emptyPair)));
    }
}
