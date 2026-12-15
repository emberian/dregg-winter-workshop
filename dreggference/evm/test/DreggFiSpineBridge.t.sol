// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

import {DreggFiTypes, IDreggFiSpineBridge, IDreggFiVault} from "../src/DreggFiTypes.sol";
import {SpendWitness, VmLogs, WitnessSpendVerifier} from "./DreggFiWalkAwayExit.t.sol";
import {DreggFiLeanFixture} from "./DreggFiTestHelpers.sol";

/// @notice Fault court of the Lean-emitted `DreggFiSpineBridge` (`artifacts/DreggFiSpineBridge.bin`):
///         the honest path through all four faults on every lane, and one regression per
///         `REVIEW_08` finding (C-1 a/b/c/d, C-2, H-2, H-3) that the handwritten contract failed.
contract DreggFiSpineBridgeTest is DreggFiLeanFixture {
    bytes32 internal constant NF_KEY = bytes32(uint256(0x123456));
    bytes32 internal constant AGENT1 = keccak256("agent.1");
    bytes32 internal constant AGENT2 = keccak256("agent.2");
    bytes32 internal constant MAX = bytes32(type(uint256).max);

    uint8 internal constant MUT_NONE = 0;
    uint8 internal constant MUT_FREE_MIDDLE_FOLD = 1; // C-1(a): lane 1 does not chain from lane 0
    uint8 internal constant MUT_FREE_PREV_OUTBOX = 2; // C-1(b): lane 0 appends to a made-up outbox
    uint8 internal constant MUT_HIDDEN_PAYOUT = 3; // C-1(d): payout commitment with no disclosed leaf

    // Two-lane block: lane 0 inserts a nullifier and pays 1.5 ETH (outbox slot 0), lane 1 records a
    // zero-amount cross-chain fill leaf (outbox slot 1).
    DreggFiTypes.LaneRecord internal lane0;
    DreggFiTypes.LaneRecord internal lane1;
    DreggFiTypes.SpineTipFields internal tip;
    DreggFiTypes.OutboxPayoutClaim internal payClaim;
    DreggFiTypes.OutboxPayoutClaim internal fillClaim;
    bytes32 internal leaf0;
    bytes32 internal leaf1;
    bytes32 internal payLeaf;
    bytes32 internal fillLeaf;
    bytes32 internal postNftTree;
    bytes32 internal emptyPair;

    function setUp() public {
        _deployFixture();
        emptyPair = DreggFiTypes.merkleNodeHash(bytes32(0), bytes32(0));
        vm.deal(address(bridge), 5 ether); // treasury backing for outbox payouts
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

    function _buildBlock(uint64 height, uint8 mutation) internal {
        DreggFiTypes.OutboxPayoutClaim memory fill;
        fill.spineScope = bridge.spineScope();
        fill.targetChainScope = keccak256("target.scope");
        fill.intentId = keccak256("xc.intent");
        fill.fillKey = keccak256("xc.fillkey");
        fill.recipient = SOLVER_EOA;
        fill.payoutNonce = keccak256("xc.payout.1");
        fill.fillTimestamp = uint64(block.timestamp);
        _buildBlockWithFill(height, mutation, fill);
    }

    function _buildBlockWithFill(uint64 height, uint8 mutation, DreggFiTypes.OutboxPayoutClaim memory fill) internal {
        bytes32 scope = bridge.spineScope();
        payClaim = DreggFiTypes.OutboxPayoutClaim({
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
        fillClaim = fill;
        payLeaf = DreggFiTypes.outboxLeafHash(payClaim);
        fillLeaf = DreggFiTypes.outboxLeafHash(fillClaim);
        bytes32 r1 = DreggFiTypes.merkleNodeHash(DreggFiTypes.merkleNodeHash(payLeaf, bytes32(0)), emptyPair);
        bytes32 r2 = DreggFiTypes.merkleNodeHash(DreggFiTypes.merkleNodeHash(payLeaf, fillLeaf), emptyPair);
        payClaim.outboxRoot = r2;
        fillClaim.outboxRoot = r2;

        postNftTree = DreggFiTypes.nftNodeHash(
            DreggFiTypes.nftLeafHash(bytes32(0), NF_KEY), DreggFiTypes.nftLeafHash(NF_KEY, MAX)
        );
        bytes32 postNft = DreggFiTypes.nftStateDigest(postNftTree, 2);

        lane0 = DreggFiTypes.LaneRecord({
            vkDigest: LANE_VK,
            nullifier: NF_KEY,
            prevFold: GENESIS_TIP,
            prevNftState: genesisNftRoot,
            postNftState: postNft,
            prevAgentState: GENESIS_AGENT,
            postAgentState: AGENT1,
            prevOutboxRoot: mutation == MUT_FREE_PREV_OUTBOX ? emptyPair : genesisOutboxRoot,
            prevOutboxCount: 0,
            postOutboxRoot: r1,
            payoutCommit: mutation == MUT_HIDDEN_PAYOUT ? keccak256("payout.commit.0") : payLeaf,
            payoutAmount: 1.5 ether,
            prevPaidTotal: 0
        });
        leaf0 = DreggFiTypes.laneLeafHash(lane0);
        lane1 = DreggFiTypes.LaneRecord({
            vkDigest: LANE_VK,
            nullifier: bytes32(0),
            prevFold: mutation == MUT_FREE_MIDDLE_FOLD
                ? keccak256("free.fold")
                : DreggFiTypes.headerFoldStep(GENESIS_TIP, leaf0),
            prevNftState: postNft,
            postNftState: postNft,
            prevAgentState: AGENT1,
            postAgentState: AGENT2,
            prevOutboxRoot: r1,
            prevOutboxCount: 1,
            postOutboxRoot: r2,
            payoutCommit: fillLeaf,
            payoutAmount: 0,
            prevPaidTotal: 1.5 ether
        });
        leaf1 = DreggFiTypes.laneLeafHash(lane1);

        tip = DreggFiTypes.SpineTipFields({
            height: height,
            prevTipRoot: GENESIS_TIP,
            tipRoot: bytes32(0),
            outboxRoot: r2,
            nftRoot: postNft,
            receiptsCommitment: DreggFiTypes.headerFoldStep(lane1.prevFold, leaf1),
            laneVkCommitment: DreggFiTypes.merkleNodeHash(leaf0, leaf1),
            prevAgentStateRoot: GENESIS_AGENT,
            agentStateRoot: AGENT2,
            payoutsTotal: 1.5 ether,
            outboxCount: 2,
            batchCount: 2
        });
        tip.tipRoot = DreggFiTypes.spineTipRoot(tip);
    }

    function _assertTip() internal {
        uint128 bond = bridge.requiredTipBond(tip.payoutsTotal);
        vm.prank(ASSERTER);
        bridge.assertSpineTip{value: bond}(tip);
    }

    function _challenge(uint8 kind, uint16 lane) internal {
        vm.prank(CHALLENGER);
        bridge.challengeSpineTip{value: CHALLENGER_BOND}(tip, kind, lane);
    }

    function _lane(uint16 i) internal view returns (DreggFiTypes.LaneRecord memory r, bytes32[] memory proof) {
        (r, proof) = i == 0 ? (lane0, _one(leaf1)) : (lane1, _one(leaf0));
    }

    function _evidence(uint8 kind, uint16 i, bytes memory zkProof) internal view returns (bytes memory) {
        (DreggFiTypes.LaneRecord memory cur, bytes32[] memory curProof) = _lane(i);
        if (kind == DreggFiTypes.FAULT_HEADER_FOLD) {
            DreggFiTypes.LaneRecord memory prev;
            bytes32[] memory prevProof = new bytes32[](0);
            if (i > 0) (prev, prevProof) = _lane(i - 1);
            return abi.encode(cur, curProof, prev, prevProof);
        }
        if (kind == DreggFiTypes.FAULT_NFT_GAP) {
            // Gap (0, MAX) at slot 0 splits into (0, nf) and, in free slot 1, (nf, MAX).
            return abi.encode(
                cur, curProof, bytes32(0), MAX, uint64(0), uint64(1), genesisNftTree, postNftTree,
                _one(DreggFiTypes.nftLeafHash(bytes32(0), bytes32(0))),
                _one(DreggFiTypes.nftLeafHash(bytes32(0), NF_KEY))
            );
        }
        if (kind == DreggFiTypes.FAULT_OBJECT_LANE) {
            return abi.encode(cur, curProof, uint8(0), _one(bytes32(0)), zkProof);
        }
        return i == 0
            ? abi.encode(cur, curProof, payClaim, _two(bytes32(0), emptyPair))
            : abi.encode(cur, curProof, fillClaim, _two(payLeaf, emptyPair));
    }

    /// @notice Receipt for the statements root the bridge derives from the lane's own leaf.
    function _laneReceipt(uint16 i) internal returns (bytes memory) {
        bytes32 leaf = i == 0 ? leaf0 : leaf1;
        return _makeSingleReceiptProof(LANE_VK, DreggFiTypes.laneStatementsRoot(bridge.spineScope(), leaf));
    }

    function _answer(uint8 kind, uint16 lane) internal {
        bytes memory zk = kind == DreggFiTypes.FAULT_OBJECT_LANE ? _laneReceipt(lane) : bytes("");
        bridge.answerChallengeWithProof(tip, kind, lane, _evidence(kind, lane, zk));
    }

    function _expectUnanswerable(uint8 kind, uint16 lane, bytes memory zk) internal {
        _challenge(kind, lane);
        bytes memory ev = _evidence(kind, lane, zk);
        vm.expectRevert(IDreggFiSpineBridge.InvalidFaultEvidence.selector);
        bridge.answerChallengeWithProof(tip, kind, lane, ev);
    }

    // ---------------------------------------------------------------------------------------
    // Honest path: every fault on every lane is answerable; payout; fill leaf is view-only.
    // ---------------------------------------------------------------------------------------

    function test_ChainedCourtAnswersEveryFaultThenPaysOut() public {
        _buildBlock(1, MUT_NONE);
        _assertTip();
        assertEq(bridge.tipSeq(), 1);

        uint256 asserterBefore = ASSERTER.balance;
        for (uint16 lane = 0; lane < 2; lane++) {
            for (uint8 kind = 1; kind <= 4; kind++) {
                _challenge(kind, lane);
                _answer(kind, lane);
                assertTrue(bridge.faultAnswered(DreggFiTypes.challengeKey(1, tip.tipRoot, kind, lane)));
            }
        }
        assertEq(ASSERTER.balance - asserterBefore, 8 * uint256(CHALLENGER_BOND));
        assertEq(bridge.heldChallengeBonds(), 0);
        assertEq(bridge.pendingOpenChallenges(), 0);

        vm.prank(CHALLENGER);
        vm.expectRevert(IDreggFiSpineBridge.FaultAlreadyAnswered.selector);
        bridge.challengeSpineTip{value: CHALLENGER_BOND}(tip, DreggFiTypes.FAULT_HEADER_FOLD, 0);
        vm.prank(CHALLENGER);
        vm.expectRevert(IDreggFiSpineBridge.InvalidFaultKind.selector);
        bridge.challengeSpineTip{value: CHALLENGER_BOND}(tip, DreggFiTypes.FAULT_HEADER_FOLD, 2);

        vm.expectRevert(IDreggFiSpineBridge.ChallengeWindowOpen.selector);
        bridge.finalizeSpineTip(tip);
        vm.warp(uint256(bridge.pendingChallengeDeadline()) + 1);
        bridge.finalizeSpineTip(tip);
        assertEq(bridge.finalizedHeight(), 1);
        assertEq(bridge.finalizedOutboxCount(), 2);
        assertEq(bridge.outboxLiability(), 1.5 ether);
        assertEq(bridge.finalizedOutboxRoot(), tip.outboxRoot);

        uint256 recipBefore = RECIPIENT.balance;
        bridge.finalizeOutboxPayout(payClaim, 0, _two(fillLeaf, emptyPair));
        assertEq(RECIPIENT.balance - recipBefore, 1.5 ether);
        assertEq(bridge.outboxLiability(), 0);
        vm.expectRevert(IDreggFiSpineBridge.OutboxNonceAlreadySpent.selector);
        bridge.finalizeOutboxPayout(payClaim, 0, _two(fillLeaf, emptyPair));

        // H-2: the fill leaf verifies as a view and can never be consumed on the bridge.
        assertTrue(bridge.verifyCrossChainFillProof(fillClaim, 1, _two(payLeaf, emptyPair)));
        vm.expectRevert(IDreggFiSpineBridge.NotDirectPayout.selector);
        bridge.finalizeOutboxPayout(fillClaim, 1, _two(payLeaf, emptyPair));
        assertTrue(bridge.verifyCrossChainFillProof(fillClaim, 1, _two(payLeaf, emptyPair)));
        assertFalse(bridge.verifyCrossChainFillProof(fillClaim, 0, _two(payLeaf, emptyPair)));
    }

    // Execute both vaults in one Foundry instance. The observer checks the target locally;
    // the bridge's lane receipts still rely on the fixture's trusted registrar.
    bytes32 internal constant BUYER_KEY = keccak256("target.buyer.key");
    address internal constant SOLVER_ORIGIN = address(0x501F01);
    bytes32 internal constant FILLED =
        keccak256("CrossChainIntentFilledOnTarget(bytes32,bytes32,bytes32,address,uint128,bytes32,uint64)");

    function _observeFill(IDreggFiVault target, DreggFiTypes.CrossChainCoReceiptTerms memory terms)
        internal
        returns (DreggFiTypes.OutboxPayoutClaim memory c, SpendWitness.Witness memory w)
    {
        VmLogs logs = VmLogs(address(vm));
        vm.startPrank(SOLVER_EOA);
        usdc.approve(address(target), 9_100e6);
        logs.recordLogs();
        target.fillCrossChainIntentOnTarget(terms, 9_100e6, SOLVER_ORIGIN);
        vm.stopPrank();
        VmLogs.Log[] memory events = logs.getRecordedLogs();
        bytes32 cm;
        uint128 amount;
        for (uint256 i; i < events.length; ++i) {
            VmLogs.Log memory e = events[i];
            if (e.emitter != address(target) || e.topics.length != 4 || e.topics[0] != FILLED) continue;
            assertEq(e.topics[3], terms.originChainScope);
            c.intentId = e.topics[1];
            c.fillKey = e.topics[2];
            (c.recipient, amount, cm, c.fillTimestamp) = abi.decode(e.data, (address, uint128, bytes32, uint64));
        }
        c.targetChainScope = target.poolScope();
        assertEq(c.intentId, DreggFiTypes.crossChainIntentId(terms));
        assertEq(c.fillKey, DreggFiTypes.crossChainFillKey(c.intentId, c.targetChainScope));
        assertTrue(target.targetChainFilled(c.fillKey));
        assertEq(c.recipient, SOLVER_ORIGIN);
        assertEq(c.fillTimestamp, block.timestamp);
        assertEq(amount, 9_100e6);
        assertEq(target.vaultLiability(terms.buyAsset), amount);
        assertEq(usdc.balanceOf(address(target)), amount);

        // Reconstruct the note and its depth-16 path independently of the fill's return values.
        bytes24 salt = DreggFiTypes.deriveProceedsSalt(c.fillKey, terms.originNullifier, c.targetChainScope);
        assertEq(cm, DreggFiTypes.noteCommitment(terms.buyAsset, amount, terms.receivePrecommit, bytes32(0), salt));
        w.sk = BUYER_KEY;
        w.inputs[0].asset = terms.buyAsset;
        w.inputs[0].amount = amount;
        w.inputs[0].salt = salt;
        bytes32 z;
        for (uint256 l; l < 16; ++l) {
            w.inputs[0].siblings[l] = [z, z, z];
            z = DreggFiTypes.quadNodeHash(z, z, z, z);
        }
        w.p.poolRoot = SpendWitness.pathRoot(cm, 0, w.inputs[0].siblings);
        assertEq(target.commitRoot(), w.p.poolRoot);
        assertEq(target.committedLeafCount(), 1);
        w.inputs[1].dummy = true;
        bytes32 dummy = DreggFiTypes.noteCommitment(bytes32(0), 0, terms.receivePrecommit, bytes32(0), bytes24(0));
        w.p.nf0 = DreggFiTypes.noteNullifier(w.sk, cm, 0, c.targetChainScope);
        w.p.nf1 = DreggFiTypes.noteNullifier(w.sk, dummy, 0, c.targetChainScope);
        w.p.pubAsset = terms.buyAsset;
        w.p.pubOut = amount;
        w.p.recipient = RECIPIENT;
        w.p.memoHash = keccak256("fill.withdrawal");

        c.asset = terms.sellAsset;
        c.drglinkBusCommitLo = terms.drglinkBusCommitLo;
        c.drglinkBusCommitHi = terms.drglinkBusCommitHi;
        c.payoutNonce = keccak256(abi.encode(c.fillKey, w.p.poolRoot, cm));
    }

    function test_ObservedTargetFillSurvivesCourtAndPreemptsRefund() public {
        _settleObservedFill(false);
    }

    function test_ObservedTargetFillWithUpfrontReceiptPreemptsRefund() public {
        _settleObservedFill(true);
    }

    function _finalizeWithReceipt() internal {
        // Only the separate direct payout in slot 0 needs bridge treasury funding.
        uint64 domain = 8453;
        vm.prank(ASSERTER);
        bridge.depositDomainInflow{value: payClaim.amount}(domain);
        bytes32 scope = bridge.spineScope();
        bytes memory foreign =
            _makeSingleReceiptProof(LANE_VK, DreggFiTypes.spineTipValidityStatementsRoot(scope, tip, 1));
        bytes32[] memory admission = _one(bytes32(0));
        vm.expectRevert(IDreggFiSpineBridge.InvalidValidityProof.selector);
        bridge.settleSpineTipVerified(tip, domain, LANE_VK, 0, admission, foreign);
        assertEq(bridge.domainTotalOutflows(domain, payClaim.asset), 0);
        bytes memory receipt =
            _makeSingleReceiptProof(LANE_VK, DreggFiTypes.spineTipValidityStatementsRoot(scope, tip, domain));
        bridge.settleSpineTipVerified(tip, domain, LANE_VK, 0, admission, receipt);
        assertEq(bridge.domainTotalOutflows(domain, payClaim.asset), payClaim.amount);
    }

    function _settleObservedFill(bool upfront) internal {
        DreggFiTypes.CrossChainCoReceiptTerms memory t;
        t.originChainScope = vault.poolScope();
        vm.chainId(8453);
        bytes32 pool = keccak256("target.pool");
        IDreggFiVault target = IDreggFiVault(_etchLean("DreggFiVault", pool));
        target.initialize(
            pool, address(new WitnessSpendVerifier(SPEND_VK)), address(bridge), SPEND_VK, FILL_VK, FINALITY_GRACE
        );
        t.targetChainScope = target.poolScope();
        t.buyAsset = DreggFiTypes.assetFromToken(address(usdc));
        vm.chainId(1);
        t.originNullifier = keccak256("origin.nf");
        t.sellAmount = 3 ether;
        t.minBuyAmount = 9_000e6;
        t.receivePrecommit = SpendWitness.ownerRootOf(BUYER_KEY);
        t.ownerRoot = keccak256("maker.owner");
        t.expiryTimestamp = uint64(block.timestamp + 30 minutes);
        t.drglinkBusCommitLo = keccak256("link.lo");
        t.drglinkBusCommitHi = bytes16(keccak256("link.hi"));
        t.nonce = keccak256("order.nonce");
        vm.prank(MAKER);
        bytes32 intent = vault.escrowCrossChainIntent{value: t.sellAmount}(t);

        vm.chainId(8453);
        vm.warp(t.expiryTimestamp - 1);
        (DreggFiTypes.OutboxPayoutClaim memory c, SpendWitness.Witness memory w) = _observeFill(target, t);
        assertEq(c.intentId, intent);
        vm.chainId(1);
        vm.warp(t.expiryTimestamp + FINALITY_GRACE + 1);
        vm.prank(MAKER);
        vault.requestOriginRefund(t, "");
        uint64 deadline = vault.refundDeadlines(intent);
        c.spineScope = bridge.spineScope();
        _buildBlockWithFill(1, MUT_NONE, c);
        if (!upfront) _assertTip();
        bytes32[] memory path = _two(payLeaf, emptyPair);
        vm.expectRevert(IDreggFiVault.InvalidCrossChainClaim.selector);
        vault.settleOriginEscrowViaSpine(t, fillClaim, 1, path);
        if (upfront) {
            _finalizeWithReceipt();
        } else {
            for (uint8 kind = 1; kind <= 4; ++kind) {
                _challenge(kind, 1);
                _answer(kind, 1);
            }
            vm.warp(uint256(bridge.pendingChallengeDeadline()) + 1);
            bridge.finalizeSpineTip(tip);
        }
        assertTrue(block.timestamp < deadline);
        assertEq(vault.vaultLiability(t.sellAsset), t.sellAmount);
        uint256 before = SOLVER_ORIGIN.balance;
        vault.settleOriginEscrowViaSpine(t, fillClaim, 1, path);
        assertEq(SOLVER_ORIGIN.balance - before, t.sellAmount);
        assertEq(vault.vaultLiability(t.sellAsset), 0);
        assertEq(vault.refundDeadlines(intent), 0);
        assertEq(bridge.outboxLiability(), payClaim.amount);
        vm.warp(deadline + 1);
        vm.prank(MAKER);
        vm.expectRevert(IDreggFiVault.IntentNotOpen.selector);
        vault.finalizeOriginRefund(t);

        // The buyer can withdraw the improved amount with the independently rebuilt witness.
        vm.chainId(8453);
        target.spendPrivate(w.p, abi.encode(w));
        assertEq(usdc.balanceOf(RECIPIENT), 9_100e6);
        assertEq(target.vaultLiability(t.buyAsset), 0);
        assertTrue(target.nullifiers(w.p.nf0));
    }

    // ---------------------------------------------------------------------------------------
    // C-1: a prepared asserter can no longer answer with self-consistent free values.
    // ---------------------------------------------------------------------------------------

    function _slashAndCheckCancelled(uint8 kind, uint16 lane) internal {
        vm.warp(block.timestamp + CHALLENGE_WINDOW + 1);
        bridge.slashUnansweredChallenge(tip.height, kind, lane);
        assertEq(bridge.pendingStatus(), 1);
        assertEq(bridge.finalizedHeight(), 0);
        assertFalse(bridge.finalizedOutboxRoots(tip.outboxRoot));
    }

    function test_C1a_UnchainedMiddleLaneIsSlashed() public {
        _buildBlock(1, MUT_FREE_MIDDLE_FOLD);
        _assertTip();
        // Lane 0 still chains from the finalized state and answers; lane 1 cannot.
        _challenge(DreggFiTypes.FAULT_HEADER_FOLD, 0);
        _answer(DreggFiTypes.FAULT_HEADER_FOLD, 0);
        _expectUnanswerable(DreggFiTypes.FAULT_HEADER_FOLD, 1, "");
        _slashAndCheckCancelled(DreggFiTypes.FAULT_HEADER_FOLD, 1);
    }

    function test_C1b_OutboxAppendMustChainFromFinalizedRoot() public {
        _buildBlock(1, MUT_FREE_PREV_OUTBOX);
        _assertTip();
        _expectUnanswerable(DreggFiTypes.FAULT_HEADER_FOLD, 0, "");
        _slashAndCheckCancelled(DreggFiTypes.FAULT_HEADER_FOLD, 0);
    }

    function test_C1c_ReceiptForAnotherStatementsRootIsRejected() public {
        _buildBlock(1, MUT_NONE);
        _assertTip();
        // A valid receipt under the admitted VK, but for a statements root not derived from the lane.
        bytes memory foreign = _makeSingleReceiptProof(LANE_VK, keccak256("lane0.statements.root"));
        _expectUnanswerable(DreggFiTypes.FAULT_OBJECT_LANE, 0, foreign);
        // The receipt for lane 1 does not answer lane 0 either.
        bytes memory other = _laneReceipt(1);
        bytes memory ev = _evidence(DreggFiTypes.FAULT_OBJECT_LANE, 0, other);
        vm.expectRevert(IDreggFiSpineBridge.InvalidFaultEvidence.selector);
        bridge.answerChallengeWithProof(tip, DreggFiTypes.FAULT_OBJECT_LANE, 0, ev);
        _answer(DreggFiTypes.FAULT_OBJECT_LANE, 0);
    }

    function test_C1d_UndisclosedPayoutLeafIsSlashed() public {
        _buildBlock(1, MUT_HIDDEN_PAYOUT);
        _assertTip();
        _expectUnanswerable(DreggFiTypes.FAULT_OUTBOX_APPEND, 0, "");
        _slashAndCheckCancelled(DreggFiTypes.FAULT_OUTBOX_APPEND, 0);
    }

    // ---------------------------------------------------------------------------------------
    // C-2: a self-bonded tip cannot declare payouts the treasury does not already back.
    // ---------------------------------------------------------------------------------------

    function test_C2_SelfBondedTipCannotDrainTreasury() public {
        _buildBlock(1, MUT_NONE);
        tip.payoutsTotal = 5 ether + 1; // treasury is 5 ETH
        tip.tipRoot = DreggFiTypes.spineTipRoot(tip);
        vm.prank(ASSERTER);
        vm.expectRevert(IDreggFiSpineBridge.InsufficientLiability.selector);
        bridge.assertSpineTip{value: 5 ether + 1}(tip);

        // The asserter's own bond is not backing: exactly the treasury is the most a tip may owe.
        tip.payoutsTotal = 5 ether;
        tip.tipRoot = DreggFiTypes.spineTipRoot(tip);
        vm.prank(ASSERTER);
        bridge.assertSpineTip{value: 5 ether}(tip);
        assertEq(bridge.pendingBond(), 5 ether);
    }

    // ---------------------------------------------------------------------------------------
    // H-3: challenges are bound to one asserted tip and die with it.
    // ---------------------------------------------------------------------------------------

    function test_H3_StaleChallengeCannotSlashTheNextTip() public {
        _buildBlock(1, MUT_FREE_MIDDLE_FOLD);
        bytes32 rootA = tip.tipRoot;
        _assertTip();
        _challenge(DreggFiTypes.FAULT_HEADER_FOLD, 1);
        _challenge(DreggFiTypes.FAULT_OUTBOX_APPEND, 0); // left open when tip A is cancelled

        vm.warp(block.timestamp + CHALLENGE_WINDOW + 1);
        uint256 chBefore = CHALLENGER.balance;
        bridge.slashUnansweredChallenge(1, DreggFiTypes.FAULT_HEADER_FOLD, 1);
        // Challenger: own bond + 10% of the 1.5 ETH asserter bond; treasury keeps 90%.
        assertEq(CHALLENGER.balance - chBefore, uint256(CHALLENGER_BOND) + 0.15 ether);
        assertEq(bridge.totalSlashedIn(), 1.35 ether);
        assertEq(bridge.heldChallengeBonds(), CHALLENGER_BOND);

        // Honest tip B at the same height.
        _buildBlock(1, MUT_NONE);
        _assertTip();
        assertEq(bridge.tipSeq(), 2);
        vm.warp(block.timestamp + CHALLENGE_WINDOW + 1);
        vm.expectRevert(IDreggFiSpineBridge.NoOpenChallenge.selector);
        bridge.slashUnansweredChallenge(1, DreggFiTypes.FAULT_OUTBOX_APPEND, 0);
        assertEq(bridge.pendingStatus(), 2);

        // The stale bond goes back to its challenger, once.
        chBefore = CHALLENGER.balance;
        bridge.reclaimStaleChallengeBond(1, rootA, DreggFiTypes.FAULT_OUTBOX_APPEND, 0);
        assertEq(CHALLENGER.balance - chBefore, CHALLENGER_BOND);
        vm.expectRevert(IDreggFiSpineBridge.NoOpenChallenge.selector);
        bridge.reclaimStaleChallengeBond(1, rootA, DreggFiTypes.FAULT_OUTBOX_APPEND, 0);

        bridge.finalizeSpineTip(tip);
        assertEq(bridge.finalizedHeight(), 1);
    }

    function test_H3_AnsweredFaultOnCancelledTipDoesNotShieldTheNext() public {
        _buildBlock(1, MUT_FREE_MIDDLE_FOLD);
        _assertTip();
        _challenge(DreggFiTypes.FAULT_OUTBOX_APPEND, 0);
        _answer(DreggFiTypes.FAULT_OUTBOX_APPEND, 0);
        _challenge(DreggFiTypes.FAULT_HEADER_FOLD, 1);
        _slashAndCheckCancelled(DreggFiTypes.FAULT_HEADER_FOLD, 1);

        // Same fields re-asserted: the earlier answer does not carry over to the new tip epoch.
        _assertTip();
        _challenge(DreggFiTypes.FAULT_OUTBOX_APPEND, 0);
        (address challenger,, uint128 bond, bool open) =
            bridge.challenges(bridge.challengeKey(2, tip.tipRoot, DreggFiTypes.FAULT_OUTBOX_APPEND, 0));
        assertEq(challenger, CHALLENGER);
        assertEq(bond, CHALLENGER_BOND);
        assertTrue(open);
        // A live challenge is not reclaimable as stale.
        vm.expectRevert(IDreggFiSpineBridge.ChallengeNotStale.selector);
        bridge.reclaimStaleChallengeBond(2, tip.tipRoot, DreggFiTypes.FAULT_OUTBOX_APPEND, 0);
    }
}
