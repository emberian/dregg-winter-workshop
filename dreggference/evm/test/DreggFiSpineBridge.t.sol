// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

import {DreggFiTypes, IDreggFiSpineBridge} from "../src/DreggFiTypes.sol";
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
        fillClaim = payClaim;
        fillClaim.targetChainScope = keccak256("target.scope");
        fillClaim.intentId = keccak256("xc.intent");
        fillClaim.fillKey = keccak256("xc.fillkey");
        fillClaim.recipient = SOLVER_EOA;
        fillClaim.amount = 0;
        fillClaim.payoutNonce = keccak256("xc.payout.1");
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
