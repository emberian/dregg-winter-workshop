// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

import {DreggFiTypes, IDreggFiProofVerifier, IERC20} from "./DreggFiTypes.sol";

/// @title DreggFi Layerless Spine Bridge (Optimistic-ZK `SpineTip` Settlement & Chunked Fault Court)
/// @notice Pure-Keccak optimistic bridge for settling batches of off-chain Layerless Spine microproofs
///         and cross-chain `CoReceipt` fills on EVM in one single ~48k-gas `assertSpineTip` call on the
///         happy path, backed by slashable asserter bonds and on-chain Keccak/Merkle fault refutation.
contract DreggFiSpineBridge {
    using DreggFiTypes for DreggFiTypes.SpineTipFields;
    using DreggFiTypes for DreggFiTypes.OutboxPayoutClaim;

    bytes32 private constant SENTINEL_IDLE = bytes32(uint256(1));
    uint8 private constant STATUS_IDLE = 1;
    uint8 private constant STATUS_PENDING = 2;
    uint64 private constant MAX_DEADLINE_WINDOWS = 4;

    // Immutable bridge rules pinned at deployment (zero admin keys, zero upgradeability).
    bytes32 public immutable spineId;
    bytes32 public immutable spineScope;
    IDreggFiProofVerifier public immutable proofVerifier;
    bytes32 public immutable admittedLaneVkRoot;
    uint64 public immutable challengeWindow;
    uint128 public immutable minAsserterBond;
    uint128 public immutable challengerBond;

    // Hot happy-path storage (packed so assertSpineTip writes 3 warm/nonzero slots for ~45k gas total).
    bytes32 public finalizedTipRoot;
    bytes32 public pendingTipRoot;
    /// @dev `[0..159] asserter | [160..199] challengeDeadline | [200..239] assertedAt | [240..247] openChallenges | [248..255] status`
    uint256 private pendingMeta;
    /// @dev `[0..63] finalizedHeight | [64..127] finalizedOutboxCount | [128..255] pendingBond`
    uint256 private chainMeta;

    // Secondary finalized state (untouched during happy-path assertSpineTip).
    bytes32 public finalizedOutboxRoot;
    bytes32 public finalizedNftRoot;
    bytes32 public finalizedAgentStateRoot;
    uint128 public outboxLiability;
    uint128 public totalPaidOut;
    uint128 public totalSlashedIn;

    mapping(bytes32 => bool) public finalizedOutboxRoots;
    mapping(bytes32 => bool) public outboxNullifiers;
    mapping(bytes32 => bool) public settledCrossChainIntents;
    mapping(bytes32 => bytes32) public settledIntentFillKey;
    mapping(bytes32 => uint64) public settledIntentTimestamp;
    mapping(uint64 => mapping(uint24 => bool)) public faultAnswered;

    struct Challenge {
        address challenger;
        uint48 respondDeadline;
        uint128 bond;
        bool open;
    }

    mapping(uint64 => mapping(uint24 => Challenge)) public challenges;

    error InvalidRules();
    error TipAlreadyPending();
    error NoPendingTip();
    error InvalidTipHeight();
    error InvalidPrevTipRoot();
    error InvalidTipRoot();
    error InvalidBatchCount();
    error InsufficientBond();
    error ChallengeWindowClosed();
    error ChallengeWindowOpen();
    error OpenChallengesRemain();
    error InvalidFaultKind();
    error FaultAlreadyAnswered();
    error ChallengeAlreadyOpen();
    error NoOpenChallenge();
    error RespondDeadlineExpired();
    error RespondDeadlineNotExpired();
    error InvalidFaultEvidence();
    error UnknownOutboxRoot();
    error SpineScopeMismatch();
    error OutboxNonceAlreadySpent();
    error InvalidMerkleProof();
    error InsufficientLiability();
    error TransferFailed();

    event SpineTipAsserted(
        uint64 indexed height,
        bytes32 indexed tipRoot,
        bytes32 outboxRoot,
        uint32 batchCount,
        uint128 payoutsTotal,
        address indexed asserter
    );
    event SpineTipChallenged(
        uint64 indexed height,
        uint8 faultKind,
        uint16 laneIdx,
        address indexed challenger,
        uint48 respondDeadline
    );
    event ChallengeAnswered(
        uint64 indexed height,
        uint8 faultKind,
        uint16 laneIdx,
        address indexed asserter,
        uint48 newChallengeDeadline
    );
    event SpineTipSlashed(
        uint64 indexed height,
        uint8 faultKind,
        uint16 laneIdx,
        address indexed challenger,
        uint128 finderBounty,
        uint128 vaultSlash
    );
    event SpineTipFinalized(
        uint64 indexed height,
        bytes32 indexed tipRoot,
        bytes32 indexed outboxRoot,
        uint128 payoutsTotal
    );
    event OutboxPayoutFinalized(
        bytes32 indexed payoutNonce,
        bytes32 indexed intentId,
        bytes32 indexed asset,
        address recipient,
        uint128 amount
    );

    constructor(
        bytes32 _spineId,
        bytes32 _genesisTipRoot,
        bytes32 _genesisOutboxRoot,
        bytes32 _genesisNftRoot,
        bytes32 _genesisAgentStateRoot,
        bytes32 _admittedLaneVkRoot,
        address _proofVerifier,
        uint64 _challengeWindow,
        uint128 _minAsserterBond,
        uint128 _challengerBond
    ) {
        if (
            _spineId == bytes32(0) ||
            _genesisTipRoot == bytes32(0) ||
            _admittedLaneVkRoot == bytes32(0) ||
            _proofVerifier == address(0) ||
            _challengeWindow == 0 ||
            _minAsserterBond == 0 ||
            _challengerBond == 0
        ) revert InvalidRules();

        spineId = _spineId;
        spineScope = keccak256(abi.encodePacked("DRGPOOL5/SPINE/SCOPE/v1", _spineId, _genesisTipRoot));
        proofVerifier = IDreggFiProofVerifier(_proofVerifier);
        admittedLaneVkRoot = _admittedLaneVkRoot;
        challengeWindow = _challengeWindow;
        minAsserterBond = _minAsserterBond;
        challengerBond = _challengerBond;

        finalizedTipRoot = _genesisTipRoot;
        finalizedOutboxRoot = _genesisOutboxRoot;
        finalizedNftRoot = _genesisNftRoot;
        finalizedAgentStateRoot = _genesisAgentStateRoot;
        if (_genesisOutboxRoot != bytes32(0)) {
            finalizedOutboxRoots[_genesisOutboxRoot] = true;
        }

        // Pre-seed non-zero sentinels so happy-path assertSpineTip only pays warm/dirty SSTORE (2,900 gas).
        pendingTipRoot = SENTINEL_IDLE;
        pendingMeta = (uint256(STATUS_IDLE) << 248) | uint256(uint160(address(1)));
        chainMeta = uint256(1) << 128; // finalizedHeight=0, finalizedOutboxCount=0, pendingBond sentinel=1
    }

    receive() external payable {}

    function finalizedHeight() public view returns (uint64) {
        return uint64(chainMeta);
    }

    function finalizedOutboxCount() public view returns (uint64) {
        return uint64(chainMeta >> 64);
    }

    function pendingStatus() public view returns (uint8) {
        return uint8(pendingMeta >> 248);
    }

    function pendingAsserter() public view returns (address) {
        return address(uint160(pendingMeta));
    }

    function pendingChallengeDeadline() public view returns (uint48) {
        return uint48(pendingMeta >> 160);
    }

    function pendingOpenChallenges() public view returns (uint8) {
        return uint8(pendingMeta >> 240);
    }

    function requiredTipBond(uint128 payoutsTotal) public view returns (uint128) {
        return payoutsTotal > minAsserterBond ? payoutsTotal : minAsserterBond;
    }

    /// @notice Optimistically assert the next Layerless Spine tip covering `batchCount` microproofs
    ///         (e.g. 1,000 off-chain CoReceipt fills) in ONE single ~48k-gas transaction!
    function assertSpineTip(DreggFiTypes.SpineTipFields calldata fields) external payable {
        uint256 pMeta = pendingMeta;
        if (uint8(pMeta >> 248) != STATUS_IDLE) revert TipAlreadyPending();

        uint256 cMeta = chainMeta;
        uint64 fHeight = uint64(cMeta);
        if (fields.height != fHeight + 1) revert InvalidTipHeight();
        if (fields.prevTipRoot != finalizedTipRoot) revert InvalidPrevTipRoot();
        if (fields.batchCount == 0) revert InvalidBatchCount();

        uint128 reqBond = fields.payoutsTotal > minAsserterBond ? fields.payoutsTotal : minAsserterBond;
        if (msg.value < reqBond) revert InsufficientBond();

        bytes32 computed = fields.spineTipRoot();
        if (computed != fields.tipRoot) revert InvalidTipRoot();

        uint40 nowTs = uint40(block.timestamp);
        uint40 deadline = nowTs + uint40(challengeWindow);

        pendingTipRoot = computed;
        pendingMeta =
            uint256(uint160(msg.sender)) |
            (uint256(deadline) << 160) |
            (uint256(nowTs) << 200) |
            (uint256(STATUS_PENDING) << 248);
        chainMeta = (cMeta & ((uint256(1) << 128) - 1)) | (uint256(uint128(msg.value)) << 128);

        emit SpineTipAsserted(
            fields.height,
            computed,
            fields.outboxRoot,
            fields.batchCount,
            fields.payoutsTotal,
            msg.sender
        );
    }

    /// @notice Bonded challenge against a specific fault kind & lane index of the pending tip.
    function challengeSpineTip(
        DreggFiTypes.SpineTipFields calldata fields,
        uint8 faultKind,
        uint16 laneIdx
    ) external payable {
        uint256 pMeta = pendingMeta;
        if (uint8(pMeta >> 248) != STATUS_PENDING) revert NoPendingTip();
        if (fields.tipRoot != pendingTipRoot || fields.spineTipRoot() != fields.tipRoot) revert InvalidTipRoot();
        uint40 deadline = uint40(pMeta >> 160);
        if (block.timestamp > deadline) revert ChallengeWindowClosed();
        if (msg.value < challengerBond) revert InsufficientBond();
        if (
            faultKind < DreggFiTypes.FAULT_HEADER_FOLD ||
            faultKind > DreggFiTypes.FAULT_OUTBOX_APPEND ||
            laneIdx >= fields.batchCount
        ) revert InvalidFaultKind();

        uint24 fKey = _faultKey(faultKind, laneIdx);
        if (faultAnswered[fields.height][fKey]) revert FaultAlreadyAnswered();
        Challenge storage ch = challenges[fields.height][fKey];
        if (ch.open) revert ChallengeAlreadyOpen();

        uint48 respDeadline = uint48(block.timestamp + challengeWindow);
        ch.challenger = msg.sender;
        ch.respondDeadline = respDeadline;
        ch.bond = uint128(msg.value);
        ch.open = true;

        uint8 openCount = uint8(pMeta >> 240) + 1;
        pendingMeta = (pMeta & ~(uint256(0xff) << 240)) | (uint256(openCount) << 240);

        emit SpineTipChallenged(fields.height, faultKind, laneIdx, msg.sender, respDeadline);
    }

    /// @notice Answer an open challenge on-chain with chunked Keccak/Merkle or ZK-receipt proof.
    ///         On valid refutation, the challenger's bond is awarded to the asserter and the fault
    ///         cannot be re-opened.
    function answerChallengeWithProof(
        DreggFiTypes.SpineTipFields calldata fields,
        uint8 faultKind,
        uint16 laneIdx,
        bytes calldata evidence
    ) external {
        uint256 pMeta = pendingMeta;
        if (uint8(pMeta >> 248) != STATUS_PENDING) revert NoPendingTip();
        if (fields.tipRoot != pendingTipRoot || fields.spineTipRoot() != fields.tipRoot) revert InvalidTipRoot();

        uint24 fKey = _faultKey(faultKind, laneIdx);
        Challenge storage ch = challenges[fields.height][fKey];
        if (!ch.open) revert NoOpenChallenge();
        if (block.timestamp > ch.respondDeadline) revert RespondDeadlineExpired();

        bool valid;
        if (faultKind == DreggFiTypes.FAULT_HEADER_FOLD) {
            valid = _verifyHeaderFoldEvidence(fields, laneIdx, evidence);
        } else if (faultKind == DreggFiTypes.FAULT_NFT_GAP) {
            valid = _verifyNftGapEvidence(fields, laneIdx, evidence);
        } else if (faultKind == DreggFiTypes.FAULT_OBJECT_LANE) {
            valid = _verifyObjectLaneEvidence(fields, laneIdx, evidence);
        } else if (faultKind == DreggFiTypes.FAULT_OUTBOX_APPEND) {
            valid = _verifyOutboxAppendEvidence(fields, evidence);
        } else {
            revert InvalidFaultKind();
        }
        if (!valid) revert InvalidFaultEvidence();

        uint128 chBond = ch.bond;
        ch.open = false;
        ch.bond = 0;
        faultAnswered[fields.height][fKey] = true;

        (address asserter, uint48 newDeadline) = _settleAnsweredChallenge(pMeta, chBond);
        emit ChallengeAnswered(fields.height, faultKind, laneIdx, asserter, newDeadline);
    }

    function _settleAnsweredChallenge(uint256 pMeta, uint128 chBond)
        internal
        returns (address asserter, uint48 newDeadline)
    {
        asserter = address(uint160(pMeta));
        uint40 oldDeadline = uint40(pMeta >> 160);
        uint40 assertedAt = uint40(pMeta >> 200);
        uint8 openCount = uint8(pMeta >> 240) - 1;

        uint40 cap = assertedAt + uint40(challengeWindow * MAX_DEADLINE_WINDOWS);
        uint40 reopened = uint40(block.timestamp + challengeWindow);
        uint40 bounded = reopened < cap ? reopened : cap;
        uint40 updatedDeadline = bounded > oldDeadline ? bounded : oldDeadline;

        pendingMeta =
            uint256(uint160(asserter)) |
            (uint256(updatedDeadline) << 160) |
            (uint256(assertedAt) << 200) |
            (uint256(openCount) << 240) |
            (uint256(STATUS_PENDING) << 248);

        _sendEth(asserter, chBond);
        newDeadline = uint48(updatedDeadline);
    }

    /// @notice Slash an unanswered challenge after `respondDeadline`, cancelling the fraudulent tip,
    ///         returning challenger bond + 10% finder bounty, and retaining 90% in the bridge treasury.
    function slashUnansweredChallenge(uint64 height, uint8 faultKind, uint16 laneIdx) external {
        uint256 pMeta = pendingMeta;
        if (uint8(pMeta >> 248) != STATUS_PENDING) revert NoPendingTip();
        uint256 cMeta = chainMeta;
        if (height != uint64(cMeta) + 1) revert InvalidTipHeight();

        uint24 fKey = _faultKey(faultKind, laneIdx);
        Challenge storage ch = challenges[height][fKey];
        if (!ch.open) revert NoOpenChallenge();
        if (block.timestamp <= ch.respondDeadline) revert RespondDeadlineNotExpired();

        address challenger = ch.challenger;
        uint128 chBond = ch.bond;
        uint128 asserterBond = uint128(cMeta >> 128);

        ch.open = false;
        ch.bond = 0;

        // Cancel pending tip back to IDLE sentinels.
        pendingTipRoot = SENTINEL_IDLE;
        pendingMeta = (uint256(STATUS_IDLE) << 248) | uint256(uint160(address(1)));
        chainMeta = (cMeta & ((uint256(1) << 128) - 1)) | (uint256(1) << 128);

        uint128 finderBounty = uint128((uint256(asserterBond) * DreggFiTypes.SPINE_FINDER_BPS) / DreggFiTypes.BPS_DENOM);
        uint128 vaultSlash = asserterBond - finderBounty;
        totalSlashedIn += vaultSlash;

        _sendEth(challenger, chBond + finderBounty);
        emit SpineTipSlashed(height, faultKind, laneIdx, challenger, finderBounty, vaultSlash);
    }

    /// @notice Finalize an unchallenged (or fully answered) tip after its challenge window elapses.
    function finalizeSpineTip(DreggFiTypes.SpineTipFields calldata fields) external {
        uint256 pMeta = pendingMeta;
        if (uint8(pMeta >> 248) != STATUS_PENDING) revert NoPendingTip();
        if (fields.tipRoot != pendingTipRoot || fields.spineTipRoot() != fields.tipRoot) revert InvalidTipRoot();
        if (uint8(pMeta >> 240) != 0) revert OpenChallengesRemain();
        if (block.timestamp <= uint40(pMeta >> 160)) revert ChallengeWindowOpen();

        address asserter = address(uint160(pMeta));
        uint128 asserterBond = uint128(chainMeta >> 128);

        finalizedTipRoot = fields.tipRoot;
        finalizedOutboxRoot = fields.outboxRoot;
        finalizedNftRoot = fields.nftRoot;
        finalizedAgentStateRoot = fields.agentStateRoot;
        finalizedOutboxRoots[fields.outboxRoot] = true;
        outboxLiability += fields.payoutsTotal;

        pendingTipRoot = SENTINEL_IDLE;
        pendingMeta = (uint256(STATUS_IDLE) << 248) | uint256(uint160(address(1)));
        chainMeta =
            uint256(fields.height) |
            (uint256(fields.outboxCount) << 64) |
            (uint256(1) << 128);

        _sendEth(asserter, asserterBond);
        emit SpineTipFinalized(fields.height, fields.tipRoot, fields.outboxRoot, fields.payoutsTotal);
    }

    /// @notice Verify a finalized Layerless Spine outbox leaf via Keccak Merkle proof and pay out
    ///         ETH/ERC-20 once per canonical `payoutNonce` (zero double-payout).
    function finalizeOutboxPayout(
        DreggFiTypes.OutboxPayoutClaim calldata claim,
        uint256 leafIndex,
        bytes32[] calldata merkleProof
    ) external {
        _verifyAndConsumeOutboxLeaf(claim, leafIndex, merkleProof);

        if (claim.amount > 0) {
            if (outboxLiability < claim.amount) revert InsufficientLiability();
            outboxLiability -= claim.amount;
            totalPaidOut += claim.amount;
            if (claim.asset == DreggFiTypes.NATIVE_ASSET) {
                _sendEth(claim.recipient, claim.amount);
            } else {
                _safeErc20Transfer(DreggFiTypes.tokenFromAsset(claim.asset), claim.recipient, claim.amount);
            }
        }

        emit OutboxPayoutFinalized(claim.payoutNonce, claim.intentId, claim.asset, claim.recipient, claim.amount);
    }

    /// @notice Called by `DreggFiVault` when releasing an origin-chain cross-chain escrow via a
    ///         finalized Layerless Spine outbox proof (no duplicate payout from the bridge balance).
    function consumeCrossChainFillProof(
        DreggFiTypes.OutboxPayoutClaim calldata claim,
        uint256 leafIndex,
        bytes32[] calldata merkleProof
    ) external {
        _verifyAndConsumeOutboxLeaf(claim, leafIndex, merkleProof);
        emit OutboxPayoutFinalized(claim.payoutNonce, claim.intentId, claim.asset, claim.recipient, claim.amount);
    }

    function _verifyAndConsumeOutboxLeaf(
        DreggFiTypes.OutboxPayoutClaim calldata claim,
        uint256 leafIndex,
        bytes32[] calldata merkleProof
    ) internal {
        if (!finalizedOutboxRoots[claim.outboxRoot]) revert UnknownOutboxRoot();
        if (claim.spineScope != spineScope) revert SpineScopeMismatch();
        if (outboxNullifiers[claim.payoutNonce]) revert OutboxNonceAlreadySpent();

        bytes32 leaf = claim.outboxLeafHash();
        if (!DreggFiTypes.verifyBinaryMerkle(leaf, leafIndex, merkleProof, claim.outboxRoot, false, false)) {
            revert InvalidMerkleProof();
        }

        outboxNullifiers[claim.payoutNonce] = true;
        if (claim.intentId != bytes32(0)) {
            settledCrossChainIntents[claim.intentId] = true;
            settledIntentFillKey[claim.intentId] = claim.fillKey;
            settledIntentTimestamp[claim.intentId] = claim.fillTimestamp;
        }
    }

    function _verifyHeaderFoldEvidence(
        DreggFiTypes.SpineTipFields calldata fields,
        uint16 laneIdx,
        bytes calldata evidence
    ) internal pure returns (bool) {
        (bytes32 prevFold, bytes32 laneLeaf, bytes32[] memory laneProof, bytes32 postFold) =
            abi.decode(evidence, (bytes32, bytes32, bytes32[], bytes32));
        if (!DreggFiTypes.verifyBinaryMerkle(laneLeaf, laneIdx, laneProof, fields.laneVkCommitment, false, false)) {
            return false;
        }
        if (laneIdx == 0 && prevFold != fields.prevTipRoot) return false;
        if (DreggFiTypes.headerFoldStep(prevFold, laneLeaf) != postFold) return false;
        if (uint32(laneIdx) + 1 == fields.batchCount && postFold != fields.receiptsCommitment) return false;
        return true;
    }

    function _verifyNftGapEvidence(
        DreggFiTypes.SpineTipFields calldata fields,
        uint16 laneIdx,
        bytes calldata evidence
    ) internal view returns (bool) {
        (
            bytes32 lo,
            bytes32 hi,
            bytes32 nf,
            uint64 gapIdx,
            uint64 prevNextFree,
            bytes32[] memory gapProof,
            bytes32[] memory appendProof,
            bytes32 prevNftRoot,
            bytes32 postNftRoot
        ) = abi.decode(
            evidence,
            (bytes32, bytes32, bytes32, uint64, uint64, bytes32[], bytes32[], bytes32, bytes32)
        );
        if (!(uint256(lo) < uint256(nf) && uint256(nf) < uint256(hi))) return false;
        if (laneIdx == 0 && DreggFiTypes.nftStateDigest(prevNftRoot, prevNextFree) != finalizedNftRoot) return false;
        if (!DreggFiTypes.verifyBinaryMerkle(DreggFiTypes.nftLeafHash(lo, hi), gapIdx, gapProof, prevNftRoot, true, false)) {
            return false;
        }
        bytes32 midRoot = _computeBinaryRoot(DreggFiTypes.nftLeafHash(lo, nf), gapIdx, gapProof, true);
        if (
            !DreggFiTypes.verifyBinaryMerkle(
                DreggFiTypes.nftLeafHash(bytes32(0), bytes32(0)),
                prevNextFree,
                appendProof,
                midRoot,
                true,
                false
            )
        ) {
            return false;
        }
        bytes32 computedPost = _computeBinaryRoot(DreggFiTypes.nftLeafHash(nf, hi), prevNextFree, appendProof, true);
        if (computedPost != postNftRoot) return false;
        if (
            uint32(laneIdx) + 1 == fields.batchCount &&
            DreggFiTypes.nftStateDigest(postNftRoot, prevNextFree + 1) != fields.nftRoot
        ) {
            return false;
        }
        return true;
    }

    struct ObjectLaneEvidence {
        bytes32 vkDigest;
        bytes32 nullifier;
        bytes32 postNftState;
        bytes32 prevAgentState;
        bytes32 postAgentState;
        bytes32 payoutCommit;
        bytes32 postOutboxState;
        uint128 payoutAmount;
        bytes32[] laneProof;
        uint8 vkIdx;
        bytes32[] admittedVkProof;
        bytes32 statementsRoot;
        bytes zkProof;
    }

    function _verifyObjectLaneEvidence(
        DreggFiTypes.SpineTipFields calldata fields,
        uint16 laneIdx,
        bytes calldata evidence
    ) internal view returns (bool) {
        ObjectLaneEvidence memory ev = abi.decode(evidence, (ObjectLaneEvidence));
        bytes32 leaf = DreggFiTypes.laneLeafHash(
            ev.vkDigest,
            ev.nullifier,
            ev.postNftState,
            ev.prevAgentState,
            ev.postAgentState,
            ev.payoutCommit,
            ev.postOutboxState,
            ev.payoutAmount
        );
        if (!DreggFiTypes.verifyBinaryMerkle(leaf, laneIdx, ev.laneProof, fields.laneVkCommitment, false, false)) {
            return false;
        }
        if (
            !DreggFiTypes.verifyBinaryMerkle(
                DreggFiTypes.admittedVkLeaf(ev.vkDigest),
                ev.vkIdx,
                ev.admittedVkProof,
                admittedLaneVkRoot,
                false,
                true
            )
        ) {
            return false;
        }
        return proofVerifier.verifyReceipt(ev.vkDigest, ev.statementsRoot, ev.zkProof);
    }

    function _verifyOutboxAppendEvidence(
        DreggFiTypes.SpineTipFields calldata fields,
        bytes calldata evidence
    ) internal pure returns (bool) {
        (bytes32 prevOutboxRoot, uint64 prevCount, bytes32 outboxLeaf, bytes32[] memory slotProof) =
            abi.decode(evidence, (bytes32, uint64, bytes32, bytes32[]));
        if (!DreggFiTypes.verifyBinaryMerkle(bytes32(0), prevCount, slotProof, prevOutboxRoot, false, false)) {
            return false;
        }
        bytes32 postRoot = _computeBinaryRoot(outboxLeaf, prevCount, slotProof, false);
        return postRoot == fields.outboxRoot && prevCount + 1 == fields.outboxCount;
    }

    function _computeBinaryRoot(
        bytes32 leaf,
        uint256 index,
        bytes32[] memory proof,
        bool isNft
    ) internal pure returns (bytes32 cur) {
        cur = leaf;
        uint256 idx = index;
        uint256 len = proof.length;
        for (uint256 i = 0; i < len; ) {
            bytes32 left = (idx & 1) == 0 ? cur : proof[i];
            bytes32 right = (idx & 1) == 0 ? proof[i] : cur;
            cur = isNft ? DreggFiTypes.nftNodeHash(left, right) : DreggFiTypes.merkleNodeHash(left, right);
            idx >>= 1;
            unchecked { ++i; }
        }
    }

    function _faultKey(uint8 faultKind, uint16 laneIdx) internal pure returns (uint24) {
        return (uint24(faultKind) << 16) | uint24(laneIdx);
    }

    function _sendEth(address to, uint256 amount) internal {
        (bool ok, ) = to.call{value: amount}("");
        if (!ok) revert TransferFailed();
    }

    function _safeErc20Transfer(address token, address to, uint256 amount) internal {
        (bool ok, bytes memory ret) = token.call(abi.encodeWithSelector(IERC20.transfer.selector, to, amount));
        if (!ok || (ret.length != 0 && !abi.decode(ret, (bool)))) revert TransferFailed();
    }
}
