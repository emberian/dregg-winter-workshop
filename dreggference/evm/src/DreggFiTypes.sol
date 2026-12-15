// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

/// @title Minimal ERC-20 interface for DreggFi EVM Vault custody & solver swaps.
interface IERC20 {
    function balanceOf(address account) external view returns (uint256);
    function transfer(address to, uint256 value) external returns (bool);
    function transferFrom(address from, address to, uint256 value) external returns (bool);
    function approve(address spender, uint256 value) external returns (bool);
}

/// @title Post-quantum receipt verifier interface (pure Keccak, zero elliptic curves, zero pairings).
interface IDreggFiProofVerifier {
    function verifyReceipt(
        bytes32 vkDigest,
        bytes32 statementsRoot,
        bytes calldata proof
    ) external view returns (bool);
}

/// @title Zero-capital atomic flash-fill solver callback interface.
interface IDreggFiFlashSolver {
    function onDreggFiFlashFill(
        bytes32 lockKey,
        bytes32 sellAsset,
        uint128 soldAmount,
        bytes32 buyAsset,
        uint128 minBuyRequired,
        bytes calldata solverData
    ) external payable;
}

/// @title ABI of the Lean-emitted `KeccakReceiptVerifier` (`Dreggference.Evm.KeccakReceiptVerifier`).
/// @notice Keccak-256 Merkle inclusion of `(vkDigest, statementsRoot)` under a registrar-admitted
///         batch root. The registrar is a trusted classical key (`REVIEW_08` H-7).
///         Proof format: `abi.encode(bytes32 batchRoot, uint256 leafIndex, bytes32[] siblings)`.
interface IKeccakReceiptVerifier is IDreggFiProofVerifier {
    error UnauthorizedRegistrar();
    error ZeroBatchRoot();
    error InvalidConfig();

    event BatchRootRegistered(bytes32 indexed batchRoot);

    function initialize(address registrar) external;
    function registerBatchRoot(bytes32 batchRoot) external;
    function registeredBatchRoots(bytes32 batchRoot) external view returns (bool);
    function receiptLeaf(bytes32 vkDigest, bytes32 statementsRoot) external view returns (bytes32);
    function receiptNode(bytes32 left, bytes32 right) external view returns (bytes32);
    function registrar() external view returns (address);
}

/// @title ABI of the Lean-emitted `PikkuFoldVerifier` (`Dreggference.Evm.PikkuFoldVerifier`).
/// @notice Zero-registrar, zero-EC, zero-Groth16 `Standard128` (`>= 128.2b` quantum Core-SVP)
///         `PikkuFoldKeccak` (`PKFK`) single-tx EVM verifier exploiting 4-lane SWAR `ADD`/`SUB`
///         packing + native `MULMOD` + native `KECCAK256`.
interface IPikkuFoldVerifier is IDreggFiProofVerifier {
    function verifyPikkuFold(
        bytes32 vkDigest,
        bytes32 statementsRoot,
        bytes calldata proof
    ) external view returns (bool);

    function pkfkVkDigest(bytes32 crsSeed, uint8 projMode, uint8 vRings) external pure returns (bytes32);
    function swarAdd4(uint256 a, uint256 b) external pure returns (uint256);
    function swarSub4(uint256 a, uint256 b) external pure returns (uint256);
}

/// @title Shared DreggFi EVM <-> Solana <-> Layerless Spine <-> pqtlsn data structures & pure-Keccak codecs.
library DreggFiTypes {
    /// @notice Native ETH asset sentinel (mirrors Solana `NATIVE_SOL_MINT = [0u8; 32]`).
    bytes32 internal constant NATIVE_ASSET = bytes32(0);

    /// @notice 4-ary shielded note tree depth (`4^16 = 2^32` notes).
    uint8 internal constant QUAD_DEPTH = 16;

    /// @notice Basis-point denominator (`10_000`) and slash finder bounty (`10%`, matching `SPINE_FINDER_BPS`).
    uint16 internal constant BPS_DENOM = 10_000;
    uint16 internal constant SPINE_FINDER_BPS = 1_000;

    /// @notice Fault codes matching `dreggference_wire::spine_vault::FaultKind`.
    uint8 internal constant FAULT_HEADER_FOLD = 1;
    uint8 internal constant FAULT_NFT_GAP = 2;
    uint8 internal constant FAULT_OBJECT_LANE = 3;
    uint8 internal constant FAULT_OUTBOX_APPEND = 4;

    struct LocalCoReceiptTerms {
        bytes32 sellAsset;
        bytes32 buyAsset;
        uint128 totalSell;
        uint128 startMinBuy;
        uint128 endMinBuy;
        uint64 auctionStart;
        uint64 auctionEnd;
        uint64 expiryTimestamp;
        uint128 minLot;
        bytes32 receivePrecommit;
        bytes32 ownerRoot;
        bytes32 busPortCommit;
        bytes32 nonce;
    }

    struct CrossChainCoReceiptTerms {
        bytes32 originChainScope;
        bytes32 targetChainScope;
        bytes32 originNullifier;
        bytes32 sellAsset;
        uint128 sellAmount;
        bytes32 buyAsset;
        uint128 minBuyAmount;
        bytes32 receivePrecommit;
        bytes32 ownerRoot;
        bytes32 targetProceedsCm;
        uint64 expiryTimestamp;
        bytes32 drglinkBusCommitLo;
        bytes16 drglinkBusCommitHi;
        bytes32 nonce;
    }

    struct SpineTipFields {
        uint64 height;
        bytes32 prevTipRoot;
        bytes32 tipRoot;
        bytes32 outboxRoot;
        bytes32 nftRoot;
        bytes32 receiptsCommitment;
        bytes32 laneVkCommitment;
        bytes32 prevAgentStateRoot;
        bytes32 agentStateRoot;
        uint128 payoutsTotal;
        uint64 outboxCount;
        uint32 batchCount;
    }

    struct OutboxPayoutClaim {
        bytes32 outboxRoot;
        bytes32 spineScope;
        bytes32 targetChainScope;
        bytes32 intentId;
        bytes32 fillKey;
        bytes32 asset;
        address recipient;
        uint128 amount;
        bytes32 payoutNonce;
        uint64 fillTimestamp;
        bytes32 drglinkBusCommitLo;
        bytes16 drglinkBusCommitHi;
    }

    /// @notice Spine lane leaf preimage (`DRGSPT05/EVM/LANE/v1`). Each lane commits to its own
    ///         prev and post state, so adjacent lanes chain. Derived post state:
    ///         `postFold = headerFoldStep(prevFold, laneLeaf)`,
    ///         `postOutboxCount = prevOutboxCount + (payoutCommit != 0 ? 1 : 0)`,
    ///         `postPaidTotal = prevPaidTotal + payoutAmount`.
    struct LaneRecord {
        bytes32 vkDigest;
        bytes32 nullifier;
        bytes32 prevFold;
        bytes32 prevNftState;
        bytes32 postNftState;
        bytes32 prevAgentState;
        bytes32 postAgentState;
        bytes32 prevOutboxRoot;
        uint64 prevOutboxCount;
        bytes32 postOutboxRoot;
        bytes32 payoutCommit;
        uint128 payoutAmount;
        uint128 prevPaidTotal;
    }

    error InvalidTerms();
    error OrderExpired();
    error InvalidFillAmount();

    function assetFromToken(address token) internal pure returns (bytes32) {
        return bytes32(uint256(uint160(token)));
    }

    function tokenFromAsset(bytes32 asset) internal pure returns (address) {
        return address(uint160(uint256(asset)));
    }

    /// @notice Domain-separated EVM `poolScope`:
    ///         `keccak256("DRGPOOL5/EVM/SCOPE/v1" || chainId_be8 || vaultAddr_20 || poolId_32)`.
    function evmPoolScope(uint64 chainId, address vaultAddr, bytes32 poolId) internal pure returns (bytes32) {
        return keccak256(abi.encodePacked("DRGPOOL5/EVM/SCOPE/v1", chainId, vaultAddr, poolId));
    }

    /// @notice Pure-Keccak `DRGPOOL5`-compatible note commitment (`143 B` exact):
    ///         `keccak256("DRGPN5K" || asset || amount_be16 || ownerRoot || appTag || salt_24)`.
    function noteCommitment(
        bytes32 asset,
        uint128 amount,
        bytes32 ownerRoot,
        bytes32 appTag,
        bytes24 salt
    ) internal pure returns (bytes32) {
        return keccak256(abi.encodePacked("DRGPN5K", asset, amount, ownerRoot, appTag, salt));
    }

    /// @notice Pure-Keccak 4-ary Merkle node hash (`135 B` exact):
    ///         `keccak256("DRGQN5K" || c0 || c1 || c2 || c3)`.
    function quadNodeHash(
        bytes32 c0,
        bytes32 c1,
        bytes32 c2,
        bytes32 c3
    ) internal pure returns (bytes32) {
        return keccak256(abi.encodePacked("DRGQN5K", c0, c1, c2, c3));
    }

    /// @notice Deployment-bound nullifier:
    ///         `keccak256("DRGNF5K" || skOrFillKey || cm || leafIndex_be8 || poolScope)`.
    function noteNullifier(
        bytes32 skOrFillKey,
        bytes32 cm,
        uint64 leafIndex,
        bytes32 poolScope
    ) internal pure returns (bytes32) {
        return keccak256(abi.encodePacked("DRGNF5K", skOrFillKey, cm, leafIndex, poolScope));
    }

    /// @notice B1-hardened deterministic 24-byte proceeds note salt derived from
    ///         `(fillTag, nullifier, poolScope)` so solvers cannot grief or malleate proceeds salts.
    function deriveProceedsSalt(
        bytes32 fillTag,
        bytes32 nf,
        bytes32 poolScope
    ) internal pure returns (bytes24) {
        return bytes24(keccak256(abi.encodePacked("DRGCOREC/EVM/PSALT/v1", fillTag, nf, poolScope)));
    }

    /// @notice Deterministic 24-byte remainder note salt for rolling partial fills.
    function deriveRemainderSalt(
        bytes32 nf,
        uint128 remAfter,
        bytes32 poolScope
    ) internal pure returns (bytes24) {
        return bytes24(keccak256(abi.encodePacked("DRGCOREC/EVM/RSALT/v1", nf, remAfter, poolScope)));
    }

    function localCoReceiptAppTag(LocalCoReceiptTerms memory t) internal pure returns (bytes32) {
        return keccak256(
            abi.encodePacked(
                "DRGCOREC/EVM/TERMS/v1",
                t.sellAsset,
                t.buyAsset,
                t.totalSell,
                t.startMinBuy,
                t.endMinBuy,
                t.auctionStart,
                t.auctionEnd,
                t.expiryTimestamp,
                t.minLot,
                t.receivePrecommit,
                t.ownerRoot,
                t.busPortCommit,
                t.nonce
            )
        );
    }

    function crossChainIntentId(CrossChainCoReceiptTerms memory t) internal pure returns (bytes32) {
        return keccak256(
            abi.encodePacked(
                "DRGXC/TERMS/v1",
                t.originChainScope,
                t.targetChainScope,
                t.originNullifier,
                t.sellAsset,
                t.sellAmount,
                t.buyAsset,
                t.minBuyAmount,
                t.receivePrecommit,
                t.ownerRoot,
                t.targetProceedsCm,
                t.expiryTimestamp,
                t.drglinkBusCommitLo,
                t.drglinkBusCommitHi,
                t.nonce
            )
        );
    }

    function crossChainFillKey(bytes32 intentId, bytes32 targetChainScope) internal pure returns (bytes32) {
        return keccak256(abi.encodePacked("DRGXC/FILLKEY/v1", intentId, targetChainScope));
    }

    function spineTipRoot(SpineTipFields memory f) internal pure returns (bytes32) {
        return keccak256(
            abi.encodePacked(
                "DRGSPT04/EVM/TIP/v1",
                f.height,
                f.prevTipRoot,
                f.outboxRoot,
                f.nftRoot,
                f.receiptsCommitment,
                f.laneVkCommitment,
                f.prevAgentStateRoot,
                f.agentStateRoot,
                f.payoutsTotal,
                f.outboxCount,
                f.batchCount
            )
        );
    }

    function outboxLeafHash(OutboxPayoutClaim memory c) internal pure returns (bytes32) {
        return keccak256(
            abi.encodePacked(
                "DRGSPV02/EVM/OUTBOX/v1",
                c.spineScope,
                c.targetChainScope,
                c.intentId,
                c.fillKey,
                c.asset,
                c.recipient,
                c.amount,
                c.payoutNonce,
                c.fillTimestamp,
                c.drglinkBusCommitLo,
                c.drglinkBusCommitHi
            )
        );
    }

    function merkleNodeHash(bytes32 left, bytes32 right) internal pure returns (bytes32) {
        return keccak256(abi.encodePacked("DRGSPV02/EVM/NODE/v1", left, right));
    }

    function nftLeafHash(bytes32 lo, bytes32 hi) internal pure returns (bytes32) {
        return keccak256(abi.encodePacked("DRGSPNFT/LEAF/v1", lo, hi));
    }

    function nftNodeHash(bytes32 left, bytes32 right) internal pure returns (bytes32) {
        return keccak256(abi.encodePacked("DRGSPNFT/NODE/v1", left, right));
    }

    function nftStateDigest(bytes32 root, uint64 nextFree) internal pure returns (bytes32) {
        return keccak256(abi.encodePacked("DRGSPNFT/STATE/v1", root, nextFree));
    }

    function headerFoldStep(bytes32 prevFold, bytes32 laneLeaf) internal pure returns (bytes32) {
        return keccak256(abi.encodePacked("DRGSPT01/FOLD/v1", prevFold, laneLeaf));
    }

    function laneLeafHash(LaneRecord memory r) internal pure returns (bytes32) {
        return keccak256(
            abi.encodePacked(
                "DRGSPT05/EVM/LANE/v1",
                r.vkDigest,
                r.nullifier,
                r.prevFold,
                r.prevNftState,
                r.postNftState,
                r.prevAgentState,
                r.postAgentState,
                r.prevOutboxRoot,
                r.prevOutboxCount,
                r.postOutboxRoot,
                r.payoutCommit,
                r.payoutAmount,
                r.prevPaidTotal
            )
        );
    }

    /// @notice Statements root a lane's receipt must attest; derived from the lane leaf on-chain.
    function laneStatementsRoot(bytes32 spineScope, bytes32 laneLeaf) internal pure returns (bytes32) {
        return keccak256(abi.encodePacked("DRGSPT05/EVM/LSTMT/v1", spineScope, laneLeaf));
    }

    /// @notice Deterministic statements root for upfront `settleSpineTipVerified`.
    function spineTipValidityStatementsRoot(
        bytes32 spineScope,
        SpineTipFields memory f,
        uint64 sourceDomainId
    ) internal pure returns (bytes32) {
        return keccak256(
            abi.encodePacked(
                "DRGSPT05/EVM/VALIDITY/v1",
                spineScope,
                f.height,
                f.prevTipRoot,
                f.tipRoot,
                f.outboxRoot,
                f.nftRoot,
                f.receiptsCommitment,
                f.laneVkCommitment,
                f.prevAgentStateRoot,
                f.agentStateRoot,
                f.payoutsTotal,
                f.outboxCount,
                f.batchCount,
                sourceDomainId
            )
        );
    }

    /// @notice Challenge key scoped to one asserted tip: `(tipSeq, tipRoot, faultKind, laneIdx)`.
    function challengeKey(uint64 tipSeq, bytes32 tipRoot, uint8 faultKind, uint16 laneIdx)
        internal
        pure
        returns (bytes32)
    {
        return keccak256(
            abi.encodePacked(
                "DRGSPC05/EVM/KEY/v1", uint256(tipSeq), tipRoot, uint256(faultKind), uint256(laneIdx)
            )
        );
    }

    function admittedVkLeaf(bytes32 vkDigest) internal pure returns (bytes32) {
        return keccak256(abi.encodePacked("DRGSPV02/ADMIT/LEAF/v1", vkDigest));
    }

    function admittedVkNode(bytes32 left, bytes32 right) internal pure returns (bytes32) {
        return keccak256(abi.encodePacked("DRGSPV02/ADMIT/NODE/v1", left, right));
    }

    /// @notice Exact integer ceiling Dutch-auction floor matching `ShieldedCoReceiptTerms::min_buy_for_fill`.
    function minBuyForFill(
        LocalCoReceiptTerms memory t,
        uint128 sold,
        uint64 nowTs
    ) internal pure returns (uint128) {
        if (
            t.sellAsset == t.buyAsset ||
            t.totalSell == 0 ||
            t.endMinBuy == 0 ||
            t.startMinBuy < t.endMinBuy ||
            t.minLot == 0 ||
            t.minLot > t.totalSell ||
            t.auctionStart > t.auctionEnd ||
            t.auctionEnd > t.expiryTimestamp ||
            t.receivePrecommit == bytes32(0) ||
            t.ownerRoot == bytes32(0) ||
            t.nonce == bytes32(0)
        ) revert InvalidTerms();
        if (nowTs > t.expiryTimestamp) revert OrderExpired();
        if (sold == 0 || sold > t.totalSell) revert InvalidFillAmount();

        uint256 fullFloor;
        if (nowTs <= t.auctionStart || t.auctionStart == t.auctionEnd) {
            fullFloor = uint256(t.startMinBuy);
        } else if (nowTs >= t.auctionEnd) {
            fullFloor = uint256(t.endMinBuy);
        } else {
            uint256 elapsed = uint256(nowTs - t.auctionStart);
            uint256 span = uint256(t.auctionEnd - t.auctionStart);
            uint256 drop = uint256(t.startMinBuy - t.endMinBuy);
            fullFloor = uint256(t.startMinBuy) - (drop * elapsed) / span;
        }
        uint256 total = uint256(t.totalSell);
        uint256 ceilBuy = (uint256(sold) * fullFloor + (total - 1)) / total;
        if (ceilBuy > type(uint128).max) revert InvalidFillAmount();
        return uint128(ceilBuy);
    }

    function verifyBinaryMerkle(
        bytes32 leaf,
        uint256 index,
        bytes32[] memory proof,
        bytes32 expectedRoot,
        bool isNft,
        bool isAdmit
    ) internal pure returns (bool) {
        bytes32 cur = leaf;
        uint256 idx = index;
        uint256 len = proof.length;
        for (uint256 i = 0; i < len; ) {
            bytes32 left = (idx & 1) == 0 ? cur : proof[i];
            bytes32 right = (idx & 1) == 0 ? proof[i] : cur;
            if (isNft) {
                cur = nftNodeHash(left, right);
            } else if (isAdmit) {
                cur = admittedVkNode(left, right);
            } else {
                cur = merkleNodeHash(left, right);
            }
            idx >>= 1;
            unchecked { ++i; }
        }
        return cur == expectedRoot;
    }
}

/// @title ABI of the Lean-emitted `DreggFiVault` (`Dreggference.Evm.DreggFiVault`).
/// @notice Deployed bytes are `artifacts/DreggFiVault.bin`; no Solidity source produces them.
interface IDreggFiVault {
    struct SpendParams {
        bytes32 poolRoot;
        bytes32 nf0;
        bytes32 nf1;
        bytes32[3] cmOut;
        bytes32 pubAsset;
        uint128 pubOut;
        address recipient;
        bytes32 memoHash;
    }

    struct FlashFillParams {
        bytes32 poolRoot;
        bytes32 nullifier;
        DreggFiTypes.LocalCoReceiptTerms terms;
        uint128 remSellBefore;
        uint128 soldAmount;
        bytes32 orderOwnerRoot;
        bytes32 fillTag;
    }

    error InvalidConfig();
    error TransferFailed();
    error ZeroAmount();
    error InvalidTerms();
    error OrderExpired();
    error InvalidFillAmount();
    error BelowMinLot();
    error PoolFull();
    error UnknownRoot();
    error ZeroNullifier();
    error DuplicateNullifier();
    error NullifierAlreadySpent();
    error InvalidProof();
    error InsufficientVaultLiability();
    error FlashLockAlreadyOpen();
    error FlashLockNotOpen();
    error UnauthorizedSolver();
    error UnsettledFlashFill();
    error ShortfallBuyDelivered(uint128 delivered, uint128 required);
    error ScopeMismatch();
    error IntentAlreadyExists();
    error IntentAlreadyFilled();
    error ProceedsCommitmentMismatch();
    error IntentNotOpen();
    error IntentNotYetExpired();
    error InvalidCrossChainClaim();
    error UnauthorizedReclaim();
    error RefundNotRequested();
    error RefundChallengeWindowOpen();

    function initialize(
        bytes32 poolId,
        address proofVerifier,
        address spineBridge,
        bytes32 spendVkDigest,
        bytes32 coreceiptFillVkDigest,
        uint64 finalityGracePeriod
    ) external;

    /// @notice A note entered the tree at `leafIndex`. The root is not recomputed until `commitRoot()`.
    event NoteInserted(uint32 indexed leafIndex, bytes32 indexed cm);
    /// @notice `commitRoot()` folded the first `leafCount` leaves into `root`, known since `timestamp`.
    event SpendMemo(bytes32 indexed nf0, bytes32 memoHash);
    event RootCommitted(uint64 indexed leafCount, bytes32 indexed root, uint64 timestamp);
    event ShieldedDeposit(bytes32 indexed asset, uint128 amount, uint32 indexed leafIndex, bytes32 indexed cm);

    function depositEth(bytes32 ownerRoot, bytes32 appTag, bytes24 salt)
        external
        payable
        returns (uint32 leafIndex, bytes32 cm);
    /// @notice Fold every leaf inserted since the last commit into a new known root (permissionless).
    function commitRoot() external returns (bytes32 root);
    function depositErc20(address token, uint128 amount, bytes32 ownerRoot, bytes32 appTag, bytes24 salt)
        external
        returns (uint32 leafIndex, bytes32 cm);
    /// @notice Publish a snapshot covering this deposit and all prior pending leaves in the same call.
    function depositEthAndCommit(bytes32 ownerRoot, bytes32 appTag, bytes24 salt)
        external
        payable
        returns (uint32 leafIndex, bytes32 cm, bytes32 root);
    /// @notice Pull the exact approved amount and publish the resulting snapshot atomically.
    function depositErc20AndCommit(address token, uint128 amount, bytes32 ownerRoot, bytes32 appTag, bytes24 salt)
        external
        returns (uint32 leafIndex, bytes32 cm, bytes32 root);
    function spendPrivate(SpendParams calldata p, bytes calldata proof) external;
    function flashBeginCoReceiptFill(
        FlashFillParams calldata p,
        bytes calldata proof,
        address solver,
        bytes calldata solverData
    ) external returns (bytes32 lockKey);
    function flashSettleCoReceiptFill(bytes32 lockKey, uint128 buyDelivered)
        external
        payable
        returns (bytes32 proceedsCm, bytes32 remainderCm);
    function escrowCrossChainIntent(DreggFiTypes.CrossChainCoReceiptTerms calldata terms)
        external
        payable
        returns (bytes32 intentId);
    function fillCrossChainIntentOnTarget(
        DreggFiTypes.CrossChainCoReceiptTerms calldata terms,
        uint128 buyDelivered,
        address solverOriginRecipient
    ) external payable returns (bytes32 intentId, bytes32 fillKey, bytes32 proceedsCm);
    function fillSolanaIntentOnTarget(
        DreggFiTypes.CrossChainCoReceiptTerms calldata terms,
        uint128 buyDelivered,
        bytes32 solverSolanaAccount
    ) external payable returns (bytes32 intentId, bytes32 fillKey, bytes32 proceedsCm);
    function settleOriginEscrowViaSpine(
        DreggFiTypes.CrossChainCoReceiptTerms calldata terms,
        DreggFiTypes.OutboxPayoutClaim calldata claim,
        uint256 leafIndex,
        bytes32[] calldata merkleProof
    ) external;
    function requestOriginRefund(
        DreggFiTypes.CrossChainCoReceiptTerms calldata terms,
        bytes calldata ownerProof
    ) external;
    function finalizeOriginRefund(DreggFiTypes.CrossChainCoReceiptTerms calldata terms) external;
    function reclaimExpiredCrossChainIntent(
        DreggFiTypes.CrossChainCoReceiptTerms calldata terms,
        bytes calldata ownerProof
    ) external;
    function refundDeadlines(bytes32 intentId) external view returns (uint64);

    function spendStatementsRoot(SpendParams calldata p) external view returns (bytes32);
    function flashFillStatementsRoot(FlashFillParams calldata p, uint128 minBuyRequired, address solver)
        external
        view
        returns (bytes32);

    function MAX_LEAVES() external view returns (uint256);
    function poolId() external view returns (bytes32);
    function poolScope() external view returns (bytes32);
    function proofVerifier() external view returns (address);
    function spineBridge() external view returns (address);
    function spendVkDigest() external view returns (bytes32);
    function coreceiptFillVkDigest() external view returns (bytes32);
    function finalityGracePeriod() external view returns (uint64);
    function nextLeafIndex() external view returns (uint64);
    /// @notice Leaves folded into `currentRoot()`; below `nextLeafIndex()` until `commitRoot()`.
    function committedLeafCount() external view returns (uint64);
    function currentRoot() external view returns (bytes32);
    function zeroHashes(uint256 level) external view returns (bytes32);
    function knownRoots(bytes32 root) external view returns (bool);
    /// @notice When `root` was first committed (`0` for a root never committed).
    function rootTimestamp(bytes32 root) external view returns (uint64);
    function nullifiers(bytes32 nf) external view returns (bool);
    function vaultLiability(bytes32 asset) external view returns (uint128);
    function targetChainFilled(bytes32 fillKey) external view returns (bool);
    /// @dev EIP-1153 transient: non-zero only inside the `flashBeginCoReceiptFill` transaction.
    function activeLocks(bytes32 lockKey)
        external
        view
        returns (
            address solver,
            bytes32 nullifier,
            bytes32 sellAsset,
            bytes32 buyAsset,
            uint128 remAfter,
            uint128 minBuyRequired,
            bytes32 receivePrecommit,
            bytes32 orderOwnerRoot,
            bytes32 termsHash,
            bytes32 fillTag,
            bytes32 busPortCommit,
            bool open
        );
    /// @dev `status`: 0 none, 1 open, 2 settled to solver, 3 refunded to maker.
    function crossChainEscrows(bytes32 intentId)
        external
        view
        returns (
            address maker,
            bytes32 sellAsset,
            uint128 sellAmount,
            uint64 expiryTimestamp,
            bytes32 targetChainScope,
            bytes32 fillKey,
            bytes32 ownerRoot,
            bytes32 drglinkBusCommitLo,
            bytes16 drglinkBusCommitHi,
            uint8 status
        );
}

/// @title ABI of the Lean-emitted `DreggFiSpineBridge` (`Dreggference.Evm.DreggFiSpineBridge`).
/// @notice Deployed bytes are `artifacts/DreggFiSpineBridge.bin`. Plain ETH sent with empty
///         calldata is accepted as treasury. Fault-answer evidence (`abi.encode`):
///         1 `(LaneRecord cur, bytes32[] curProof, LaneRecord prev, bytes32[] prevProof)`;
///         2 `(LaneRecord cur, bytes32[] curProof, bytes32 lo, bytes32 hi, uint64 gapIdx,
///            uint64 prevNextFree, bytes32 prevNftTree, bytes32 postNftTree, bytes32[] gapProof,
///            bytes32[] appendProof)`;
///         3 `(LaneRecord cur, bytes32[] curProof, uint8 vkIdx, bytes32[] admittedVkProof, bytes zkProof)`;
///         4 `(LaneRecord cur, bytes32[] curProof, OutboxPayoutClaim leaf, bytes32[] slotProof)`.
interface IDreggFiSpineBridge {
    error InvalidRules();
    error InvalidTerms();
    error TransferFailed();
    error TipAlreadyPending();
    error NoPendingTip();
    error InvalidTipHeight();
    error InvalidPrevTipRoot();
    error InvalidTipRoot();
    error InvalidBatchCount();
    error InsufficientBond();
    error InsufficientLiability();
    error ChallengeWindowClosed();
    error ChallengeWindowOpen();
    error InvalidFaultKind();
    error FaultAlreadyAnswered();
    error ChallengeAlreadyOpen();
    error NoOpenChallenge();
    error ChallengeNotStale();
    error OpenChallengesRemain();
    error RespondDeadlineExpired();
    error RespondDeadlineNotExpired();
    error InvalidFaultEvidence();
    error InvalidMerkleProof();
    error NotDirectPayout();
    error UnknownOutboxRoot();
    error SpineScopeMismatch();
    error OutboxNonceAlreadySpent();
    error DomainCapExceeded();
    error ZeroSentinel();
    error InvalidValidityProof();

    event DomainInflowRecorded(uint64 indexed domainId, bytes32 indexed asset, uint128 amount, uint128 newNet);
    event SpineTipSettledVerified(
        uint64 indexed height,
        bytes32 indexed tipRoot,
        bytes32 indexed outboxRoot,
        uint64 sourceDomainId,
        uint128 payoutsTotal
    );

    function initialize(
        bytes32 spineId,
        bytes32 genesisTipRoot,
        bytes32 genesisOutboxRoot,
        bytes32 genesisNftRoot,
        bytes32 genesisAgentStateRoot,
        bytes32 admittedLaneVkRoot,
        address proofVerifier,
        uint64 challengeWindow,
        uint128 minAsserterBond,
        uint128 challengerBond
    ) external;

    /// @notice Upfront post-quantum validity settlement (`0` challenge window, `0` asserter bond).
    function settleSpineTipVerified(
        DreggFiTypes.SpineTipFields calldata tip,
        uint64 sourceDomainId,
        bytes32 validityVkDigest,
        uint8 vkIdx,
        bytes32[] calldata admittedVkProof,
        bytes calldata validityProof
    ) external;

    /// @notice Credit native ETH inflows to an external domain's pessimistic balance sheet.
    function depositDomainInflow(uint64 domainId) external payable;

    function assertSpineTip(DreggFiTypes.SpineTipFields calldata tip) external payable;
    function challengeSpineTip(DreggFiTypes.SpineTipFields calldata tip, uint8 faultKind, uint16 laneIdx)
        external
        payable;
    function answerChallengeWithProof(
        DreggFiTypes.SpineTipFields calldata tip,
        uint8 faultKind,
        uint16 laneIdx,
        bytes calldata evidence
    ) external;
    function finalizeSpineTip(DreggFiTypes.SpineTipFields calldata tip) external;
    function slashUnansweredChallenge(uint64 height, uint8 faultKind, uint16 laneIdx) external;
    function reclaimStaleChallengeBond(uint64 tipSeq, bytes32 tipRoot, uint8 faultKind, uint16 laneIdx)
        external;
    /// @dev Direct native-ETH leaves only (`intentId == 0 && asset == 0`).
    function finalizeOutboxPayout(
        DreggFiTypes.OutboxPayoutClaim calldata claim,
        uint256 leafIndex,
        bytes32[] calldata merkleProof
    ) external;
    /// @dev Non-consuming: the origin vault's escrow status is the only replay guard.
    function verifyCrossChainFillProof(
        DreggFiTypes.OutboxPayoutClaim calldata claim,
        uint256 leafIndex,
        bytes32[] calldata merkleProof
    ) external view returns (bool);

    function spineId() external view returns (bytes32);
    function spineScope() external view returns (bytes32);
    function proofVerifier() external view returns (address);
    function admittedLaneVkRoot() external view returns (bytes32);
    function challengeWindow() external view returns (uint64);
    function minAsserterBond() external view returns (uint128);
    function challengerBond() external view returns (uint128);
    function finalizedTipRoot() external view returns (bytes32);
    function pendingTipRoot() external view returns (bytes32);
    /// @dev `1` idle, `2` pending.
    function pendingStatus() external view returns (uint8);
    function pendingAsserter() external view returns (address);
    function pendingChallengeDeadline() external view returns (uint48);
    function pendingOpenChallenges() external view returns (uint32);
    function pendingBond() external view returns (uint128);
    function tipSeq() external view returns (uint64);
    function finalizedHeight() external view returns (uint64);
    function finalizedOutboxCount() external view returns (uint64);
    function finalizedOutboxRoot() external view returns (bytes32);
    function finalizedNftRoot() external view returns (bytes32);
    function finalizedAgentStateRoot() external view returns (bytes32);
    function outboxLiability() external view returns (uint128);
    function totalPaidOut() external view returns (uint128);
    function totalSlashedIn() external view returns (uint128);
    function heldChallengeBonds() external view returns (uint128);
    function finalizedOutboxRoots(bytes32 root) external view returns (bool);
    function outboxNullifiers(bytes32 payoutNonce) external view returns (bool);
    function faultAnswered(bytes32 challengeKey) external view returns (bool);
    function requiredTipBond(uint128 payoutsTotal) external view returns (uint128);
    function challengeKey(uint64 tipSeq, bytes32 tipRoot, uint8 faultKind, uint16 laneIdx)
        external
        view
        returns (bytes32);
    function challenges(bytes32 challengeKey)
        external
        view
        returns (address challenger, uint48 respondDeadline, uint128 bond, bool open);
    function domainNetDeposited(uint64 domainId, bytes32 asset) external view returns (uint128);
    function domainTotalInflows(uint64 domainId, bytes32 asset) external view returns (uint128);
    function domainTotalOutflows(uint64 domainId, bytes32 asset) external view returns (uint128);
}

/// @notice Universal `Anchorcall` (downcall) & `Powercall` (sync/async upcall) membrane portal
///         emitted single-source from `Dreggference.Evm.DreggPortal` (`DreggPortal.bin`).
interface IDreggPortal {
    struct AnchorcallFrameEvm {
        bytes32 stateRoot;
        uint64 era;
        bytes32 eternalGapRoot;
        bytes32 mortalWheelRoot;
        bytes32 nullifier;
        uint64 nullifierExpiryEra;
        bytes32 emitCommit;
        bytes32 daPayloadRoot;
        bytes32 ptlcSignalDigest;
        address recipient;
        uint128 ethOutAmount;
    }

    error InvalidConfig();
    error TransferFailed();
    error ZeroAmount();
    error InvalidTerms();
    error OrderExpired();
    error ZeroNullifier();
    error NullifierAlreadySpent();
    error InvalidProof();
    error InsufficientVaultLiability();
    error FlashLockAlreadyOpen();
    error IntentNotOpen();
    error IntentNotYetExpired();
    error OfferSafetyFloorViolated();
    error SpineRootMismatch();

    event SpineTipRotated(
        uint64 indexed nextEra,
        bytes32 indexed prevStateRoot,
        bytes32 indexed nextStateRoot,
        uint64 prevEra,
        bytes32 batchDaRoot,
        bytes32 outboxRoot,
        uint128 reserveDelta
    );

    function initialize(bytes32 portalId, address proofVerifier, bytes32 vkKernel, uint64 startEra) external;
    function depositPortalEth() external payable;
    function executeAnchorcall(AnchorcallFrameEvm calldata frame, bytes calldata proof) external;
    function rotateSpineTip(
        uint64 nextEra,
        bytes32 nextStateRoot,
        bytes32 nextGapRoot,
        bytes32 nextWheelRoot,
        bytes32 batchDaRoot,
        bytes32 outboxRoot,
        uint128 reserveDelta,
        bytes calldata proof
    ) external;
    function powercallConsumePort(
        bytes32 classOrBookId,
        bytes32 expectedPublicCtxHash,
        bytes32 portDigestLo,
        bytes16 portDigestHi,
        bytes calldata proof
    ) external returns (bytes32, bytes16);
    function powercallSendAsync(
        bytes32 targetCellOrClass,
        bytes32 methodTag,
        bytes32 payloadHash,
        uint128 minReturnFloor,
        uint64 expiryEra,
        address callbackTarget
    ) external payable returns (uint64 soonId, bytes32 reqPortLo, bytes16 reqPortHi);
    function fulfillPowercall(
        uint64 soonId,
        bytes32 respPortLo,
        bytes16 respPortHi,
        bytes calldata proof
    ) external payable;
    function refundExpiredPowercall(uint64 soonId) external;

    function portalScope() external view returns (bytes32);
    function vkKernel() external view returns (bytes32);
    function currentEra() external view returns (uint64);
    function stateRoot() external view returns (bytes32);
    function eternalGapRoot() external view returns (bytes32);
    function mortalWheelRoot() external view returns (bytes32);
    function ethReserve() external view returns (uint128);
    function nextSoonId() external view returns (uint64);
    function nullifiers(bytes32 nf) external view returns (bool);
    function ptlcSignals(bytes32 sig) external view returns (bool);
    function powercallStatus(uint64 soonId) external view returns (uint8);
}
