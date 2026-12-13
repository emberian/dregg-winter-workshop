// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

import {DreggFiTypes, IDreggFiFlashSolver, IDreggFiProofVerifier, IERC20} from "./DreggFiTypes.sol";
import {DreggFiSpineBridge} from "./DreggFiSpineBridge.sol";

/// @title DreggFi EVM Multichain Shielded Vault (`DRGPOOL5`-Compatible Pure-Keccak 4-ary Tree)
/// @notice Zero elliptic curves, zero pairings — 100% pure Keccak-256 post-quantum shielded custody for
///         native ETH + arbitrary ERC-20 tokens, zero-capital atomic flash-fill `CoReceipt` execution
///         against native EVM DEX liquidity, and cross-chain Solana <-> Spine <-> EVM <-> pqtlsn settlement.
contract DreggFiVault {
    using DreggFiTypes for DreggFiTypes.LocalCoReceiptTerms;
    using DreggFiTypes for DreggFiTypes.CrossChainCoReceiptTerms;

    uint32 public constant MAX_LEAVES = uint32(1) << (2 * DreggFiTypes.QUAD_DEPTH); // 4^12 = 16,777,216

    bytes32 public immutable poolId;
    bytes32 public immutable poolScope;
    IDreggFiProofVerifier public immutable proofVerifier;
    DreggFiSpineBridge public immutable spineBridge;
    bytes32 public immutable spendVkDigest;
    bytes32 public immutable coreceiptFillVkDigest;
    uint64 public immutable finalityGracePeriod;

    // Pure-Keccak 4-ary shielded note tree (`QUAD_DEPTH = 12`).
    uint32 public nextLeafIndex;
    bytes32 public currentRoot;
    bytes32[13] public zeroHashes;
    bytes32[3][12] private frontier;
    mapping(bytes32 => bool) public knownRoots;

    // Canonical nullifier registry & per-asset solvency ledger.
    mapping(bytes32 => bool) public nullifiers;
    mapping(bytes32 => uint128) public vaultLiability;

    // Ephemeral atomic flash-fill lock state (deleted in same tx or reverts 100%).
    struct FlashFillLock {
        address solver;
        bytes32 nullifier;
        bytes32 sellAsset;
        bytes32 buyAsset;
        uint128 remAfter;
        uint128 minBuyRequired;
        bytes32 receivePrecommit;
        bytes32 orderOwnerRoot;
        bytes32 termsHash;
        bytes32 fillTag;
        bytes32 busPortCommit;
        bool open;
    }

    mapping(bytes32 => FlashFillLock) public activeLocks;

    // Cross-chain CoReceipt escrow & target-chain fill state.
    enum EscrowStatus {
        NONE,
        OPEN,
        SETTLED_TO_SOLVER,
        REFUNDED_TO_MAKER
    }

    struct CrossChainEscrow {
        address maker;
        bytes32 sellAsset;
        uint128 sellAmount;
        uint64 expiryTimestamp;
        bytes32 targetChainScope;
        bytes32 fillKey;
        bytes32 ownerRoot;
        bytes32 busCommitLo;
        bytes16 busCommitHi;
        EscrowStatus status;
    }

    mapping(bytes32 => CrossChainEscrow) public crossChainEscrows;
    mapping(bytes32 => bool) public targetChainFilled;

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
    error ZeroAmount();
    error PoolFull();
    error UnknownRoot();
    error ZeroNullifier();
    error DuplicateNullifier();
    error NullifierAlreadySpent();
    error InvalidProof();
    error InsufficientVaultLiability();
    error BelowMinLot();
    error FlashLockAlreadyOpen();
    error FlashLockNotOpen();
    error UnauthorizedSolver();
    error ShortfallBuyDelivered(uint128 delivered, uint128 required);
    error UnsettledFlashFill();
    error TransferFailed();
    error ScopeMismatch();
    error IntentAlreadyExists();
    error IntentNotOpen();
    error IntentAlreadyFilled();
    error IntentNotYetExpired();
    error IntentAlreadySettledViaSpine();
    error InvalidCrossChainClaim();
    error UnauthorizedReclaim();
    error ProceedsCommitmentMismatch();

    event NoteInserted(uint32 indexed leafIndex, bytes32 indexed commitment, bytes32 newRoot);
    event ShieldedDeposit(bytes32 indexed asset, uint128 amount, uint32 indexed leafIndex, bytes32 indexed cm);
    event ShieldedSpend(
        bytes32 indexed nf0,
        bytes32 indexed nf1,
        bytes32 indexed pubAsset,
        uint128 pubOut,
        address recipient
    );
    event FlashCoReceiptSettled(
        bytes32 indexed lockKey,
        bytes32 indexed nullifier,
        address indexed solver,
        uint128 soldAmount,
        uint128 buyDelivered,
        bytes32 buyProceedsCm,
        bytes32 remainderCm
    );
    event CrossChainIntentEscrowed(
        bytes32 indexed intentId,
        bytes32 indexed originNullifier,
        bytes32 indexed targetChainScope,
        bytes32 sellAsset,
        uint128 sellAmount,
        uint64 expiryTimestamp
    );
    event CrossChainIntentFilledOnTarget(
        bytes32 indexed intentId,
        bytes32 indexed fillKey,
        bytes32 indexed originChainScope,
        address solverOriginRecipient,
        uint128 buyDelivered,
        bytes32 proceedsCm,
        uint64 fillTimestamp
    );
    event CrossChainEscrowSettledToSolver(bytes32 indexed intentId, address indexed solver, uint128 sellAmount);
    event CrossChainEscrowRefundedToMaker(bytes32 indexed intentId, address indexed maker, uint128 sellAmount);

    constructor(
        bytes32 _poolId,
        address _proofVerifier,
        address payable _spineBridge,
        bytes32 _spendVkDigest,
        bytes32 _coreceiptFillVkDigest,
        uint64 _finalityGracePeriod
    ) {
        if (
            _poolId == bytes32(0) ||
            _proofVerifier == address(0) ||
            _spineBridge == address(0) ||
            _spendVkDigest == bytes32(0) ||
            _coreceiptFillVkDigest == bytes32(0) ||
            _spendVkDigest == _coreceiptFillVkDigest
        ) revert InvalidConfig();

        poolId = _poolId;
        poolScope = DreggFiTypes.evmPoolScope(uint64(block.chainid), address(this), _poolId);
        proofVerifier = IDreggFiProofVerifier(_proofVerifier);
        spineBridge = DreggFiSpineBridge(_spineBridge);
        spendVkDigest = _spendVkDigest;
        coreceiptFillVkDigest = _coreceiptFillVkDigest;
        finalityGracePeriod = _finalityGracePeriod;

        bytes32 z = bytes32(0);
        zeroHashes[0] = z;
        for (uint8 lvl = 1; lvl <= DreggFiTypes.QUAD_DEPTH; ) {
            z = DreggFiTypes.quadNodeHash(z, z, z, z);
            zeroHashes[lvl] = z;
            unchecked { ++lvl; }
        }
        currentRoot = z;
        knownRoots[z] = true;
    }

    // -------------------------------------------------------------------------
    // Shielded Deposits & 2-in / 3-out Private Spends
    // -------------------------------------------------------------------------

    function depositEth(
        bytes32 ownerRoot,
        bytes32 appTag,
        bytes24 salt
    ) external payable returns (uint32 leafIdx, bytes32 cm) {
        if (msg.value == 0 || msg.value > type(uint128).max) revert ZeroAmount();
        uint128 amt = uint128(msg.value);
        cm = DreggFiTypes.noteCommitment(DreggFiTypes.NATIVE_ASSET, amt, ownerRoot, appTag, salt);
        vaultLiability[DreggFiTypes.NATIVE_ASSET] += amt;
        leafIdx = _insertLeaf(cm);
        emit ShieldedDeposit(DreggFiTypes.NATIVE_ASSET, amt, leafIdx, cm);
    }

    function depositErc20(
        address token,
        uint128 amount,
        bytes32 ownerRoot,
        bytes32 appTag,
        bytes24 salt
    ) external returns (uint32 leafIdx, bytes32 cm) {
        if (token == address(0) || amount == 0) revert ZeroAmount();
        uint128 received = _pullErc20Exact(token, msg.sender, amount);
        bytes32 asset = DreggFiTypes.assetFromToken(token);
        cm = DreggFiTypes.noteCommitment(asset, received, ownerRoot, appTag, salt);
        vaultLiability[asset] += received;
        leafIdx = _insertLeaf(cm);
        emit ShieldedDeposit(asset, received, leafIdx, cm);
    }

    function spendStatementsRoot(SpendParams calldata params) public view returns (bytes32) {
        return keccak256(
            abi.encodePacked(
                "DRGPOOL5/EVM/SPEND/v1",
                poolScope,
                params.poolRoot,
                params.nf0,
                params.nf1,
                params.cmOut[0],
                params.cmOut[1],
                params.cmOut[2],
                params.pubAsset,
                params.pubOut,
                params.recipient,
                params.memoHash
            )
        );
    }

    function spendPrivate(SpendParams calldata params, bytes calldata proof) external {
        if (!knownRoots[params.poolRoot]) revert UnknownRoot();
        if (params.nf0 == bytes32(0) || params.nf1 == bytes32(0)) revert ZeroNullifier();
        if (params.nf0 == params.nf1) revert DuplicateNullifier();
        if (nullifiers[params.nf0] || nullifiers[params.nf1]) revert NullifierAlreadySpent();

        bytes32 stmtsRoot = spendStatementsRoot(params);
        if (!proofVerifier.verifyReceipt(spendVkDigest, stmtsRoot, proof)) revert InvalidProof();

        nullifiers[params.nf0] = true;
        nullifiers[params.nf1] = true;

        for (uint256 i = 0; i < 3; ) {
            if (params.cmOut[i] != bytes32(0)) {
                _insertLeaf(params.cmOut[i]);
            }
            unchecked { ++i; }
        }

        if (params.pubOut > 0) {
            if (vaultLiability[params.pubAsset] < params.pubOut) revert InsufficientVaultLiability();
            vaultLiability[params.pubAsset] -= params.pubOut;
            _transferAssetOut(params.pubAsset, params.recipient, params.pubOut);
        }

        emit ShieldedSpend(params.nf0, params.nf1, params.pubAsset, params.pubOut, params.recipient);
    }

    // -------------------------------------------------------------------------
    // Zero-Capital Atomic Flash-Fill CoReceipt Execution
    // -------------------------------------------------------------------------

    function flashFillStatementsRoot(
        FlashFillParams calldata params,
        uint128 minBuyRequired,
        address solver
    ) public view returns (bytes32) {
        bytes32 termsHash = params.terms.localCoReceiptAppTag();
        return keccak256(
            abi.encodePacked(
                "DRGCOREC/EVM/FILL/v1",
                poolScope,
                params.poolRoot,
                params.nullifier,
                termsHash,
                params.remSellBefore,
                params.soldAmount,
                minBuyRequired,
                params.orderOwnerRoot,
                params.fillTag,
                solver
            )
        );
    }

    /// @notice Step 1 & atomic wrapper: verifies fill ZKP, nullifies order note, flash-transfers
    ///         `soldAmount` to `solver` with ZERO upfront capital, invokes `onDreggFiFlashFill`,
    ///         and reverts 100% atomically if `flashSettleCoReceiptFill` was not executed with
    ///         `buyDelivered >= minBuyRequired`.
    function flashBeginCoReceiptFill(
        FlashFillParams calldata params,
        bytes calldata proof,
        address solver,
        bytes calldata solverData
    ) external returns (bytes32 lockKey) {
        if (!knownRoots[params.poolRoot]) revert UnknownRoot();
        if (params.nullifier == bytes32(0)) revert ZeroNullifier();
        if (nullifiers[params.nullifier]) revert NullifierAlreadySpent();
        if (params.remSellBefore == 0 || params.remSellBefore > params.terms.totalSell) {
            revert DreggFiTypes.InvalidFillAmount();
        }
        if (params.soldAmount == 0 || params.soldAmount > params.remSellBefore) {
            revert DreggFiTypes.InvalidFillAmount();
        }
        if (params.soldAmount < params.remSellBefore && params.soldAmount < params.terms.minLot) {
            revert BelowMinLot();
        }

        uint128 minBuyRequired = params.terms.minBuyForFill(params.soldAmount, uint64(block.timestamp));
        bytes32 stmtsRoot = flashFillStatementsRoot(params, minBuyRequired, solver);
        if (!proofVerifier.verifyReceipt(coreceiptFillVkDigest, stmtsRoot, proof)) revert InvalidProof();

        lockKey = keccak256(abi.encodePacked("DRGFLSH1/EVM/v1", poolScope, params.nullifier));
        if (activeLocks[lockKey].open) revert FlashLockAlreadyOpen();

        nullifiers[params.nullifier] = true;
        bytes32 sellAsset = params.terms.sellAsset;
        if (vaultLiability[sellAsset] < params.soldAmount) revert InsufficientVaultLiability();
        vaultLiability[sellAsset] -= params.soldAmount;

        activeLocks[lockKey] = FlashFillLock({
            solver: solver,
            nullifier: params.nullifier,
            sellAsset: sellAsset,
            buyAsset: params.terms.buyAsset,
            remAfter: params.remSellBefore - params.soldAmount,
            minBuyRequired: minBuyRequired,
            receivePrecommit: params.terms.receivePrecommit,
            orderOwnerRoot: params.orderOwnerRoot,
            termsHash: params.terms.localCoReceiptAppTag(),
            fillTag: params.fillTag,
            busPortCommit: params.terms.busPortCommit,
            open: true
        });

        // Flash-deliver sellAsset to solver (0 upfront solver capital!)
        if (sellAsset == DreggFiTypes.NATIVE_ASSET) {
            IDreggFiFlashSolver(solver).onDreggFiFlashFill{value: params.soldAmount}(
                lockKey,
                sellAsset,
                params.soldAmount,
                params.terms.buyAsset,
                minBuyRequired,
                solverData
            );
        } else {
            _safeErc20Transfer(DreggFiTypes.tokenFromAsset(sellAsset), solver, params.soldAmount);
            IDreggFiFlashSolver(solver).onDreggFiFlashFill(
                lockKey,
                sellAsset,
                params.soldAmount,
                params.terms.buyAsset,
                minBuyRequired,
                solverData
            );
        }

        // Atomic invariant: solver MUST have called flashSettleCoReceiptFill and closed the lock!
        if (activeLocks[lockKey].open) revert UnsettledFlashFill();
    }

    /// @notice Step 2 (invoked inside solver callback): pulls `buyDelivered >= minBuyRequired`,
    ///         inserts deterministic-salt B1-hardened `buyProceedsCm` (+ optional rolling `remainderCm`),
    ///         and closes `FlashFillLock`.
    function flashSettleCoReceiptFill(
        bytes32 lockKey,
        uint128 buyDelivered
    ) external payable returns (bytes32 buyProceedsCm, bytes32 remainderCm) {
        FlashFillLock memory lock = activeLocks[lockKey];
        if (!lock.open) revert FlashLockNotOpen();
        if (msg.sender != lock.solver) revert UnauthorizedSolver();
        if (buyDelivered < lock.minBuyRequired) {
            revert ShortfallBuyDelivered(buyDelivered, lock.minBuyRequired);
        }

        uint128 actualIn;
        if (lock.buyAsset == DreggFiTypes.NATIVE_ASSET) {
            if (msg.value < buyDelivered) revert ShortfallBuyDelivered(uint128(msg.value), buyDelivered);
            actualIn = uint128(msg.value);
        } else {
            if (msg.value != 0) revert TransferFailed();
            actualIn = _pullErc20Exact(DreggFiTypes.tokenFromAsset(lock.buyAsset), msg.sender, buyDelivered);
        }
        if (actualIn < lock.minBuyRequired) {
            revert ShortfallBuyDelivered(actualIn, lock.minBuyRequired);
        }

        vaultLiability[lock.buyAsset] += actualIn;

        // B1-hardened deterministic proceeds salt (solver cannot choose or malleate salt!).
        bytes24 pSalt = DreggFiTypes.deriveProceedsSalt(lock.fillTag, lock.nullifier, poolScope);
        buyProceedsCm = DreggFiTypes.noteCommitment(
            lock.buyAsset,
            actualIn,
            lock.receivePrecommit,
            bytes32(0),
            pSalt
        );
        _insertLeaf(buyProceedsCm);

        if (lock.remAfter > 0) {
            bytes24 rSalt = DreggFiTypes.deriveRemainderSalt(lock.nullifier, lock.remAfter, poolScope);
            remainderCm = DreggFiTypes.noteCommitment(
                lock.sellAsset,
                lock.remAfter,
                lock.orderOwnerRoot,
                lock.termsHash,
                rSalt
            );
            _insertLeaf(remainderCm);
        }

        delete activeLocks[lockKey];
        emit FlashCoReceiptSettled(
            lockKey,
            lock.nullifier,
            msg.sender,
            lock.remAfter,
            actualIn,
            buyProceedsCm,
            remainderCm
        );
    }

    // -------------------------------------------------------------------------
    // Cross-Chain CoReceipt Escrow, Target Fill, Spine Release & Post-Expiry Refund
    // -------------------------------------------------------------------------

    function escrowCrossChainIntent(
        DreggFiTypes.CrossChainCoReceiptTerms calldata terms
    ) external payable returns (bytes32 intentId) {
        if (terms.originChainScope != poolScope || terms.targetChainScope == poolScope) revert ScopeMismatch();
        if (terms.targetChainScope == bytes32(0) || terms.sellAmount == 0 || terms.minBuyAmount == 0) {
            revert DreggFiTypes.InvalidTerms();
        }
        if (terms.originNullifier == bytes32(0)) revert ZeroNullifier();
        if (nullifiers[terms.originNullifier]) revert NullifierAlreadySpent();
        if (terms.expiryTimestamp <= block.timestamp) revert DreggFiTypes.OrderExpired();

        intentId = terms.crossChainIntentId();
        if (crossChainEscrows[intentId].status != EscrowStatus.NONE) revert IntentAlreadyExists();

        uint128 received;
        if (terms.sellAsset == DreggFiTypes.NATIVE_ASSET) {
            if (msg.value != terms.sellAmount) revert ZeroAmount();
            received = terms.sellAmount;
        } else {
            if (msg.value != 0) revert TransferFailed();
            received = _pullErc20Exact(DreggFiTypes.tokenFromAsset(terms.sellAsset), msg.sender, terms.sellAmount);
        }

        nullifiers[terms.originNullifier] = true;
        vaultLiability[terms.sellAsset] += received;

        bytes32 fillKey = DreggFiTypes.crossChainFillKey(intentId, terms.targetChainScope);
        crossChainEscrows[intentId] = CrossChainEscrow({
            maker: msg.sender,
            sellAsset: terms.sellAsset,
            sellAmount: received,
            expiryTimestamp: terms.expiryTimestamp,
            targetChainScope: terms.targetChainScope,
            fillKey: fillKey,
            ownerRoot: terms.ownerRoot,
            busCommitLo: terms.drglinkBusCommitLo,
            busCommitHi: terms.drglinkBusCommitHi,
            status: EscrowStatus.OPEN
        });

        emit CrossChainIntentEscrowed(
            intentId,
            terms.originNullifier,
            terms.targetChainScope,
            terms.sellAsset,
            received,
            terms.expiryTimestamp
        );
    }

    /// @notice Executed by a solver on `targetChainScope` strictly before `terms.expiryTimestamp`.
    ///         Delivers `buyDelivered >= minBuyAmount` into a deterministic-salt shielded proceeds note.
    function fillCrossChainIntentOnTarget(
        DreggFiTypes.CrossChainCoReceiptTerms calldata terms,
        uint128 buyDelivered,
        address solverOriginRecipient
    ) external payable returns (bytes32 intentId, bytes32 fillKey, bytes32 proceedsCm) {
        if (terms.targetChainScope != poolScope) revert ScopeMismatch();
        if (block.timestamp > terms.expiryTimestamp) revert DreggFiTypes.OrderExpired();
        if (buyDelivered < terms.minBuyAmount) revert ShortfallBuyDelivered(buyDelivered, terms.minBuyAmount);

        intentId = terms.crossChainIntentId();
        fillKey = DreggFiTypes.crossChainFillKey(intentId, poolScope);
        if (targetChainFilled[fillKey]) revert IntentAlreadyFilled();

        uint128 actualIn;
        if (terms.buyAsset == DreggFiTypes.NATIVE_ASSET) {
            if (msg.value < buyDelivered) revert ShortfallBuyDelivered(uint128(msg.value), buyDelivered);
            actualIn = uint128(msg.value);
        } else {
            if (msg.value != 0) revert TransferFailed();
            actualIn = _pullErc20Exact(DreggFiTypes.tokenFromAsset(terms.buyAsset), msg.sender, buyDelivered);
        }

        bytes24 pSalt = DreggFiTypes.deriveProceedsSalt(fillKey, terms.originNullifier, poolScope);
        proceedsCm = DreggFiTypes.noteCommitment(
            terms.buyAsset,
            actualIn,
            terms.receivePrecommit,
            bytes32(0),
            pSalt
        );
        if (terms.targetProceedsCm != bytes32(0) && actualIn == terms.minBuyAmount && proceedsCm != terms.targetProceedsCm) {
            revert ProceedsCommitmentMismatch();
        }

        targetChainFilled[fillKey] = true;
        vaultLiability[terms.buyAsset] += actualIn;
        _insertLeaf(proceedsCm);

        emit CrossChainIntentFilledOnTarget(
            intentId,
            fillKey,
            terms.originChainScope,
            solverOriginRecipient,
            actualIn,
            proceedsCm,
            uint64(block.timestamp)
        );
    }

    /// @notice Executed on `originChainScope`: releases escrowed sellAsset to solver upon verifying
    ///         a finalized Layerless Spine outbox proof of pre-expiry target-chain fill.
    function settleOriginEscrowViaSpine(
        DreggFiTypes.CrossChainCoReceiptTerms calldata terms,
        DreggFiTypes.OutboxPayoutClaim calldata claim,
        uint256 leafIndex,
        bytes32[] calldata merkleProof
    ) external {
        bytes32 intentId = terms.crossChainIntentId();
        CrossChainEscrow storage esc = crossChainEscrows[intentId];
        if (esc.status != EscrowStatus.OPEN) revert IntentNotOpen();

        if (
            claim.intentId != intentId ||
            claim.fillKey != esc.fillKey ||
            claim.targetChainScope != esc.targetChainScope ||
            claim.fillTimestamp > esc.expiryTimestamp ||
            claim.drglinkBusCommitLo != esc.busCommitLo ||
            claim.drglinkBusCommitHi != esc.busCommitHi
        ) revert InvalidCrossChainClaim();

        spineBridge.consumeCrossChainFillProof(claim, leafIndex, merkleProof);

        esc.status = EscrowStatus.SETTLED_TO_SOLVER;
        if (vaultLiability[esc.sellAsset] < esc.sellAmount) revert InsufficientVaultLiability();
        vaultLiability[esc.sellAsset] -= esc.sellAmount;
        _transferAssetOut(esc.sellAsset, claim.recipient, esc.sellAmount);

        emit CrossChainEscrowSettledToSolver(intentId, claim.recipient, esc.sellAmount);
    }

    /// @notice Executed on `originChainScope` after `expiryTimestamp + finalityGracePeriod`: refunds
    ///         maker ONLY if no pre-expiry target fill has settled via the Layerless Spine.
    function reclaimExpiredCrossChainIntent(
        DreggFiTypes.CrossChainCoReceiptTerms calldata terms,
        bytes calldata ownerProof
    ) external {
        bytes32 intentId = terms.crossChainIntentId();
        CrossChainEscrow storage esc = crossChainEscrows[intentId];
        if (esc.status != EscrowStatus.OPEN) revert IntentNotOpen();
        if (block.timestamp <= esc.expiryTimestamp + finalityGracePeriod) revert IntentNotYetExpired();
        if (spineBridge.settledCrossChainIntents(intentId)) revert IntentAlreadySettledViaSpine();

        if (msg.sender != esc.maker) {
            bytes32 stmtsRoot = keccak256(
                abi.encodePacked("DRGXC/RECLAIM/v1", poolScope, intentId, esc.ownerRoot, esc.maker)
            );
            if (!proofVerifier.verifyReceipt(spendVkDigest, stmtsRoot, ownerProof)) revert UnauthorizedReclaim();
        }

        esc.status = EscrowStatus.REFUNDED_TO_MAKER;
        if (vaultLiability[esc.sellAsset] < esc.sellAmount) revert InsufficientVaultLiability();
        vaultLiability[esc.sellAsset] -= esc.sellAmount;
        _transferAssetOut(esc.sellAsset, esc.maker, esc.sellAmount);

        emit CrossChainEscrowRefundedToMaker(intentId, esc.maker, esc.sellAmount);
    }

    // -------------------------------------------------------------------------
    // Internal 4-ary Pure-Keccak Tree & Asset Custody Helpers
    // -------------------------------------------------------------------------

    function _insertLeaf(bytes32 cm) internal returns (uint32 leafIdx) {
        leafIdx = nextLeafIndex;
        if (leafIdx >= MAX_LEAVES) revert PoolFull();

        bytes32 cur = cm;
        uint32 idx = leafIdx;
        for (uint8 lvl = 0; lvl < DreggFiTypes.QUAD_DEPTH; ) {
            uint32 slot = idx & 3;
            bytes32 z = zeroHashes[lvl];
            if (slot == 0) {
                frontier[lvl][0] = cur;
                cur = DreggFiTypes.quadNodeHash(cur, z, z, z);
            } else if (slot == 1) {
                frontier[lvl][1] = cur;
                cur = DreggFiTypes.quadNodeHash(frontier[lvl][0], cur, z, z);
            } else if (slot == 2) {
                frontier[lvl][2] = cur;
                cur = DreggFiTypes.quadNodeHash(frontier[lvl][0], frontier[lvl][1], cur, z);
            } else {
                cur = DreggFiTypes.quadNodeHash(frontier[lvl][0], frontier[lvl][1], frontier[lvl][2], cur);
            }
            idx >>= 2;
            unchecked { ++lvl; }
        }

        nextLeafIndex = leafIdx + 1;
        currentRoot = cur;
        knownRoots[cur] = true;
        emit NoteInserted(leafIdx, cm, cur);
    }

    function _pullErc20Exact(address token, address from, uint128 expected) internal returns (uint128) {
        uint256 beforeBal = IERC20(token).balanceOf(address(this));
        (bool ok, bytes memory ret) = token.call(
            abi.encodeWithSelector(IERC20.transferFrom.selector, from, address(this), expected)
        );
        if (!ok || (ret.length != 0 && !abi.decode(ret, (bool)))) revert TransferFailed();
        uint256 afterBal = IERC20(token).balanceOf(address(this));
        uint256 delta = afterBal - beforeBal;
        if (delta < expected || delta > type(uint128).max) revert TransferFailed();
        return uint128(delta);
    }

    function _transferAssetOut(bytes32 asset, address to, uint128 amount) internal {
        if (asset == DreggFiTypes.NATIVE_ASSET) {
            (bool ok, ) = to.call{value: amount}("");
            if (!ok) revert TransferFailed();
        } else {
            _safeErc20Transfer(DreggFiTypes.tokenFromAsset(asset), to, amount);
        }
    }

    function _safeErc20Transfer(address token, address to, uint256 amount) internal {
        (bool ok, bytes memory ret) = token.call(abi.encodeWithSelector(IERC20.transfer.selector, to, amount));
        if (!ok || (ret.length != 0 && !abi.decode(ret, (bool)))) revert TransferFailed();
    }
}
