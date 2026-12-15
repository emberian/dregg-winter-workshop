-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.DreggFiVaultHelpers

/-!
# `DreggFiVault` Cross-Chain CoReceipt Settlement & View Entrypoints

Implements `escrowCrossChainIntent`, `fillCrossChainIntentOnTarget` (hardened with `REVIEW_08`
`L-226` unconditional `targetProceedsCm` verification and `L-228` `uint128` overflow check),
`settleOriginEscrowViaSpine`, `reclaimExpiredCrossChainIntent`, and ABI view getters.
-/

namespace Dreggference.Evm

set_option autoImplicit false

open EvmDsl Elab

/-- Acquire outer EIP-1153 `TSTORE` reentrancy mutex before mutating state. -/
def vAcquireOuterMutex : EvmStmt :=
  seqList [
    require (eIsZero (eTload (pushNat vTSlotOuterMutex))) "FlashLockAlreadyOpen()",
    tstore (pushNat vTSlotOuterMutex) (pushNat 1)
  ]

def vReleaseOuterAndStop : EvmStmt :=
  seqList [
    tstore (pushNat vTSlotOuterMutex) (pushNat 0),
    stopOk
  ]

def vReleaseOuterAndReturn (words : List EvmStmt) : EvmStmt :=
  seqList [
    tstore (pushNat vTSlotOuterMutex) (pushNat 0),
    returnWords words
  ]

/-- Bubble exact child revert data when an external `CALL` returns `ok == 0`. -/
def bubbleRevertIfZero (okSlot : Nat) : EvmStmt :=
  whenDo (eIsZero (getVar okSlot)) (seqList [
    returndataCopy (pushNat 0x1000) (pushNat 0) eReturndataSize,
    eReturndataSize,
    pushNat 0x1000,
    .halt .revertOp
  ])

/-- `escrowCrossChainIntent(CrossChainCoReceiptTerms)` (`28337375`). -/
evm_fn vaultEscrowCrossChainIntent := {
  raw! vRequireInitialized;
  raw! vAcquireOuterMutex;
  require_calldata_min! 452;
  raw! (.callFn vFnIdxValidateCrossChainIntent);
  let_var intentId := getVar 47;
  let_var poolScope := sload[pushNat vSlotPoolScope];
  require!
    (eAnd (eEq (eCalldataLoad (pushNat 4)) poolScope)
      (eNe (eCalldataLoad (pushNat 36)) poolScope))
    else revert "ScopeMismatch()";
  require!
    (eAnd (eNe (eCalldataLoad (pushNat 36)) (pushNat 0))
      (eAnd (eNe (eCalldataLoad (pushNat 132)) (pushNat 0))
        (eNe (eCalldataLoad (pushNat 196)) (pushNat 0))))
    else revert "InvalidTerms()";
  let_var originNullifier := cd[pushNat 68];
  require! eNe originNullifier (pushNat 0) else revert "ZeroNullifier()";
  require! eIsZero (eSloadMap originNullifier vMapNullifiers) else revert "NullifierAlreadySpent()";
  let_var expiryTimestamp := cd[pushNat 324];
  require! eGt expiryTimestamp eTimestamp else revert "OrderExpired()";
  require! eIsZero (eSloadMap intentId vMapEscStatus) else revert "IntentAlreadyExists()";
  let_var sellAsset  := cd[pushNat 100];
  let_var sellAmount := cd[pushNat 132];
  let_var received   := pushNat 0;
  if! eIsZero sellAsset => {
    require! eEq eCallvalue sellAmount else revert "ZeroAmount()";
    received := sellAmount;
  } else {
    require_non_payable! "TransferFailed()";
    require! eIsZero (eShr sellAsset (pushNat 160)) else revert "InvalidTerms()";
    let_sub! pulled := vFnIdxPullErc20Exact (sellAsset, eCaller, sellAmount);
    received := pulled;
  }
  sstore_map[vMapNullifiers, originNullifier] := pushNat 1;
  let_var newLiab := eAdd (eSloadMap sellAsset vMapVaultLiability) received;
  require! eIsZero (eShr newLiab (pushNat 128)) else revert "InvalidTerms()";
  sstore_map[vMapVaultLiability, sellAsset] := newLiab;
  let_var fillKey := eCrossChainFillKey intentId (eCalldataLoad (pushNat 36));
  sstore_map[vMapEscMaker,       intentId] := eCaller;
  sstore_map[vMapEscSellAsset,   intentId] := sellAsset;
  sstore_map[vMapEscSellAmount,  intentId] := received;
  sstore_map[vMapEscExpiry,      intentId] := expiryTimestamp;
  sstore_map[vMapEscTargetScope, intentId] := cd[pushNat 36];
  sstore_map[vMapEscFillKey,     intentId] := fillKey;
  sstore_map[vMapEscOwnerRoot,   intentId] := cd[pushNat 260];
  sstore_map[vMapEscBusLo,       intentId] := cd[pushNat 356];
  sstore_map[vMapEscBusHi,       intentId] := cd[pushNat 388];
  sstore_map[vMapEscStatus,      intentId] := pushNat 1;
  emit_event! "CrossChainIntentEscrowed(bytes32,bytes32,bytes32,bytes32,uint128,uint64)"
    [intentId, originNullifier, cd[pushNat 36]]
    [sellAsset, received, expiryTimestamp];
  tstore[pushNat vTSlotOuterMutex] := pushNat 0;
  return_words! [intentId];
}

/-- The open solver's payout belongs to the Solana origin. Preserve all 32 bytes. -/
def fillSolanaIntent :=
  "fillSolanaIntentOnTarget((bytes32,bytes32,bytes32,bytes32,uint128,bytes32,uint128,bytes32,bytes32,bytes32,uint64,bytes32,bytes16,bytes32),uint128,bytes32)"

def isSolanaFill : EvmStmt := eEq (getVar 0) (pushU32 (abiSelector32 fillSolanaIntent))

/-- Shared target logic. Only the payout ABI and event differ. The fill key and
    replay guard must be shared between both entry points. -/
def vaultFillCrossChainIntentOnTarget : EvmStmt :=
  seqList [
    vRequireInitialized,
    vAcquireOuterMutex,
    requireCalldataMin 516,
    .callFn vFnIdxValidateCrossChainIntent,
    setVar 6 (getVar 47),
    decodeAbiUintToVar 128 (pushNat 452) 2, -- buyDelivered
    ifThenElse isSolanaFill
      (seqList [
        setVar 3 (eCalldataLoad (pushNat 484)),
        require (eNe (getVar 3) (pushNat 0)) "InvalidTerms()"
      ])
      (decodeAbiUintToVar 160 (pushNat 484) 3),
    setVar 4 (eSload (pushNat vSlotPoolScope)),
    require (eEq (eCalldataLoad (pushNat 36)) (getVar 4)) "ScopeMismatch()",
    require (eLe eTimestamp (eCalldataLoad (pushNat 324))) "OrderExpired()",
    setVar 5 (eCalldataLoad (pushNat 196)), -- minBuyAmount
    whenDo (eLt (getVar 2) (getVar 5))
      (revertErr2 "ShortfallBuyDelivered(uint128,uint128)" (getVar 2) (getVar 5)),
    setVar 7 (eCrossChainFillKey (getVar 6) (getVar 4)),
    require (eIsZero (eSloadMap (getVar 7) vMapTargetChainFilled)) "IntentAlreadyFilled()",
    setVar 8 (eCalldataLoad (pushNat 164)), -- buyAsset
    ifThenElse (eIsZero (getVar 8))
      (seqList [
        require (eIsZero (eShr eCallvalue (pushNat 128))) "InvalidFillAmount()",
        whenDo (eLt eCallvalue (getVar 2))
          (revertErr2 "ShortfallBuyDelivered(uint128,uint128)" eCallvalue (getVar 2)),
        setVar 9 eCallvalue
      ])
      (seqList [
        vRequireNonPayable,
        require (eIsZero (eShr (getVar 8) (pushNat 160))) "InvalidTerms()",
        setVar 32 (getVar 8),
        setVar 33 eCaller,
        setVar 34 (getVar 2),
        .callFn vFnIdxPullErc20Exact,
        setVar 9 (getVar 47)
      ]),
    setVar 10 (eDeriveProceedsSalt (getVar 7) (eCalldataLoad (pushNat 68)) (getVar 4)),
    setVar 11 (eNoteCommitment (getVar 8) (getVar 9) (eCalldataLoad (pushNat 228)) (pushNat 0) (getVar 10)),
    -- REVIEW_08 L-226: every accepted fill has actualIn >= minBuyAmount, and for every such fill a
    -- non-zero targetProceedsCm must equal the inserted proceeds commitment (no +1 wei bypass).
    whenDo (eLt (getVar 9) (getVar 5))
      (revertErr2 "ShortfallBuyDelivered(uint128,uint128)" (getVar 9) (getVar 5)),
    setVar 12 (eCalldataLoad (pushNat 292)),
    whenDo (eAnd (eNe (getVar 12) (pushNat 0)) (eNe (getVar 11) (getVar 12)))
      (revertErr "ProceedsCommitmentMismatch()"),
    sstoreMap (getVar 7) vMapTargetChainFilled (pushNat 1),
    setVar 13 (eAdd (eSloadMap (getVar 8) vMapVaultLiability) (getVar 9)),
    require (eIsZero (eShr (getVar 13) (pushNat 128))) "InvalidFillAmount()",
    sstoreMap (getVar 8) vMapVaultLiability (getVar 13),
    setVar 32 (getVar 11),
    .callFn vFnIdxInsertLeaf,
    ifThenElse isSolanaFill
      (emitEvent
        "SolanaIntentFilledOnTarget(bytes32,bytes32,bytes32,bytes32,uint128,bytes32,uint64)"
        [getVar 6, getVar 7, eCalldataLoad (pushNat 4)]
        [getVar 3, getVar 9, getVar 11, eTimestamp])
      (emitEvent
        "CrossChainIntentFilledOnTarget(bytes32,bytes32,bytes32,address,uint128,bytes32,uint64)"
        [getVar 6, getVar 7, eCalldataLoad (pushNat 4)]
        [getVar 3, getVar 9, getVar 11, eTimestamp]),
    vReleaseOuterAndReturn [getVar 6, getVar 7, getVar 11]
  ]

/-- `settleOriginEscrowViaSpine(CrossChainCoReceiptTerms,OutboxPayoutClaim,uint256,bytes32[])` (`bc4aa67c`). -/
def vaultSettleOriginEscrowViaSpine : EvmStmt :=
  seqList [
    vRequireInitialized,
    vRequireNonPayable,
    vAcquireOuterMutex,
    requireCalldataMin 932,
    .callFn vFnIdxValidateCrossChainIntent,
    setVar 6 (getVar 47),
    -- Validate OutboxPayoutClaim ABI padding at offset 452
    decodeAbiUintToVar 160      (pushNat 644) 2, -- claim.recipient
    decodeAbiUintToVar 128      (pushNat 676) 3, -- claim.amount
    decodeAbiUintToVar 64       (pushNat 740) 4, -- claim.fillTimestamp
    decodeAbiFixedBytesToVar 16 (pushNat 804) 5, -- claim.drglinkBusCommitHi
    -- W5_09 C2: accept BOTH `OPEN (1)` AND `REFUND_REQUESTED (4)` so an in-flight pre-expiry
    -- target fill arriving during the 2-phase refund challenge window preempts the maker refund!
    setVar 15 (eSloadMap (getVar 6) vMapEscStatus),
    require (eOr (eEq (getVar 15) (pushNat 1)) (eEq (getVar 15) (pushNat 4))) "IntentNotOpen()",
    whenDo
      (eOr (eNe (eCalldataLoad (pushNat 548)) (getVar 6))
        (eOr (eNe (eCalldataLoad (pushNat 580)) (eSloadMap (getVar 6) vMapEscFillKey))
          (eOr (eNe (eCalldataLoad (pushNat 516)) (eSloadMap (getVar 6) vMapEscTargetScope))
            (eOr (eGt (getVar 4) (eSloadMap (getVar 6) vMapEscExpiry))
              (eOr (eNe (eCalldataLoad (pushNat 772)) (eSloadMap (getVar 6) vMapEscBusLo))
                (eNe (getVar 5) (eSloadMap (getVar 6) vMapEscBusHi)))))))
      (revertErr "InvalidCrossChainClaim()"),
    -- Validate merkleProof array at 4 + CALLDATALOAD(868)
    setVar 7 (eCalldataLoad (pushNat 868)),
    require
      (eAnd (eGe (getVar 7) (pushNat 896))
        (eAnd (eLe (getVar 7) (pushNat 0x100000))
          (eLe (eAdd (pushNat 36) (getVar 7)) eCalldataSize)))
      "InvalidTerms()",
    setVar 8 (eAdd (pushNat 4) (getVar 7)), -- proofLenOff
    setVar 9 (eCalldataLoad (getVar 8)),   -- proofLen (words)
    require
      (eAnd (eLe (getVar 9) (pushNat 64))
        (eLe (eAdd (eAdd (getVar 8) (pushNat 32)) (eMul (pushNat 32) (getVar 9))) eCalldataSize))
      "InvalidTerms()",
    -- REVIEW_08 H-2: the bridge check is a NON-CONSUMING view (`STATICCALL`); this escrow's
    -- OPEN -> SETTLED_TO_SOLVER transition is the only replay guard, so no third party can spend
    -- the fill leaf or brick the escrow by front-running.
    mstore (pushNat 0x1000)
      (pushWord (abiSelectorLeftWord
        "verifyCrossChainFillProof((bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,address,uint128,bytes32,uint64,bytes32,bytes16),uint256,bytes32[])")),
    calldataCopy (pushNat 0x1004) (pushNat 452) (pushNat 384),
    mstore (pushNat 0x1184) (eCalldataLoad (pushNat 836)),
    mstore (pushNat 0x11a4) (pushNat 448),
    mstore (pushNat 0x11c4) (getVar 9),
    calldataCopy (pushNat 0x11e4) (eAdd (getVar 8) (pushNat 32)) (eMul (pushNat 32) (getVar 9)),
    setVar 13 (eAdd (pushNat 484) (eMul (pushNat 32) (getVar 9))),
    mstore (pushNat 0x3000) (pushNat 0),
    setVar 14 (eStaticCall eGas (eSload (pushNat vSlotSpineBridge)) (pushNat 0x1000) (getVar 13) (pushNat 0x3000) (pushNat 32)),
    require
      (eAnd (getVar 14) (eAnd (eGe eReturndataSize (pushNat 32)) (eEq (eMload (pushNat 0x3000)) (pushNat 1))))
      "InvalidCrossChainClaim()",
    setVar 10 (eSloadMap (getVar 6) vMapEscSellAsset),
    setVar 11 (eSloadMap (getVar 6) vMapEscSellAmount),
    setVar 12 (eSloadMap (getVar 10) vMapVaultLiability),
    require (eGe (getVar 12) (getVar 11)) "InsufficientVaultLiability()",
    sstoreMap (getVar 6) vMapEscStatus (pushNat 2),
    sstoreMap (getVar 6) vMapEscRefundDeadline (pushNat 0),
    sstoreMap (getVar 10) vMapVaultLiability (eSub (getVar 12) (getVar 11)),
    setVar 32 (getVar 10),
    setVar 33 (getVar 2),
    setVar 34 (getVar 11),
    .callFn vFnIdxTransferOut,
    emitEvent
      "CrossChainEscrowSettledToSolver(bytes32,address,uint128)"
      [getVar 6, getVar 2]
      [getVar 11],
    vReleaseOuterAndStop
  ]

/-- **Phase 1 (`requestOriginRefund`, `W5_09 C2`):**
    After `timestamp > expiry + finalityGracePeriod`, opens a refund challenge window
    `[timestamp, timestamp + finalityGracePeriod]` (`OPEN (1) -> REFUND_REQUESTED (4)`) without
    releasing funds yet, giving any solver with an in-flight pre-expiry target fill a full
    challenge window to call `settleOriginEscrowViaSpine` and preempt the refund! -/
evm_fn vaultRequestOriginRefund := {
  raw! vRequireInitialized;
  require_non_payable! "TransferFailed()";
  with_tmutex! vTSlotOuterMutex, "FlashLockAlreadyOpen()" => {
    require_calldata_min! 516;
    raw! (.callFn vFnIdxValidateCrossChainIntent);
    let_var intentId := getVar 47;
    let_var ownerProofRelOff := cd[pushNat 452];
    require!
      (eAnd (eGe ownerProofRelOff (pushNat 480))
        (eAnd (eLe ownerProofRelOff (pushNat 0x100000))
          (eLe (eAdd (pushNat 36) ownerProofRelOff) eCalldataSize)))
      else revert "InvalidTerms()";
    require! eEq (eSloadMap intentId vMapEscStatus) (pushNat 1) else revert "IntentNotOpen()";
    let_var grace := sload[pushNat vSlotFinalityGrace];
    let_var reclaimAfter := eAdd (eSloadMap intentId vMapEscExpiry) grace;
    require! eGt eTimestamp reclaimAfter else revert "IntentNotYetExpired()";
    let_var maker := sload_map[vMapEscMaker, intentId];
    when! eNe eCaller maker => {
      let_var reclaimDigest := keccak_pack[
        ascii: "DRGXC/RECLAIM/v1",
        b32:  sload[pushNat vSlotPoolScope],
        b32:  intentId,
        b32:  sload_map[vMapEscOwnerRoot, intentId],
        addr: maker
      ];
      let_sub! proofOk := vFnIdxVerifyProofCall (
        sload[pushNat vSlotSpendVk],
        reclaimDigest,
        eAdd (pushNat 4) ownerProofRelOff
      );
      require! proofOk else revert "UnauthorizedReclaim()";
    }
    let_var challengeDeadline := eAdd eTimestamp grace;
    sstore_map[vMapEscStatus, intentId] := pushNat 4;
    sstore_map[vMapEscRefundDeadline, intentId] := challengeDeadline;
    emit_event! "CrossChainRefundRequested(bytes32,address,uint64)"
      [intentId, maker]
      [challengeDeadline];
  }
  stop!;
}

/-- **Phase 2 (`finalizeOriginRefund` / 2-phase `reclaimExpiredCrossChainIntent`, `W5_09 C2`):**
    Completes `REFUND_REQUESTED (4) -> REFUNDED_TO_MAKER (3)` strictly after
    `timestamp > vMapEscRefundDeadline[intentId]`. Direct 1-phase refund on an `OPEN (1)` escrow
    is unconditionally refused (`RefundNotRequested()`), eliminating the async target-fill race! -/
evm_fn vaultFinalizeOriginRefund := {
  raw! vRequireInitialized;
  require_non_payable! "TransferFailed()";
  with_tmutex! vTSlotOuterMutex, "FlashLockAlreadyOpen()" => {
    require_calldata_min! 452;
    raw! (.callFn vFnIdxValidateCrossChainIntent);
    let_var intentId := getVar 47;
    let_var status := sload_map[vMapEscStatus, intentId];
    when! eEq status (pushNat 1) => {
      revert! "RefundNotRequested()";
    }
    require! eEq status (pushNat 4) else revert "IntentNotOpen()";
    let_var deadline := sload_map[vMapEscRefundDeadline, intentId];
    require! eGt eTimestamp deadline else revert "RefundChallengeWindowOpen()";
    let_var maker      := sload_map[vMapEscMaker, intentId];
    let_var sellAsset  := sload_map[vMapEscSellAsset, intentId];
    let_var sellAmount := sload_map[vMapEscSellAmount, intentId];
    let_var curLiab    := sload_map[vMapVaultLiability, sellAsset];
    require! eGe curLiab sellAmount else revert "InsufficientVaultLiability()";
    sstore_map[vMapEscStatus, intentId] := pushNat 3;
    sstore_map[vMapEscRefundDeadline, intentId] := pushNat 0;
    sstore_map[vMapVaultLiability, sellAsset] := eSub curLiab sellAmount;
    call_sub! vFnIdxTransferOut (sellAsset, maker, sellAmount);
    emit_event! "CrossChainEscrowRefundedToMaker(bytes32,address,uint128)"
      [intentId, maker]
      [sellAmount];
  }
  stop!;
}

/-- Alias preserving name for 2-phase refund finalization. -/
abbrev vaultReclaimExpiredCrossChainIntent : EvmStmt := vaultFinalizeOriginRefund

/-- View routes for `DreggFiVault` (including Cancun EIP-1153 `TLOAD`-backed `activeLocks(bytes32)`!). -/
def vaultViewRoutes : List (String × EvmStmt) := [
  ("MAX_LEAVES()", seqList [vRequireNonPayable, returnWords [pushNat vaultMaxLeaves]]),
  ("poolId()", seqList [vRequireNonPayable, returnWords [eSload (pushNat vSlotPoolId)]]),
  ("poolScope()", seqList [vRequireNonPayable, returnWords [eSload (pushNat vSlotPoolScope)]]),
  ("proofVerifier()", seqList [vRequireNonPayable, returnWords [eSload (pushNat vSlotProofVerifier)]]),
  ("spineBridge()", seqList [vRequireNonPayable, returnWords [eSload (pushNat vSlotSpineBridge)]]),
  ("spendVkDigest()", seqList [vRequireNonPayable, returnWords [eSload (pushNat vSlotSpendVk)]]),
  ("coreceiptFillVkDigest()", seqList [vRequireNonPayable, returnWords [eSload (pushNat vSlotFillVk)]]),
  ("finalityGracePeriod()", seqList [vRequireNonPayable, returnWords [eSload (pushNat vSlotFinalityGrace)]]),
  ("nextLeafIndex()", seqList [vRequireNonPayable, returnWords [eSload (pushNat vSlotNextLeafIndex)]]),
  ("currentRoot()", seqList [vRequireNonPayable, returnWords [eSload (pushNat vSlotCurrentRoot)]]),
  ("committedLeafCount()", seqList [vRequireNonPayable, returnWords [eSload (pushNat vSlotCommittedLeafCount)]]),
  ("zeroHashes(uint256)", evm_block {
    require_non_payable! "TransferFailed()";
    require_calldata_min! 36;
    let_var idx := cd[pushNat 4];
    require! eLe idx (pushNat vaultTreeDepth) else revert "InvalidTerms()";
    let_var z := pushNat 0;
    while! idx => {
      z := eQuadNodeHash z z z z;
      idx := eSub idx (pushNat 1);
    }
    return_words! [z];
  }),
  ("knownRoots(bytes32)", evm_block {
    require_non_payable! "TransferFailed()";
    require_calldata_min! 36;
    return_words! [eNe (eSloadMap (eCalldataLoad (pushNat 4)) vMapKnownRoots) (pushNat 0)];
  }),
  ("rootTimestamp(bytes32)", evm_block {
    require_non_payable! "TransferFailed()";
    require_calldata_min! 36;
    return_words! [sload_map[vMapKnownRoots, cd[pushNat 4]]];
  }),
  ("nullifiers(bytes32)", evm_block {
    require_non_payable! "TransferFailed()";
    require_calldata_min! 36;
    return_words! [sload_map[vMapNullifiers, cd[pushNat 4]]];
  }),
  ("vaultLiability(bytes32)", evm_block {
    require_non_payable! "TransferFailed()";
    require_calldata_min! 36;
    return_words! [sload_map[vMapVaultLiability, cd[pushNat 4]]];
  }),
  ("targetChainFilled(bytes32)", evm_block {
    require_non_payable! "TransferFailed()";
    require_calldata_min! 36;
    return_words! [sload_map[vMapTargetChainFilled, cd[pushNat 4]]];
  }),
  ("activeLocks(bytes32)", evm_block {
    require_non_payable! "TransferFailed()";
    require_calldata_min! 36;
    let_var lockKey := cd[pushNat 4];
    return_words! [
      tload_map[vTMapLockSolver, lockKey],
      tload_map[vTMapLockNullifier, lockKey],
      tload_map[vTMapLockSellAsset, lockKey],
      tload_map[vTMapLockBuyAsset, lockKey],
      tload_map[vTMapLockRemAfter, lockKey],
      tload_map[vTMapLockMinBuy, lockKey],
      tload_map[vTMapLockReceivePrecommit, lockKey],
      tload_map[vTMapLockOrderOwnerRoot, lockKey],
      tload_map[vTMapLockTermsHash, lockKey],
      tload_map[vTMapLockFillTag, lockKey],
      tload_map[vTMapLockBusPortCommit, lockKey],
      tload_map[vTMapLockOpen, lockKey]
    ];
  }),
  ("refundDeadlines(bytes32)", evm_block {
    require_non_payable! "TransferFailed()";
    require_calldata_min! 36;
    return_words! [sload_map[vMapEscRefundDeadline, cd[pushNat 4]]];
  }),
  ("crossChainEscrows(bytes32)", evm_block {
    require_non_payable! "TransferFailed()";
    require_calldata_min! 36;
    let_var intentId := cd[pushNat 4];
    return_words! [
      sload_map[vMapEscMaker, intentId],
      sload_map[vMapEscSellAsset, intentId],
      sload_map[vMapEscSellAmount, intentId],
      sload_map[vMapEscExpiry, intentId],
      sload_map[vMapEscTargetScope, intentId],
      sload_map[vMapEscFillKey, intentId],
      sload_map[vMapEscOwnerRoot, intentId],
      sload_map[vMapEscBusLo, intentId],
      sload_map[vMapEscBusHi, intentId],
      sload_map[vMapEscStatus, intentId]
    ];
  })
]

end Dreggference.Evm
