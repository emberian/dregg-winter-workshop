-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.DreggFiVaultHelpers

/-!
# `DreggFiVault` Cross-Chain CoReceipt Settlement & View Entrypoints

Implements `escrowCrossChainIntent`, `fillCrossChainIntentOnTarget` (hardened with `REVIEW_08`
`L-226` unconditional `targetProceedsCm` verification and `L-228` `uint128` overflow check),
`settleOriginEscrowViaSpine`, `reclaimExpiredCrossChainIntent`, and ABI view getters.
-/

namespace Dreggference.Evm

set_option autoImplicit false

open EvmDsl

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
def vaultEscrowCrossChainIntent : EvmStmt :=
  seqList [
    vRequireInitialized,
    vAcquireOuterMutex,
    requireCalldataMin 452,
    validateCrossChainTermsAbiAt 4 1,
    setVar 2 (eSload (pushNat vSlotPoolScope)),
    require
      (eAnd (eEq (eCalldataLoad (pushNat 4)) (getVar 2))
        (eNe (eCalldataLoad (pushNat 36)) (getVar 2)))
      "ScopeMismatch()",
    require
      (eAnd (eNe (eCalldataLoad (pushNat 36)) (pushNat 0))
        (eAnd (eNe (eCalldataLoad (pushNat 132)) (pushNat 0))
          (eNe (eCalldataLoad (pushNat 196)) (pushNat 0))))
      "InvalidTerms()",
    setVar 3 (eCalldataLoad (pushNat 68)),  -- originNullifier
    require (eNe (getVar 3) (pushNat 0)) "ZeroNullifier()",
    require (eIsZero (eSloadMap (getVar 3) vMapNullifiers)) "NullifierAlreadySpent()",
    setVar 4 (eCalldataLoad (pushNat 324)), -- expiryTimestamp
    require (eGt (getVar 4) eTimestamp) "OrderExpired()",
    setVar 5 (eCrossChainIntentIdAt 4),     -- intentId
    require (eIsZero (eSloadMap (getVar 5) vMapEscStatus)) "IntentAlreadyExists()",
    setVar 6 (eCalldataLoad (pushNat 100)), -- sellAsset
    setVar 7 (eCalldataLoad (pushNat 132)), -- sellAmount
    ifThenElse (eIsZero (getVar 6))
      (seqList [
        require (eEq eCallvalue (getVar 7)) "ZeroAmount()",
        setVar 8 (getVar 7)
      ])
      (seqList [
        vRequireNonPayable,
        require (eIsZero (eShr (getVar 6) (pushNat 160))) "InvalidTerms()",
        setVar 32 (getVar 6),
        setVar 33 eCaller,
        setVar 34 (getVar 7),
        .callFn vFnIdxPullErc20Exact,
        setVar 8 (getVar 47)
      ]),
    sstoreMap (getVar 3) vMapNullifiers (pushNat 1),
    setVar 9 (eAdd (eSloadMap (getVar 6) vMapVaultLiability) (getVar 8)),
    require (eIsZero (eShr (getVar 9) (pushNat 128))) "InvalidTerms()",
    sstoreMap (getVar 6) vMapVaultLiability (getVar 9),
    setVar 10 (eCrossChainFillKey (getVar 5) (eCalldataLoad (pushNat 36))),
    sstoreMap (getVar 5) vMapEscMaker       eCaller,
    sstoreMap (getVar 5) vMapEscSellAsset   (getVar 6),
    sstoreMap (getVar 5) vMapEscSellAmount  (getVar 8),
    sstoreMap (getVar 5) vMapEscExpiry      (getVar 4),
    sstoreMap (getVar 5) vMapEscTargetScope (eCalldataLoad (pushNat 36)),
    sstoreMap (getVar 5) vMapEscFillKey     (getVar 10),
    sstoreMap (getVar 5) vMapEscOwnerRoot   (eCalldataLoad (pushNat 260)),
    sstoreMap (getVar 5) vMapEscBusLo       (eCalldataLoad (pushNat 356)),
    sstoreMap (getVar 5) vMapEscBusHi       (eCalldataLoad (pushNat 388)),
    sstoreMap (getVar 5) vMapEscStatus      (pushNat 1),
    emitEvent
      "CrossChainIntentEscrowed(bytes32,bytes32,bytes32,bytes32,uint128,uint64)"
      [getVar 5, getVar 3, eCalldataLoad (pushNat 36)]
      [getVar 6, getVar 8, getVar 4],
    vReleaseOuterAndReturn [getVar 5]
  ]

/-- `fillCrossChainIntentOnTarget(CrossChainCoReceiptTerms,uint128,address)` (`11d46fda`). -/
def vaultFillCrossChainIntentOnTarget : EvmStmt :=
  seqList [
    vRequireInitialized,
    vAcquireOuterMutex,
    requireCalldataMin 516,
    validateCrossChainTermsAbiAt 4 1,
    decodeAbiUintToVar 128 (pushNat 452) 2, -- buyDelivered
    decodeAbiUintToVar 160 (pushNat 484) 3, -- solverOriginRecipient
    setVar 4 (eSload (pushNat vSlotPoolScope)),
    require (eEq (eCalldataLoad (pushNat 36)) (getVar 4)) "ScopeMismatch()",
    require (eLe eTimestamp (eCalldataLoad (pushNat 324))) "OrderExpired()",
    setVar 5 (eCalldataLoad (pushNat 196)), -- minBuyAmount
    whenDo (eLt (getVar 2) (getVar 5))
      (revertErr2 "ShortfallBuyDelivered(uint128,uint128)" (getVar 2) (getVar 5)),
    setVar 6 (eCrossChainIntentIdAt 4),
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
    emitEvent
      "CrossChainIntentFilledOnTarget(bytes32,bytes32,bytes32,address,uint128,bytes32,uint64)"
      [getVar 6, getVar 7, eCalldataLoad (pushNat 4)]
      [getVar 3, getVar 9, getVar 11, eTimestamp],
    vReleaseOuterAndReturn [getVar 6, getVar 7, getVar 11]
  ]

/-- `settleOriginEscrowViaSpine(CrossChainCoReceiptTerms,OutboxPayoutClaim,uint256,bytes32[])` (`bc4aa67c`). -/
def vaultSettleOriginEscrowViaSpine : EvmStmt :=
  seqList [
    vRequireInitialized,
    vRequireNonPayable,
    vAcquireOuterMutex,
    requireCalldataMin 932,
    validateCrossChainTermsAbiAt 4 1,
    -- Validate OutboxPayoutClaim ABI padding at offset 452
    decodeAbiUintToVar 160      (pushNat 644) 2, -- claim.recipient
    decodeAbiUintToVar 128      (pushNat 676) 3, -- claim.amount
    decodeAbiUintToVar 64       (pushNat 740) 4, -- claim.fillTimestamp
    decodeAbiFixedBytesToVar 16 (pushNat 804) 5, -- claim.drglinkBusCommitHi
    setVar 6 (eCrossChainIntentIdAt 4),
    require (eEq (eSloadMap (getVar 6) vMapEscStatus) (pushNat 1)) "IntentNotOpen()",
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

/-- `reclaimExpiredCrossChainIntent(CrossChainCoReceiptTerms,bytes)` (`2a2ffcc1`). -/
def vaultReclaimExpiredCrossChainIntent : EvmStmt :=
  seqList [
    vRequireInitialized,
    vRequireNonPayable,
    vAcquireOuterMutex,
    requireCalldataMin 516,
    validateCrossChainTermsAbiAt 4 1,
    setVar 2 (eCalldataLoad (pushNat 452)), -- ownerProofRelOff
    require
      (eAnd (eGe (getVar 2) (pushNat 480))
        (eAnd (eLe (getVar 2) (pushNat 0x100000))
          (eLe (eAdd (pushNat 36) (getVar 2)) eCalldataSize)))
      "InvalidTerms()",
    setVar 3 (eCrossChainIntentIdAt 4),
    require (eEq (eSloadMap (getVar 3) vMapEscStatus) (pushNat 1)) "IntentNotOpen()",
    setVar 4 (eAdd (eSloadMap (getVar 3) vMapEscExpiry) (eSload (pushNat vSlotFinalityGrace))),
    require (eGt eTimestamp (getVar 4)) "IntentNotYetExpired()",
    -- REVIEW_08 H-2: escrow status (checked OPEN above) is the sole settle/refund mutual exclusion;
    -- the bridge keeps no consumable per-intent state.
    setVar 6 (eSloadMap (getVar 3) vMapEscMaker),
    whenDo (eNe eCaller (getVar 6)) (seqList [
      setVar 7 (eKeccakPacked [
        .ascii "DRGXC/RECLAIM/v1",
        .b32  (eSload (pushNat vSlotPoolScope)),
        .b32  (getVar 3),
        .b32  (eSloadMap (getVar 3) vMapEscOwnerRoot),
        .addr (getVar 6)
      ]),
      setVar 32 (eSload (pushNat vSlotSpendVk)),
      setVar 33 (getVar 7),
      setVar 34 (eAdd (pushNat 4) (getVar 2)),
      .callFn vFnIdxVerifyProofCall,
      require (getVar 47) "UnauthorizedReclaim()"
    ]),
    setVar 8 (eSloadMap (getVar 3) vMapEscSellAsset),
    setVar 9 (eSloadMap (getVar 3) vMapEscSellAmount),
    setVar 10 (eSloadMap (getVar 8) vMapVaultLiability),
    require (eGe (getVar 10) (getVar 9)) "InsufficientVaultLiability()",
    sstoreMap (getVar 3) vMapEscStatus (pushNat 3),
    sstoreMap (getVar 8) vMapVaultLiability (eSub (getVar 10) (getVar 9)),
    setVar 32 (getVar 8),
    setVar 33 (getVar 6),
    setVar 34 (getVar 9),
    .callFn vFnIdxTransferOut,
    emitEvent
      "CrossChainEscrowRefundedToMaker(bytes32,address,uint128)"
      [getVar 3, getVar 6]
      [getVar 9],
    vReleaseOuterAndStop
  ]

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
  ("zeroHashes(uint256)", seqList [
    vRequireNonPayable, requireCalldataMin 36,
    setVar 1 (eCalldataLoad (pushNat 4)),
    require (eLe (getVar 1) (pushNat 12)) "InvalidTerms()",
    returnWords [eSload (eAdd (pushNat vSlotZeroHashesBase) (getVar 1))]
  ]),
  ("knownRoots(bytes32)", seqList [
    vRequireNonPayable, requireCalldataMin 36,
    returnWords [eSloadMap (eCalldataLoad (pushNat 4)) vMapKnownRoots]
  ]),
  ("nullifiers(bytes32)", seqList [
    vRequireNonPayable, requireCalldataMin 36,
    returnWords [eSloadMap (eCalldataLoad (pushNat 4)) vMapNullifiers]
  ]),
  ("vaultLiability(bytes32)", seqList [
    vRequireNonPayable, requireCalldataMin 36,
    returnWords [eSloadMap (eCalldataLoad (pushNat 4)) vMapVaultLiability]
  ]),
  ("targetChainFilled(bytes32)", seqList [
    vRequireNonPayable, requireCalldataMin 36,
    returnWords [eSloadMap (eCalldataLoad (pushNat 4)) vMapTargetChainFilled]
  ]),
  ("activeLocks(bytes32)", seqList [
    vRequireNonPayable, requireCalldataMin 36,
    setVar 1 (eCalldataLoad (pushNat 4)),
    returnWords [
      eTloadMap (getVar 1) vTMapLockSolver,
      eTloadMap (getVar 1) vTMapLockNullifier,
      eTloadMap (getVar 1) vTMapLockSellAsset,
      eTloadMap (getVar 1) vTMapLockBuyAsset,
      eTloadMap (getVar 1) vTMapLockRemAfter,
      eTloadMap (getVar 1) vTMapLockMinBuy,
      eTloadMap (getVar 1) vTMapLockReceivePrecommit,
      eTloadMap (getVar 1) vTMapLockOrderOwnerRoot,
      eTloadMap (getVar 1) vTMapLockTermsHash,
      eTloadMap (getVar 1) vTMapLockFillTag,
      eTloadMap (getVar 1) vTMapLockBusPortCommit,
      eTloadMap (getVar 1) vTMapLockOpen
    ]
  ]),
  ("crossChainEscrows(bytes32)", seqList [
    vRequireNonPayable, requireCalldataMin 36,
    setVar 1 (eCalldataLoad (pushNat 4)),
    returnWords [
      eSloadMap (getVar 1) vMapEscMaker,
      eSloadMap (getVar 1) vMapEscSellAsset,
      eSloadMap (getVar 1) vMapEscSellAmount,
      eSloadMap (getVar 1) vMapEscExpiry,
      eSloadMap (getVar 1) vMapEscTargetScope,
      eSloadMap (getVar 1) vMapEscFillKey,
      eSloadMap (getVar 1) vMapEscOwnerRoot,
      eSloadMap (getVar 1) vMapEscBusLo,
      eSloadMap (getVar 1) vMapEscBusHi,
      eSloadMap (getVar 1) vMapEscStatus
    ]
  ])
]

end Dreggference.Evm
