-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.DreggFiVaultCrossChain

/-!
# Single-Source Cancun EIP-1153 `TSTORE` `DreggFiVault` (`Dreggference.Evm.DreggFiVault`)

Authors the complete `DreggFiVault` contract single-source in Lean 4 structured `EvmDsl` (zero `.sol`,
zero `solc`), upgrading the 12-field `FlashFillLock` (`activeLocks`) and dual reentrancy guards from
persistent `SSTORE` (~240,000 gas) to Cancun EIP-1153 `TLOAD`/`TSTORE` (~1,200 gas).
-/

namespace Dreggference.Evm

set_option autoImplicit false

open EvmDsl

/-- `initialize(bytes32,address,address,bytes32,bytes32,uint64)` — write-once deployment initializer. -/
def vaultInitialize : EvmStmt :=
  seqList [
    vRequireNonPayable,
    requireCalldataMin 196,
    require (eIsZero (eSload (pushNat vSlotInit))) "InvalidConfig()",
    setVar 1 (eCalldataLoad (pushNat 4)),      -- _poolId
    decodeAbiUintToVar 160 (pushNat 36)  2,    -- _proofVerifier
    decodeAbiUintToVar 160 (pushNat 68)  3,    -- _spineBridge
    setVar 4 (eCalldataLoad (pushNat 100)),    -- _spendVkDigest
    setVar 5 (eCalldataLoad (pushNat 132)),    -- _coreceiptFillVkDigest
    decodeAbiUintToVar 64  (pushNat 164) 6,    -- _finalityGracePeriod
    whenDo
      (eOr (eIsZero (getVar 1))
        (eOr (eIsZero (getVar 2))
          (eOr (eIsZero (getVar 3))
            (eOr (eIsZero (getVar 4))
              (eOr (eIsZero (getVar 5))
                (eEq (getVar 4) (getVar 5)))))))
      (revertErr "InvalidConfig()"),
    sstore (pushNat vSlotInit)          (pushNat 1),
    sstore (pushNat vSlotPoolId)        (getVar 1),
    sstore (pushNat vSlotPoolScope)     (eEvmPoolScope eChainId eAddress (getVar 1)),
    sstore (pushNat vSlotProofVerifier) (getVar 2),
    sstore (pushNat vSlotSpineBridge)   (getVar 3),
    sstore (pushNat vSlotSpendVk)       (getVar 4),
    sstore (pushNat vSlotFillVk)        (getVar 5),
    sstore (pushNat vSlotFinalityGrace) (getVar 6),
    -- Compute 4-ary empty-tree zeroHashes[0..12]
    setVar 7 (pushNat 0),
    sstore (pushNat vSlotZeroHashesBase) (pushNat 0),
    setVar 8 (pushNat 1),
    whileDo (eLe (getVar 8) (pushNat 12)) (seqList [
      setVar 7 (eQuadNodeHash (getVar 7) (getVar 7) (getVar 7) (getVar 7)),
      sstore (eAdd (pushNat vSlotZeroHashesBase) (getVar 8)) (getVar 7),
      setVar 8 (eAdd (getVar 8) (pushNat 1))
    ]),
    sstore (pushNat vSlotCurrentRoot) (getVar 7),
    sstoreMap (getVar 7) vMapKnownRoots (pushNat 1),
    stopOk
  ]

/-- `depositEth(bytes32,bytes32,bytes24)` (`1e80585e`). -/
def vaultDepositEth : EvmStmt :=
  seqList [
    vRequireInitialized,
    vAcquireOuterMutex,
    requireCalldataMin 100,
    setVar 1 (eCalldataLoad (pushNat 4)),      -- ownerRoot
    setVar 2 (eCalldataLoad (pushNat 36)),     -- appTag
    decodeAbiFixedBytesToVar 24 (pushNat 68) 3, -- salt (left-aligned bytes24)
    whenDo (eOr (eIsZero eCallvalue) (eNe (eShr eCallvalue (pushNat 128)) (pushNat 0)))
      (revertErr "ZeroAmount()"),
    setVar 4 (eNoteCommitment (pushNat 0) eCallvalue (getVar 1) (getVar 2) (getVar 3)),
    setVar 5 (eAdd (eSloadMap (pushNat 0) vMapVaultLiability) eCallvalue),
    require (eIsZero (eShr (getVar 5) (pushNat 128))) "ZeroAmount()",
    sstoreMap (pushNat 0) vMapVaultLiability (getVar 5),
    setVar 32 (getVar 4),
    .callFn vFnIdxInsertLeaf,
    setVar 6 (getVar 47),
    emitEvent "ShieldedDeposit(bytes32,uint128,uint32,bytes32)"
      [pushNat 0, getVar 6, getVar 4]
      [eCallvalue],
    vReleaseOuterAndReturn [getVar 6, getVar 4]
  ]

/-- `depositErc20(address,uint128,bytes32,bytes32,bytes24)` (`919d990c`). -/
def vaultDepositErc20 : EvmStmt :=
  seqList [
    vRequireInitialized,
    vRequireNonPayable,
    vAcquireOuterMutex,
    requireCalldataMin 164,
    decodeAbiUintToVar 160      (pushNat 4)   1, -- token
    decodeAbiUintToVar 128      (pushNat 36)  2, -- amount
    setVar 3 (eCalldataLoad     (pushNat 68)),   -- ownerRoot
    setVar 4 (eCalldataLoad     (pushNat 100)),  -- appTag
    decodeAbiFixedBytesToVar 24 (pushNat 132) 5, -- salt
    whenDo (eOr (eIsZero (getVar 1)) (eIsZero (getVar 2))) (revertErr "ZeroAmount()"),
    setVar 32 (getVar 1),
    setVar 33 eCaller,
    setVar 34 (getVar 2),
    .callFn vFnIdxPullErc20Exact,
    setVar 6 (getVar 47), -- received
    setVar 7 (eNoteCommitment (getVar 1) (getVar 6) (getVar 3) (getVar 4) (getVar 5)),
    setVar 8 (eAdd (eSloadMap (getVar 1) vMapVaultLiability) (getVar 6)),
    require (eIsZero (eShr (getVar 8) (pushNat 128))) "ZeroAmount()",
    sstoreMap (getVar 1) vMapVaultLiability (getVar 8),
    setVar 32 (getVar 7),
    .callFn vFnIdxInsertLeaf,
    setVar 9 (getVar 47),
    emitEvent "ShieldedDeposit(bytes32,uint128,uint32,bytes32)"
      [getVar 1, getVar 9, getVar 7]
      [getVar 6],
    vReleaseOuterAndReturn [getVar 9, getVar 7]
  ]

/-- Compute `spendStatementsRoot` for `SpendParams` at calldata byte `4` (`320` B). -/
def eSpendStatementsRootAt4 : EvmStmt :=
  eKeccakPacked [
    .ascii "DRGPOOL5/EVM/SPEND/v1",
    .b32  (eSload (pushNat vSlotPoolScope)),
    .b32  (eCalldataLoad (pushNat 4)),   -- poolRoot
    .b32  (eCalldataLoad (pushNat 36)),  -- nf0
    .b32  (eCalldataLoad (pushNat 68)),  -- nf1
    .b32  (eCalldataLoad (pushNat 100)), -- cmOut[0]
    .b32  (eCalldataLoad (pushNat 132)), -- cmOut[1]
    .b32  (eCalldataLoad (pushNat 164)), -- cmOut[2]
    .b32  (eCalldataLoad (pushNat 196)), -- pubAsset
    .u128 (eCalldataLoad (pushNat 228)), -- pubOut
    .addr (eCalldataLoad (pushNat 260)), -- recipient
    .b32  (eCalldataLoad (pushNat 292))  -- memoHash
  ]

/-- `spendPrivate(SpendParams,bytes)` (`5db45e00`). -/
def vaultSpendPrivate : EvmStmt :=
  seqList [
    vRequireInitialized,
    vRequireNonPayable,
    vAcquireOuterMutex,
    requireCalldataMin 388,
    decodeAbiUintToVar 128 (pushNat 228) 1, -- pubOut
    decodeAbiUintToVar 160 (pushNat 260) 2, -- recipient
    setVar 3 (eCalldataLoad (pushNat 324)), -- proofRelOff
    require
      (eAnd (eGe (getVar 3) (pushNat 352))
        (eAnd (eLe (getVar 3) (pushNat 0x100000))
          (eLe (eAdd (pushNat 36) (getVar 3)) eCalldataSize)))
      "InvalidTerms()",
    require (eNe (eSloadMap (eCalldataLoad (pushNat 4)) vMapKnownRoots) (pushNat 0)) "UnknownRoot()",
    setVar 4 (eCalldataLoad (pushNat 36)), -- nf0
    setVar 5 (eCalldataLoad (pushNat 68)), -- nf1
    whenDo (eOr (eIsZero (getVar 4)) (eIsZero (getVar 5))) (revertErr "ZeroNullifier()"),
    whenDo (eEq (getVar 4) (getVar 5)) (revertErr "DuplicateNullifier()"),
    whenDo
      (eOr (eNe (eSloadMap (getVar 4) vMapNullifiers) (pushNat 0))
        (eNe (eSloadMap (getVar 5) vMapNullifiers) (pushNat 0)))
      (revertErr "NullifierAlreadySpent()"),
    setVar 32 (eSload (pushNat vSlotSpendVk)),
    setVar 33 eSpendStatementsRootAt4,
    setVar 34 (eAdd (pushNat 4) (getVar 3)),
    .callFn vFnIdxVerifyProofCall,
    require (getVar 47) "InvalidProof()",
    sstoreMap (getVar 4) vMapNullifiers (pushNat 1),
    sstoreMap (getVar 5) vMapNullifiers (pushNat 1),
    whenDo (eNe (eCalldataLoad (pushNat 100)) (pushNat 0))
      (seqList [setVar 32 (eCalldataLoad (pushNat 100)), .callFn vFnIdxInsertLeaf]),
    whenDo (eNe (eCalldataLoad (pushNat 132)) (pushNat 0))
      (seqList [setVar 32 (eCalldataLoad (pushNat 132)), .callFn vFnIdxInsertLeaf]),
    whenDo (eNe (eCalldataLoad (pushNat 164)) (pushNat 0))
      (seqList [setVar 32 (eCalldataLoad (pushNat 164)), .callFn vFnIdxInsertLeaf]),
    setVar 6 (eCalldataLoad (pushNat 196)), -- pubAsset
    whenDo (eGt (getVar 1) (pushNat 0)) (seqList [
      setVar 7 (eSloadMap (getVar 6) vMapVaultLiability),
      require (eGe (getVar 7) (getVar 1)) "InsufficientVaultLiability()",
      sstoreMap (getVar 6) vMapVaultLiability (eSub (getVar 7) (getVar 1)),
      setVar 32 (getVar 6),
      setVar 33 (getVar 2),
      setVar 34 (getVar 1),
      .callFn vFnIdxTransferOut
    ]),
    emitEvent "ShieldedSpend(bytes32,bytes32,bytes32,uint128,address)"
      [getVar 4, getVar 5, getVar 6]
      [getVar 1, getVar 2],
    vReleaseOuterAndStop
  ]

/-- Compute `flashFillStatementsRoot` for `FlashFillParams` at byte `4` (`608` B; `terms` at `68`). -/
def eFlashFillStatementsRootAt4 (termsHash minBuyReq solver : EvmStmt) : EvmStmt :=
  eKeccakPacked [
    .ascii "DRGCOREC/EVM/FILL/v1",
    .b32  (eSload (pushNat vSlotPoolScope)),
    .b32  (eCalldataLoad (pushNat 4)),   -- poolRoot
    .b32  (eCalldataLoad (pushNat 36)),  -- nullifier
    .b32  termsHash,
    .u128 (eCalldataLoad (pushNat 484)), -- remSellBefore
    .u128 (eCalldataLoad (pushNat 516)), -- soldAmount
    .u128 minBuyReq,
    .b32  (eCalldataLoad (pushNat 548)), -- orderOwnerRoot
    .b32  (eCalldataLoad (pushNat 580)), -- fillTag
    .addr solver
  ]

/-- `flashBeginCoReceiptFill(FlashFillParams,bytes,address,bytes)` (`30ea47ef`) — Cancun EIP-1153 `TSTORE`! -/
def vaultFlashBeginCoReceiptFill : EvmStmt :=
  seqList [
    vRequireInitialized,
    vRequireNonPayable,
    vAcquireOuterMutex,
    requireCalldataMin 740,
    validateLocalTermsAbiAt 68 1,
    decodeAbiUintToVar 128 (pushNat 484) 2, -- remSellBefore
    decodeAbiUintToVar 128 (pushNat 516) 3, -- soldAmount
    setVar 4 (eCalldataLoad (pushNat 612)), -- proofRelOff
    decodeAbiUintToVar 160 (pushNat 644) 5, -- solver
    setVar 6 (eCalldataLoad (pushNat 676)), -- solverDataRelOff
    require
      (eAnd (eGe (getVar 4) (pushNat 704))
        (eAnd (eLe (getVar 4) (pushNat 0x100000))
          (eAnd (eGe (getVar 6) (pushNat 704))
            (eAnd (eLe (getVar 6) (pushNat 0x100000))
              (eLe (eAdd (pushNat 36) (getVar 6)) eCalldataSize)))))
      "InvalidTerms()",
    require (eNe (eSloadMap (eCalldataLoad (pushNat 4)) vMapKnownRoots) (pushNat 0)) "UnknownRoot()",
    setVar 7 (eCalldataLoad (pushNat 36)), -- nullifier
    require (eNe (getVar 7) (pushNat 0)) "ZeroNullifier()",
    require (eIsZero (eSloadMap (getVar 7) vMapNullifiers)) "NullifierAlreadySpent()",
    whenDo (eOr (eIsZero (getVar 2)) (eGt (getVar 2) (eCalldataLoad (pushNat 132))))
      (revertErr "InvalidFillAmount()"),
    whenDo (eOr (eIsZero (getVar 3)) (eGt (getVar 3) (getVar 2)))
      (revertErr "InvalidFillAmount()"),
    whenDo (eAnd (eLt (getVar 3) (getVar 2)) (eLt (getVar 3) (eCalldataLoad (pushNat 324))))
      (revertErr "BelowMinLot()"),
    computeMinBuyForFillAt 68 (getVar 3) eTimestamp 8, -- var 8 = minBuyRequired
    setVar 9 (eLocalCoReceiptAppTagAt 68),             -- var 9 = termsHash
    setVar 32 (eSload (pushNat vSlotFillVk)),
    setVar 33 (eFlashFillStatementsRootAt4 (getVar 9) (getVar 8) (getVar 5)),
    setVar 34 (eAdd (pushNat 4) (getVar 4)),
    .callFn vFnIdxVerifyProofCall,
    require (getVar 47) "InvalidProof()",
    setVar 10 (eFlashLockKey (eSload (pushNat vSlotPoolScope)) (getVar 7)), -- lockKey
    require (eIsZero (eTloadMap (getVar 10) vTMapLockOpen)) "FlashLockAlreadyOpen()",
    sstoreMap (getVar 7) vMapNullifiers (pushNat 1),
    setVar 11 (eCalldataLoad (pushNat 68)), -- sellAsset
    setVar 12 (eSloadMap (getVar 11) vMapVaultLiability),
    require (eGe (getVar 12) (getVar 3)) "InsufficientVaultLiability()",
    sstoreMap (getVar 11) vMapVaultLiability (eSub (getVar 12) (getVar 3)),
    -- Write 13-slot FlashFillLock to Cancun EIP-1153 transient storage (100 gas/slot vs 20,000 gas!)
    tstoreMap (getVar 10) vTMapLockSolver           (getVar 5),
    tstoreMap (getVar 10) vTMapLockNullifier        (getVar 7),
    tstoreMap (getVar 10) vTMapLockSellAsset        (getVar 11),
    tstoreMap (getVar 10) vTMapLockBuyAsset         (eCalldataLoad (pushNat 100)),
    tstoreMap (getVar 10) vTMapLockRemAfter         (eSub (getVar 2) (getVar 3)),
    tstoreMap (getVar 10) vTMapLockMinBuy           (getVar 8),
    tstoreMap (getVar 10) vTMapLockReceivePrecommit (eCalldataLoad (pushNat 356)),
    tstoreMap (getVar 10) vTMapLockOrderOwnerRoot   (eCalldataLoad (pushNat 548)),
    tstoreMap (getVar 10) vTMapLockTermsHash        (getVar 9),
    tstoreMap (getVar 10) vTMapLockFillTag          (eCalldataLoad (pushNat 580)),
    tstoreMap (getVar 10) vTMapLockBusPortCommit    (eCalldataLoad (pushNat 420)),
    tstoreMap (getVar 10) vTMapLockOpen             (pushNat 1),
    tstoreMap (getVar 10) vTMapLockSoldAmount       (getVar 3),
    -- Flash-deliver ERC-20 if non-native (native ETH rides on callback value!)
    ifThenElse (eIsZero (getVar 11))
      (setVar 13 (getVar 3))
      (seqList [
        setVar 32 (getVar 11),
        setVar 33 (getVar 5),
        setVar 34 (getVar 3),
        .callFn vFnIdxTransferOut,
        setVar 13 (pushNat 0)
      ]),
    -- Invoke solver.onDreggFiFlashFill(lockKey, sellAsset, soldAmount, buyAsset, minBuyRequired, solverData)
    setVar 14 (eAdd (pushNat 4) (getVar 6)), -- solverDataLenOff
    setVar 15 (eCalldataLoad (getVar 14)),   -- solverDataLen
    require
      (eAnd (eLe (getVar 15) (pushNat 0x1800))
        (eLe (eAdd (eAdd (getVar 14) (pushNat 32)) (getVar 15)) eCalldataSize))
      "InvalidTerms()",
    mstore (pushNat 0x1000)
      (pushWord (abiSelectorLeftWord "onDreggFiFlashFill(bytes32,bytes32,uint128,bytes32,uint128,bytes)")),
    mstore (pushNat 0x1004) (getVar 10),
    mstore (pushNat 0x1024) (getVar 11),
    mstore (pushNat 0x1044) (getVar 3),
    mstore (pushNat 0x1064) (eCalldataLoad (pushNat 100)),
    mstore (pushNat 0x1084) (getVar 8),
    mstore (pushNat 0x10a4) (pushNat 192),
    mstore (pushNat 0x10c4) (getVar 15),
    mstore (eAdd (pushNat 0x10e4) (getVar 15)) (pushNat 0),
    calldataCopy (pushNat 0x10e4) (eAdd (getVar 14) (pushNat 32)) (getVar 15),
    setVar 16 (eAdd (pushNat 228) (eMul (pushNat 32) (eDiv (eAdd (getVar 15) (pushNat 31)) (pushNat 32)))),
    setVar 17 (eCall eGas (getVar 5) (getVar 13) (pushNat 0x1000) (getVar 16) (pushNat 0x3000) (pushNat 0)),
    bubbleRevertIfZero 17,
    -- Atomic invariant: solver callback MUST have settled and closed the TSTORE lock!
    require (eIsZero (eTloadMap (getVar 10) vTMapLockOpen)) "UnsettledFlashFill()",
    vReleaseOuterAndReturn [getVar 10]
  ]

/-- `flashSettleCoReceiptFill(bytes32,uint128)` (`f106ed79`) — closes EIP-1153 `TSTORE` lock! -/
def vaultFlashSettleCoReceiptFill : EvmStmt :=
  seqList [
    vRequireInitialized,
    require (eIsZero (eTload (pushNat vTSlotSettleMutex))) "FlashLockNotOpen()",
    tstore (pushNat vTSlotSettleMutex) (pushNat 1),
    requireCalldataMin 68,
    setVar 1 (eCalldataLoad (pushNat 4)),    -- lockKey
    decodeAbiUintToVar 128 (pushNat 36) 2,   -- buyDelivered
    require (eEq (eTloadMap (getVar 1) vTMapLockOpen) (pushNat 1)) "FlashLockNotOpen()",
    setVar 3 (eTloadMap (getVar 1) vTMapLockSolver),
    require (eEq eCaller (getVar 3)) "UnauthorizedSolver()",
    setVar 4 (eTloadMap (getVar 1) vTMapLockMinBuy),
    whenDo (eLt (getVar 2) (getVar 4))
      (revertErr2 "ShortfallBuyDelivered(uint128,uint128)" (getVar 2) (getVar 4)),
    -- Snapshot lock fields into locals & wipe TSTORE lock BEFORE _pullErc20Exact (REVIEW_08 M-5!)
    setVar 5  (eTloadMap (getVar 1) vTMapLockNullifier),
    setVar 6  (eTloadMap (getVar 1) vTMapLockSellAsset),
    setVar 7  (eTloadMap (getVar 1) vTMapLockBuyAsset),
    setVar 8  (eTloadMap (getVar 1) vTMapLockRemAfter),
    setVar 9  (eTloadMap (getVar 1) vTMapLockReceivePrecommit),
    setVar 10 (eTloadMap (getVar 1) vTMapLockOrderOwnerRoot),
    setVar 11 (eTloadMap (getVar 1) vTMapLockTermsHash),
    setVar 12 (eTloadMap (getVar 1) vTMapLockFillTag),
    setVar 13 (eTloadMap (getVar 1) vTMapLockSoldAmount),
    tstoreMap (getVar 1) vTMapLockOpen             (pushNat 0),
    tstoreMap (getVar 1) vTMapLockSolver           (pushNat 0),
    tstoreMap (getVar 1) vTMapLockNullifier        (pushNat 0),
    tstoreMap (getVar 1) vTMapLockSellAsset        (pushNat 0),
    tstoreMap (getVar 1) vTMapLockBuyAsset         (pushNat 0),
    tstoreMap (getVar 1) vTMapLockRemAfter         (pushNat 0),
    tstoreMap (getVar 1) vTMapLockMinBuy           (pushNat 0),
    tstoreMap (getVar 1) vTMapLockReceivePrecommit (pushNat 0),
    tstoreMap (getVar 1) vTMapLockOrderOwnerRoot   (pushNat 0),
    tstoreMap (getVar 1) vTMapLockTermsHash        (pushNat 0),
    tstoreMap (getVar 1) vTMapLockFillTag          (pushNat 0),
    tstoreMap (getVar 1) vTMapLockBusPortCommit    (pushNat 0),
    tstoreMap (getVar 1) vTMapLockSoldAmount       (pushNat 0),
    ifThenElse (eIsZero (getVar 7))
      (seqList [
        require (eIsZero (eShr eCallvalue (pushNat 128))) "InvalidFillAmount()",
        whenDo (eLt eCallvalue (getVar 2))
          (revertErr2 "ShortfallBuyDelivered(uint128,uint128)" eCallvalue (getVar 2)),
        setVar 14 eCallvalue
      ])
      (seqList [
        vRequireNonPayable,
        require (eIsZero (eShr (getVar 7) (pushNat 160))) "TransferFailed()",
        setVar 32 (getVar 7),
        setVar 33 eCaller,
        setVar 34 (getVar 2),
        .callFn vFnIdxPullErc20Exact,
        setVar 14 (getVar 47)
      ]),
    whenDo (eLt (getVar 14) (getVar 4))
      (revertErr2 "ShortfallBuyDelivered(uint128,uint128)" (getVar 14) (getVar 4)),
    setVar 15 (eAdd (eSloadMap (getVar 7) vMapVaultLiability) (getVar 14)),
    require (eIsZero (eShr (getVar 15) (pushNat 128))) "InvalidFillAmount()",
    sstoreMap (getVar 7) vMapVaultLiability (getVar 15),
    setVar 16 (eSload (pushNat vSlotPoolScope)),
    setVar 17 (eDeriveProceedsSalt (getVar 12) (getVar 5) (getVar 16)),
    setVar 18 (eNoteCommitment (getVar 7) (getVar 14) (getVar 9) (pushNat 0) (getVar 17)),
    setVar 32 (getVar 18),
    .callFn vFnIdxInsertLeaf,
    ifThenElse (eGt (getVar 8) (pushNat 0))
      (seqList [
        setVar 19 (eDeriveRemainderSalt (getVar 5) (getVar 8) (getVar 16)),
        setVar 20 (eNoteCommitment (getVar 6) (getVar 8) (getVar 10) (getVar 11) (getVar 19)),
        setVar 32 (getVar 20),
        .callFn vFnIdxInsertLeaf
      ])
      (setVar 20 (pushNat 0)),
    emitEvent
      "FlashCoReceiptSettled(bytes32,bytes32,address,uint128,uint128,bytes32,bytes32)"
      [getVar 1, getVar 5, eCaller]
      [getVar 13, getVar 14, getVar 18, getVar 20],
    tstore (pushNat vTSlotSettleMutex) (pushNat 0),
    returnWords [getVar 18, getVar 20]
  ]

/-- Single-source structured EVM program for `DreggFiVault`. -/
def dreggFiVaultProg : EvmProg := {
  fns := #[vFnInsertLeaf, vFnPullErc20Exact, vFnTransferAssetOut, vFnVerifyProofCall]
  main := selectorDispatch ([
    ("flashSettleCoReceiptFill(bytes32,uint128)", vaultFlashSettleCoReceiptFill),
    ("flashBeginCoReceiptFill((bytes32,bytes32,(bytes32,bytes32,uint128,uint128,uint128,uint64,uint64,uint64,uint128,bytes32,bytes32,bytes32,bytes32),uint128,uint128,bytes32,bytes32),bytes,address,bytes)",
      vaultFlashBeginCoReceiptFill),
    ("spendPrivate((bytes32,bytes32,bytes32,bytes32[3],bytes32,uint128,address,bytes32),bytes)",
      vaultSpendPrivate),
    ("depositEth(bytes32,bytes32,bytes24)", vaultDepositEth),
    ("depositErc20(address,uint128,bytes32,bytes32,bytes24)", vaultDepositErc20),
    ("escrowCrossChainIntent((bytes32,bytes32,bytes32,bytes32,uint128,bytes32,uint128,bytes32,bytes32,bytes32,uint64,bytes32,bytes16,bytes32))",
      vaultEscrowCrossChainIntent),
    ("fillCrossChainIntentOnTarget((bytes32,bytes32,bytes32,bytes32,uint128,bytes32,uint128,bytes32,bytes32,bytes32,uint64,bytes32,bytes16,bytes32),uint128,address)",
      vaultFillCrossChainIntentOnTarget),
    ("settleOriginEscrowViaSpine((bytes32,bytes32,bytes32,bytes32,uint128,bytes32,uint128,bytes32,bytes32,bytes32,uint64,bytes32,bytes16,bytes32),(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,address,uint128,bytes32,uint64,bytes32,bytes16),uint256,bytes32[])",
      vaultSettleOriginEscrowViaSpine),
    ("reclaimExpiredCrossChainIntent((bytes32,bytes32,bytes32,bytes32,uint128,bytes32,uint128,bytes32,bytes32,bytes32,uint64,bytes32,bytes16,bytes32),bytes)",
      vaultReclaimExpiredCrossChainIntent),
    ("spendStatementsRoot((bytes32,bytes32,bytes32,bytes32[3],bytes32,uint128,address,bytes32))", seqList [
      vRequireNonPayable, requireCalldataMin 324,
      decodeAbiUintToVar 128 (pushNat 228) 1,
      decodeAbiUintToVar 160 (pushNat 260) 2,
      returnWords [eSpendStatementsRootAt4]
    ]),
    ("flashFillStatementsRoot((bytes32,bytes32,(bytes32,bytes32,uint128,uint128,uint128,uint64,uint64,uint64,uint128,bytes32,bytes32,bytes32,bytes32),uint128,uint128,bytes32,bytes32),uint128,address)", seqList [
      vRequireNonPayable, requireCalldataMin 676,
      validateLocalTermsAbiAt 68 1,
      decodeAbiUintToVar 128 (pushNat 484) 1,
      decodeAbiUintToVar 128 (pushNat 516) 1,
      decodeAbiUintToVar 128 (pushNat 612) 2,
      decodeAbiUintToVar 160 (pushNat 644) 3,
      setVar 4 (eLocalCoReceiptAppTagAt 68),
      returnWords [eFlashFillStatementsRootAt4 (getVar 4) (getVar 2) (getVar 3)]
    ]),
    ("initialize(bytes32,address,address,bytes32,bytes32,uint64)", vaultInitialize)
  ] ++ vaultViewRoutes) (revertErr "InvalidConfig()")
}

end Dreggference.Evm
