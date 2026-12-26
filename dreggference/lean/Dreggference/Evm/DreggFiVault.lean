-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.DreggFiVaultCrossChain

/-!
# `DreggFiVault`: the shielded vault and its flash fills

The vault's entrypoints and dispatcher. The 12 fields of a `FlashFillLock` and both reentrancy
guards are in transient storage (EIP-1153), so they are gone when the transaction ends.
-/

namespace Dreggference.Evm

set_option autoImplicit false

open EvmDsl Elab

/-- The `knownRoots` word of a root committed now: `block.timestamp`, or `1` at timestamp `0`, so
    a known root's word is never zero. -/
def eRootStamp : EvmStmt := eAdd eTimestamp (eIsZero eTimestamp)

/-- `initialize(bytes32,address,address,bytes32,bytes32,uint64)` — write-once deployment initializer. -/
evm_fn vaultInitialize := {
  require_non_payable! "TransferFailed()";
  require_calldata_min! 196;
  require! eIsZero (eSload (pushNat vSlotInit)) else revert "InvalidConfig()";
  let_var poolId        := cd[pushNat 4];
  let_abi_u160 proofVer @ 36;
  let_abi_u160 spineBr  @ 68;
  let_var spendVk       := cd[pushNat 100];
  let_var fillVk        := cd[pushNat 132];
  let_abi_u64 grace     @ 164;
  when!
    (eOr (eIsZero poolId)
      (eOr (eIsZero proofVer)
        (eOr (eIsZero spineBr)
          (eOr (eIsZero spendVk)
            (eOr (eIsZero fillVk)
              (eOr (eEq spendVk fillVk)
                -- W5_08 #4: enforce `CHAINID < 2^64` so `.u64 eChainId` in `eEvmPoolScope`
                -- can never truncate upper bits and collide scopes across chains!
                (eNe (eShr eChainId (pushNat 64)) (pushNat 0)))))))) => {
    revert! "InvalidConfig()";
  }
  sstore[pushNat vSlotInit]          := pushNat 1;
  sstore[pushNat vSlotPoolId]        := poolId;
  sstore[pushNat vSlotPoolScope]     := eEvmPoolScope eChainId eAddress poolId;
  sstore[pushNat vSlotProofVerifier] := proofVer;
  sstore[pushNat vSlotSpineBridge]   := spineBr;
  sstore[pushNat vSlotSpendVk]       := spendVk;
  sstore[pushNat vSlotFillVk]        := fillVk;
  sstore[pushNat vSlotFinalityGrace] := grace;
  -- The empty depth-16 root is the first known root, timestamped now.
  let_var zHash := pushNat 0;
  let_var lvl := pushNat 0;
  while! eLt lvl (pushNat vaultTreeDepth) => {
    zHash := eQuadNodeHash zHash zHash zHash zHash;
    lvl := eAdd lvl (pushNat 1);
  }
  sstore[pushNat vSlotCurrentRoot] := zHash;
  sstore_map[vMapKnownRoots, zHash] := eRootStamp;
  stop!;
}

def vFnIdxCommitRoot : Nat := 5

def ethAndCommit := "depositEthAndCommit(bytes32,bytes32,bytes24)"
def erc20AndCommit := "depositErc20AndCommit(address,uint128,bytes32,bytes32,bytes24)"

/-- `depositEth(bytes32,bytes32,bytes24)` (`1e80585e`). -/
evm_fn vaultDepositEth := {
  raw! vRequireInitialized;
  raw! vAcquireOuterMutex;
  require_calldata_min! 100;
  let_var ownerRoot := cd[pushNat 4];
  let_var appTag    := cd[pushNat 36];
  let_abi_b24 salt  @ 68;
  when! (eOr (eIsZero eCallvalue) (eNe (eShr eCallvalue (pushNat 128)) (pushNat 0))) => {
    revert! "ZeroAmount()";
  }
  let_var cm      := eNoteCommitment (pushNat 0) eCallvalue ownerRoot appTag salt;
  let_var newLiab := eAdd (eSloadMap (pushNat 0) vMapVaultLiability) eCallvalue;
  require! eIsZero (eShr newLiab (pushNat 128)) else revert "ZeroAmount()";
  sstore_map[vMapVaultLiability, pushNat 0] := newLiab;
  let_sub! leafIdx := vFnIdxInsertLeaf (cm);
  emit_event! "ShieldedDeposit(bytes32,uint128,uint32,bytes32)"
    [pushNat 0, leafIdx, cm]
    [eCallvalue];
  when! eEq (getVar 0) (pushU32 (abiSelector32 ethAndCommit)) => {
    let_sub! root := vFnIdxCommitRoot ();
    tstore[pushNat vTSlotOuterMutex] := pushNat 0;
    return_words! [leafIdx, cm, root];
  }
  tstore[pushNat vTSlotOuterMutex] := pushNat 0;
  return_words! [leafIdx, cm];
}

/-- `depositErc20(address,uint128,bytes32,bytes32,bytes24)` (`919d990c`). -/
evm_fn vaultDepositErc20 := {
  raw! vRequireInitialized;
  require_non_payable! "TransferFailed()";
  raw! vAcquireOuterMutex;
  require_calldata_min! 164;
  let_abi_u160 token  @ 4;
  let_abi_u128 amount @ 36;
  let_var ownerRoot   := cd[pushNat 68];
  let_var appTag      := cd[pushNat 100];
  let_abi_b24 salt    @ 132;
  when! (eOr (eIsZero token) (eIsZero amount)) => {
    revert! "ZeroAmount()";
  }
  let_sub! received := vFnIdxPullErc20Exact (token, eCaller, amount);
  let_var cm      := eNoteCommitment token received ownerRoot appTag salt;
  let_var newLiab := eAdd (eSloadMap token vMapVaultLiability) received;
  require! eIsZero (eShr newLiab (pushNat 128)) else revert "ZeroAmount()";
  sstore_map[vMapVaultLiability, token] := newLiab;
  let_sub! leafIdx := vFnIdxInsertLeaf (cm);
  emit_event! "ShieldedDeposit(bytes32,uint128,uint32,bytes32)"
    [token, leafIdx, cm]
    [received];
  when! eEq (getVar 0) (pushU32 (abiSelector32 erc20AndCommit)) => {
    let_sub! root := vFnIdxCommitRoot ();
    tstore[pushNat vTSlotOuterMutex] := pushNat 0;
    return_words! [leafIdx, cm, root];
  }
  tstore[pushNat vTSlotOuterMutex] := pushNat 0;
  return_words! [leafIdx, cm];
}

/-- `commitRoot()` (`permissionless`) -> `bytes32 root`.

Folds the lazy frontier of `_insertLeaf` into the depth-16 root of the first `n = nextLeafIndex`
leaves: at level `l` with digit `c = (n >> 2l) & 3`, the node is
`H(frontier[l][0..c), carried, zero[l], ...)`, where `carried` is the node folded from level
`l - 1` (`0` at the leaves) and `zero[l]` the empty level-`l` subtree, recomputed alongside rather
than read from storage. A full tree (`n = 4^16`) has every digit `0`; its root is the node the last
insertion carried out of row `15` into slot `vSlotFrontierBase + 48`.

Writes `currentRoot`, the committed leaf count, and `knownRoots[root] = block.timestamp` if the root
is new (so a root's snapshot time never moves), and emits
`RootCommitted(uint64 indexed leafCount, bytes32 indexed root, uint64 timestamp)`. With nothing
inserted since the last commit it only returns `currentRoot`. -/
def vFnCommitRoot : EvmFn := evm_subroutine "_commitRoot" {
  let_var n := sload[pushNat vSlotNextLeafIndex];
  let_var cur := sload[pushNat vSlotCurrentRoot];
  when! eNe n (eSload (pushNat vSlotCommittedLeafCount)) => {
    cur := pushNat 0;
    let_var z := pushNat 0;
    let_var idx := n;
    let_var row := pushNat vSlotFrontierBase;
    while! eLt row (pushNat (vSlotFrontierBase + 3 * vaultTreeDepth)) => {
      let_var c := eAnd idx (pushNat 3);
      let_var c0 := cur;
      let_var c1 := z;
      let_var c2 := z;
      let_var c3 := z;
      when! c => {
        c0 := sload[row];
        c1 := cur;
        when! eGt c (pushNat 1) => {
          c1 := sload[eAdd row (pushNat 1)];
          c2 := cur;
          when! eEq c (pushNat 3) => {
            c2 := sload[eAdd row (pushNat 2)];
            c3 := cur;
          }
        }
      }
      cur := eQuadNodeHash c0 c1 c2 c3;
      z := eQuadNodeHash z z z z;
      idx := eShr idx (pushNat 2);
      row := eAdd row (pushNat 3);
    }
    when! eShr n (pushNat (2 * vaultTreeDepth)) => {
      cur := sload[pushNat (vSlotFrontierBase + 3 * vaultTreeDepth)];
    }
    sstore[pushNat vSlotCurrentRoot] := cur;
    sstore[pushNat vSlotCommittedLeafCount] := n;
    when! eIsZero (eSloadMap cur vMapKnownRoots) => {
      sstore_map[vMapKnownRoots, cur] := eRootStamp;
    }
    emit_event! "RootCommitted(uint64,bytes32,uint64)" [n, cur] [sload_map[vMapKnownRoots, cur]];
  }
  raw! setVar 47 cur;
}

evm_fn vaultCommitRoot := {
  raw! vRequireInitialized;
  require_non_payable! "TransferFailed()";
  require! eIsZero (eTload (pushNat vTSlotOuterMutex)) else revert "FlashLockAlreadyOpen()";
  let_sub! root := vFnIdxCommitRoot ();
  return_words! [root];
}

/-- Compute `spendStatementsRoot` for `SpendParams` at an arbitrary calldata offset (`320` B). -/
def eSpendStatementsRoot (scope : EvmStmt) (base : Nat) : EvmStmt :=
  evm_expr {
    keccak_pack[
      ascii: "DRGPOOL5/EVM/SPEND/v1",
      b32:  scope,
      b32:  cd[pushNat (base + 0)],   -- poolRoot
      b32:  cd[pushNat (base + 32)],  -- nf0
      b32:  cd[pushNat (base + 64)],  -- nf1
      b32:  cd[pushNat (base + 96)], -- cmOut[0]
      b32:  cd[pushNat (base + 128)], -- cmOut[1]
      b32:  cd[pushNat (base + 160)], -- cmOut[2]
      b32:  cd[pushNat (base + 192)], -- pubAsset
      u128: cd[pushNat (base + 224)], -- pubOut
      addr: cd[pushNat (base + 256)], -- recipient
      b32:  cd[pushNat (base + 288)]  -- memoHash
    ]
  }

def eSpendStatementsRootAt4 : EvmStmt :=
  eSpendStatementsRoot (eSload (pushNat vSlotPoolScope)) 4

/-- `spendPrivate(SpendParams,bytes)` (`5db45e00`). -/
evm_fn vaultSpendPrivate := {
  raw! vRequireInitialized;
  require_non_payable! "TransferFailed()";
  with_tmutex! vTSlotOuterMutex, "FlashLockAlreadyOpen()" => {
    require_calldata_min! 388;
    let_abi_u128 pubOut    @ 228;
    let_abi_u160 recipient @ 260;
    let_var proofRelOff := cd[pushNat 324];
    require!
      (eAnd (eGe proofRelOff (pushNat 352))
        (eAnd (eLe proofRelOff (pushNat 0x100000))
          (eLe (eAdd (pushNat 36) proofRelOff) eCalldataSize)))
      else revert "InvalidTerms()";
    require! eNe (eSloadMap (eCalldataLoad (pushNat 4)) vMapKnownRoots) (pushNat 0)
      else revert "UnknownRoot()";
    let_var nf0 := cd[pushNat 36];
    let_var nf1 := cd[pushNat 68];
    when! (eOr (eIsZero nf0) (eIsZero nf1)) => { revert! "ZeroNullifier()"; }
    when! eEq nf0 nf1 => { revert! "DuplicateNullifier()"; }
    when! (eOr (eNe (eSloadMap nf0 vMapNullifiers) (pushNat 0))
               (eNe (eSloadMap nf1 vMapNullifiers) (pushNat 0))) => {
      revert! "NullifierAlreadySpent()";
    }
    let_sub! proofOk := vFnIdxVerifyProofCall (
      sload[pushNat vSlotSpendVk],
      eSpendStatementsRootAt4,
      eAdd (pushNat 4) proofRelOff
    );
    require! proofOk else revert "InvalidProof()";
    sstore_map[vMapNullifiers, nf0] := pushNat 1;
    sstore_map[vMapNullifiers, nf1] := pushNat 1;
    when! eNe (eCalldataLoad (pushNat 100)) (pushNat 0) => {
      call_sub! vFnIdxInsertLeaf (cd[pushNat 100]);
    }
    when! eNe (eCalldataLoad (pushNat 132)) (pushNat 0) => {
      call_sub! vFnIdxInsertLeaf (cd[pushNat 132]);
    }
    when! eNe (eCalldataLoad (pushNat 164)) (pushNat 0) => {
      call_sub! vFnIdxInsertLeaf (cd[pushNat 164]);
    }
    let_var pubAsset := cd[pushNat 196];
    when! eGt pubOut (pushNat 0) => {
      let_var curLiab := sload_map[vMapVaultLiability, pubAsset];
      require! eGe curLiab pubOut else revert "InsufficientVaultLiability()";
      sstore_map[vMapVaultLiability, pubAsset] := eSub curLiab pubOut;
      call_sub! vFnIdxTransferOut (pubAsset, recipient, pubOut);
    }
    emit_event! "ShieldedSpend(bytes32,bytes32,bytes32,uint128,address)"
      [nf0, nf1, pubAsset]
      [pubOut, recipient];
    -- Let log-only wallets match an off-chain envelope even through nested calls.
    -- Emit on every spend. A zero memo hash has no special effect on settlement.
    emit_event! "SpendMemo(bytes32,bytes32)" [nf0] [cd[pushNat 292]];
  }
  stop!;
}

/-- Disjoint-allocated nested `keccak_pack` builder for `flashFillStatementsRoot`:
    directly embeds `eLocalCoReceiptAppTagM 68` inside the outer packed Keccak without any manual
    `setVar` temporary hoisting — `keccakPackM` automatically assigns `[0x0600, 0x0740)` to the
    outer hash and `[0x0740, 0x08a0)` to the inner `termsHash`, making `0x0600` scratch clobber
    structurally impossible (`flashFillStatementsRoot_nested_disjoint`). -/
def eFlashFillStatementsRootNestedM (minBuyReq solver : EvmExprM)
    (h₁ : PackExpr minBuyReq := by pack_expr) (h₂ : PackExpr solver := by pack_expr) : EvmExprM :=
  have hTag : PackExpr (eLocalCoReceiptAppTagM 68) := by unfold eLocalCoReceiptAppTagM; pack_expr
  keccak_pack[
    ascii: "DRGCOREC/EVM/FILL/v1",
    b32:  sload[pushNat vSlotPoolScope],
    b32:  cd[pushNat 4],              -- poolRoot
    b32:  cd[pushNat 36],             -- nullifier
    b32:  (eLocalCoReceiptAppTagM 68), -- nested Keccak! auto-allocated at disjoint 0x0740..0x08a0
    u128: cd[pushNat 484],            -- remSellBefore
    u128: cd[pushNat 516],            -- soldAmount
    u128: minBuyReq,
    b32:  cd[pushNat 548],            -- orderOwnerRoot
    b32:  cd[pushNat 580],            -- fillTag
    addr: solver
  ]

/-- Kernel-checked disjointness proof for `eFlashFillStatementsRootNestedM`: outer frame
    `[0x0600, 0x0740)` and nested inner `termsHash` frame `[0x0740, 0x08a0)` never overlap and
    both stay strictly inside the `[0x0600, 0x0c00)` Keccak scratch arena. -/
theorem flashFillStatementsRoot_nested_disjoint :
    traceScratchAllocs (eFlashFillStatementsRootNestedM (pushNat 0) (pushNat 0)) =
      [{ base := 0x0600, size := 320 }, { base := 0x0740, size := 352 }] ∧
    ScratchRegion.disjoint { base := 0x0600, size := 320 } { base := 0x0740, size := 352 } ∧
    0x0740 + 352 ≤ scratchArenaLimit := by
  refine ⟨by decide, Or.inl (by decide), by decide⟩

/-- For any `minBuyReq` and `solver` the DSL writes, the flash-fill pack respects the scratch cursor
from any builder state, its nested `termsHash` pack included. -/
theorem flashFillStatementsRoot_respected (minBuyReq solver : EvmExprM) (h₁ : Elab.PackExpr minBuyReq)
    (h₂ : Elab.PackExpr solver) :
    Elab.ScratchCursorRespected (eFlashFillStatementsRootNestedM minBuyReq solver) := by
  unfold eFlashFillStatementsRootNestedM eLocalCoReceiptAppTagM
  exact (Elab.keccakPackM_disjoint_of_exprs _ (by pack_expr)).1

/-- Compute `flashFillStatementsRoot` for `FlashFillParams` at byte `4` (`608` B; `terms` at `68`). -/
def eFlashFillStatementsRootAt4 (termsHash minBuyReq solver : EvmStmt) : EvmStmt :=
  evm_expr {
    keccak_pack[
      ascii: "DRGCOREC/EVM/FILL/v1",
      b32:  sload[pushNat vSlotPoolScope],
      b32:  cd[pushNat 4],   -- poolRoot
      b32:  cd[pushNat 36],  -- nullifier
      b32:  termsHash,
      u128: cd[pushNat 484], -- remSellBefore
      u128: cd[pushNat 516], -- soldAmount
      u128: minBuyReq,
      b32:  cd[pushNat 548], -- orderOwnerRoot
      b32:  cd[pushNat 580], -- fillTag
      addr: solver
    ]
  }

/-- `flashBeginCoReceiptFill(FlashFillParams,bytes,address,bytes)` (`30ea47ef`): opens the transient lock. -/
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

/-- `flashSettleCoReceiptFill(bytes32,uint128)` (`f106ed79`): closes the transient lock. -/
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
  fns := #[vFnInsertLeaf, vFnPullErc20Exact, vFnTransferAssetOut, vFnVerifyProofCall, vFnValidateCrossChainIntent,
           vFnCommitRoot,
           -- Terminal handlers shared by the lazy and immediate selectors. Both
           -- return directly to the caller and use the entrypoint register bank.
           { name := "depositEth", body := vaultDepositEth },
           { name := "depositErc20", body := vaultDepositErc20 },
           { name := "fillTarget", body := vaultFillCrossChainIntentOnTarget }]
  main := selectorDispatch ([
    ("flashSettleCoReceiptFill(bytes32,uint128)", vaultFlashSettleCoReceiptFill),
    ("flashBeginCoReceiptFill((bytes32,bytes32,(bytes32,bytes32,uint128,uint128,uint128,uint64,uint64,uint64,uint128,bytes32,bytes32,bytes32,bytes32),uint128,uint128,bytes32,bytes32),bytes,address,bytes)",
      vaultFlashBeginCoReceiptFill),
    ("spendPrivate((bytes32,bytes32,bytes32,bytes32[3],bytes32,uint128,address,bytes32),bytes)",
      vaultSpendPrivate),
    ("depositEth(bytes32,bytes32,bytes24)", .callFn 6),
    ("depositErc20(address,uint128,bytes32,bytes32,bytes24)", .callFn 7),
    (ethAndCommit, .callFn 6),
    (erc20AndCommit, .callFn 7),
    ("commitRoot()", vaultCommitRoot),
    ("escrowCrossChainIntent((bytes32,bytes32,bytes32,bytes32,uint128,bytes32,uint128,bytes32,bytes32,bytes32,uint64,bytes32,bytes16,bytes32))",
      vaultEscrowCrossChainIntent),
    ("fillCrossChainIntentOnTarget((bytes32,bytes32,bytes32,bytes32,uint128,bytes32,uint128,bytes32,bytes32,bytes32,uint64,bytes32,bytes16,bytes32),uint128,address)",
      .callFn 8),
    (fillSolanaIntent, .callFn 8),
    ("settleOriginEscrowViaSpine((bytes32,bytes32,bytes32,bytes32,uint128,bytes32,uint128,bytes32,bytes32,bytes32,uint64,bytes32,bytes16,bytes32),(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,address,uint128,bytes32,uint64,bytes32,bytes16),uint256,bytes32[])",
      vaultSettleOriginEscrowViaSpine),
    ("requestOriginRefund((bytes32,bytes32,bytes32,bytes32,uint128,bytes32,uint128,bytes32,bytes32,bytes32,uint64,bytes32,bytes16,bytes32),bytes)",
      vaultRequestOriginRefund),
    ("spendStatementsRoot((bytes32,bytes32,bytes32,bytes32[3],bytes32,uint128,address,bytes32))", evm_block {
      require_non_payable! "TransferFailed()";
      require_calldata_min! 324;
      let_abi_u128 _pubOut    @ 228;
      let_abi_u160 _recipient @ 260;
      return_words! [eSpendStatementsRootAt4];
    }),
    ("flashFillStatementsRoot((bytes32,bytes32,(bytes32,bytes32,uint128,uint128,uint128,uint64,uint64,uint64,uint128,bytes32,bytes32,bytes32,bytes32),uint128,uint128,bytes32,bytes32),uint128,address)", evm_block {
      require_non_payable! "TransferFailed()";
      require_calldata_min! 676;
      raw! (validateLocalTermsAbiAt 68 1);
      let_abi_u128 _remSell   @ 484;
      let_abi_u128 _soldAmt   @ 516;
      let_abi_u128 minBuyReq  @ 612;
      let_abi_u160 solver     @ 644;
      return_words! [eFlashFillStatementsRootNestedM minBuyReq solver];
    }),
    ("initialize(bytes32,address,address,bytes32,bytes32,uint64)", vaultInitialize)
  ] ++ vaultViewRoutes)
    (ifThenElse
      (eOr (eEq (getVar 0) (pushU32 (abiSelector32 "finalizeOriginRefund((bytes32,bytes32,bytes32,bytes32,uint128,bytes32,uint128,bytes32,bytes32,bytes32,uint64,bytes32,bytes16,bytes32))")))
           (eEq (getVar 0) (pushU32 (abiSelector32 "reclaimExpiredCrossChainIntent((bytes32,bytes32,bytes32,bytes32,uint128,bytes32,uint128,bytes32,bytes32,bytes32,uint64,bytes32,bytes16,bytes32),bytes)"))))
      vaultFinalizeOriginRefund
      (revertErr "InvalidConfig()"))
}

end Dreggference.Evm
