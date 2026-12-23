-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Elab

/-!
# `DreggFiVault` Storage Map, Cancun EIP-1153 `TSTORE` Layout & Verified Subroutines

Shared pure-Keccak codecs, external `CALL`/`STATICCALL` combinators, Cancun EIP-1153 transient
reentrancy & flash-lock helpers, and `0 -> 0` stack-frame internal subroutines (`_insertLeaf`,
`_pullErc20Exact`, `_transferAssetOut`, `_verifyProofCall`) for `DreggFiVault`.

## Subroutine Register Convention
- `var 0`: reserved for 4-byte function selector
- `var 1 .. 31`: caller-owned entrypoint local variables (never modified by subroutines)
- `var 32 .. 35`: subroutine input parameters
- `var 36 .. 46`: subroutine-private scratch temporaries
- `var 47`: subroutine return value
-/

namespace Dreggference.Evm

set_option autoImplicit false

open EvmDsl Elab

/-! ## 1. External `CALL` / `STATICCALL` & Mask Constants -/

/-- `CALL` (`0xf1`): pops `gas, addr, val, aOff, aSz, rOff, rSz` and pushes `ok` (`1` or `0`). -/
def eCall (gasArg addr val aOff aSz rOff rSz : EvmStmt) : EvmStmt :=
  seqList [rSz, rOff, aSz, aOff, val, addr, gasArg, .prim (.coreOp 0xf1)]

/-- `STATICCALL` (`0xfa`): pops `gas, addr, aOff, aSz, rOff, rSz` and pushes `ok` (`1` or `0`). -/
def eStaticCall (gasArg addr aOff aSz rOff rSz : EvmStmt) : EvmStmt :=
  seqList [rSz, rOff, aSz, aOff, addr, gasArg, .prim (.coreOp 0xfa)]

/-- Top-24-byte mask (`bytes24` left-aligned word: upper 192 bits `1`, lower 64 bits `0`). -/
def maskTop24Word : Word :=
  ~~~(BitVec.ofNat 256 ((1 <<< 64) - 1))

/-- Maximum `uint128` (`2^128 - 1`). -/
def maxU128Word : Word :=
  BitVec.ofNat 256 ((1 <<< 128) - 1)

/-- Depth of the 4-ary note tree. -/
def vaultTreeDepth : Nat := 16

/-- `MAX_LEAVES = 4^16 = 2^32 = 4,294,967,296`. -/
def vaultMaxLeaves : Nat := 4 ^ vaultTreeDepth

/-! ## 2. Persistent (`SSTORE`) & Cancun EIP-1153 Transient (`TSTORE`) Slot Constants -/

def vSlotInit                 : Nat := 0
def vSlotPoolId               : Nat := 1
def vSlotPoolScope            : Nat := 2
def vSlotProofVerifier        : Nat := 3
def vSlotSpineBridge          : Nat := 4
def vSlotSpendVk              : Nat := 5
def vSlotFillVk               : Nat := 6
def vSlotFinalityGrace        : Nat := 7
def vSlotNextLeafIndex        : Nat := 8
def vSlotCurrentRoot          : Nat := 9
-- slots 10..26 are unused: `commitRoot` and `zeroHashes` recompute the empty subtrees
def vSlotCommittedLeafCount   : Nat := 27  -- leaves folded into `currentRoot`
def vSlotFrontierBase         : Nat := 30  -- slots 30..77 (`16 * 3`), slot 78 = full-tree root

/-- `knownRoots[root]` holds the root's commit time (`block.timestamp`, `1` if that is `0`), so a
    root is known iff its word is non-zero and its snapshot time is written once with it. -/
def vMapKnownRoots            : Nat := 100
def vMapNullifiers            : Nat := 101
def vMapVaultLiability        : Nat := 102
def vMapTargetChainFilled     : Nat := 103

-- `crossChainEscrows[intentId]` fields (`200..209`)
def vMapEscMaker              : Nat := 200
def vMapEscSellAsset          : Nat := 201
def vMapEscSellAmount         : Nat := 202
def vMapEscExpiry             : Nat := 203
def vMapEscTargetScope        : Nat := 204
def vMapEscFillKey            : Nat := 205
def vMapEscOwnerRoot          : Nat := 206
def vMapEscBusLo              : Nat := 207
def vMapEscBusHi              : Nat := 208
def vMapEscStatus             : Nat := 209
def vMapEscRefundDeadline     : Nat := 210 -- `W5_09 C2` 2-phase refund challenge deadline

-- Cancun EIP-1153 transient reentrancy & `FlashFillLock` (`activeLocks[lockKey]`) slots
def vTSlotOuterMutex          : Nat := 1
def vTSlotSettleMutex         : Nat := 2

def vTMapLockSolver           : Nat := 300
def vTMapLockNullifier        : Nat := 301
def vTMapLockSellAsset        : Nat := 302
def vTMapLockBuyAsset         : Nat := 303
def vTMapLockRemAfter         : Nat := 304
def vTMapLockMinBuy           : Nat := 305
def vTMapLockReceivePrecommit : Nat := 306
def vTMapLockOrderOwnerRoot   : Nat := 307
def vTMapLockTermsHash        : Nat := 308
def vTMapLockFillTag          : Nat := 309
def vTMapLockBusPortCommit    : Nat := 310
def vTMapLockOpen             : Nat := 311
def vTMapLockSoldAmount       : Nat := 312

def vRequireInitialized : EvmStmt :=
  require (eEq (eSload (pushNat vSlotInit)) (pushNat 1)) "InvalidConfig()"

def vRequireNonPayable : EvmStmt :=
  require (eIsZero eCallvalue) "TransferFailed()"

/-- Outer EIP-1153 `TSTORE` non-reentrant wrapper (`TSLOT_OUTER_MUTEX = 1`). -/
def vWithOuterMutex (body : EvmStmt) : EvmStmt :=
  seqList [
    require (eIsZero (eTload (pushNat vTSlotOuterMutex))) "FlashLockAlreadyOpen()",
    tstore (pushNat vTSlotOuterMutex) (pushNat 1),
    body,
    tstore (pushNat vTSlotOuterMutex) (pushNat 0)
  ]

/-- The settlement's own transient guard (`TSLOT_SETTLE_MUTEX = 2`): a token's `transferFrom` hook cannot
call `flashSettleCoReceiptFill` again. -/
def vWithSettleMutex (body : EvmStmt) : EvmStmt :=
  seqList [
    require (eIsZero (eTload (pushNat vTSlotSettleMutex))) "FlashLockNotOpen()",
    tstore (pushNat vTSlotSettleMutex) (pushNat 1),
    body,
    tstore (pushNat vTSlotSettleMutex) (pushNat 0)
  ]

/-! ## 3. Domain-Separated `DRGPOOL5` / `DRGCOREC` / `DRGXC` Pure-Keccak Combinators -/

def eEvmPoolScope (chainId vaultAddr poolId : EvmStmt) : EvmStmt :=
  eKeccakPacked [
    .ascii "DRGPOOL5/EVM/SCOPE/v1",
    .u64 chainId,
    .addr vaultAddr,
    .b32 poolId
  ]

def eNoteCommitment (asset amount ownerRoot appTag salt24 : EvmStmt) : EvmStmt :=
  eKeccakPacked [
    .ascii "DRGPN5K",
    .b32 asset,
    .u128 amount,
    .b32 ownerRoot,
    .b32 appTag,
    .b24 salt24
  ]

def eQuadNodeHash (c0 c1 c2 c3 : EvmStmt) : EvmStmt :=
  eKeccakPacked [
    .ascii "DRGQN5K",
    .b32 c0,
    .b32 c1,
    .b32 c2,
    .b32 c3
  ]

def eDeriveProceedsSalt (fillTag nf poolScope : EvmStmt) : EvmStmt :=
  eAnd
    (eKeccakPacked [
      .ascii "DRGCOREC/EVM/PSALT/v1",
      .b32 fillTag,
      .b32 nf,
      .b32 poolScope
    ])
    (pushWord maskTop24Word)

def eDeriveRemainderSalt (nf remAfter poolScope : EvmStmt) : EvmStmt :=
  eAnd
    (eKeccakPacked [
      .ascii "DRGCOREC/EVM/RSALT/v1",
      .b32 nf,
      .u128 remAfter,
      .b32 poolScope
    ])
    (pushWord maskTop24Word)

def eFlashLockKey (poolScope nf : EvmStmt) : EvmStmt :=
  eKeccakPacked [
    .ascii "DRGFLSH1/EVM/v1",
    .b32 poolScope,
    .b32 nf
  ]

def eCrossChainFillKey (intentId targetScope : EvmStmt) : EvmStmt :=
  eKeccakPacked [
    .ascii "DRGXC/FILLKEY/v1",
    .b32 intentId,
    .b32 targetScope
  ]

/-- Validate dirty ABI padding bits of `LocalCoReceiptTerms` at static calldata byte offset `off` (`416` B). -/
def validateLocalTermsAbiAt (off : Nat) (tmpSlot : Nat) : EvmStmt :=
  seqList [
    decodeAbiUintToVar 128 (pushNat (off + 64)) tmpSlot,   -- totalSell
    decodeAbiUintToVar 128 (pushNat (off + 96)) tmpSlot,   -- startMinBuy
    decodeAbiUintToVar 128 (pushNat (off + 128)) tmpSlot,  -- endMinBuy
    decodeAbiUintToVar 64  (pushNat (off + 160)) tmpSlot,  -- auctionStart
    decodeAbiUintToVar 64  (pushNat (off + 192)) tmpSlot,  -- auctionEnd
    decodeAbiUintToVar 64  (pushNat (off + 224)) tmpSlot,  -- expiryTimestamp
    decodeAbiUintToVar 128 (pushNat (off + 256)) tmpSlot   -- minLot
  ]

def eLocalCoReceiptAppTagM (off : Nat) : EvmExprM :=
  keccak_pack[
    ascii: "DRGCOREC/EVM/TERMS/v1",
    b32:  cd[pushNat (off + 0)],
    b32:  cd[pushNat (off + 32)],
    u128: cd[pushNat (off + 64)],
    u128: cd[pushNat (off + 96)],
    u128: cd[pushNat (off + 128)],
    u64:  cd[pushNat (off + 160)],
    u64:  cd[pushNat (off + 192)],
    u64:  cd[pushNat (off + 224)],
    u128: cd[pushNat (off + 256)],
    b32:  cd[pushNat (off + 288)],
    b32:  cd[pushNat (off + 320)],
    b32:  cd[pushNat (off + 352)],
    b32:  cd[pushNat (off + 384)]
  ]

def eLocalCoReceiptAppTagAt (off : Nat) : EvmStmt :=
  evm_expr { eLocalCoReceiptAppTagM off }

/-- Validate dirty ABI padding bits of `CrossChainCoReceiptTerms` at static calldata offset `off` (`448` B). -/
def validateCrossChainTermsAbiAt (off : Nat) (tmpSlot : Nat) : EvmStmt :=
  seqList [
    decodeAbiUintToVar 128      (pushNat (off + 128)) tmpSlot,  -- sellAmount
    decodeAbiUintToVar 128      (pushNat (off + 192)) tmpSlot,  -- minBuyAmount
    decodeAbiUintToVar 64       (pushNat (off + 320)) tmpSlot,  -- expiryTimestamp
    decodeAbiFixedBytesToVar 16 (pushNat (off + 384)) tmpSlot   -- drglinkBusCommitHi (left-aligned bytes16)
  ]

def eCrossChainIntentIdAt (off : Nat) : EvmStmt :=
  eKeccakPacked [
    .ascii "DRGXC/TERMS/v1",
    .b32  (eCalldataLoad (pushNat (off + 0))),
    .b32  (eCalldataLoad (pushNat (off + 32))),
    .b32  (eCalldataLoad (pushNat (off + 64))),
    .b32  (eCalldataLoad (pushNat (off + 96))),
    .u128 (eCalldataLoad (pushNat (off + 128))),
    .b32  (eCalldataLoad (pushNat (off + 160))),
    .u128 (eCalldataLoad (pushNat (off + 192))),
    .b32  (eCalldataLoad (pushNat (off + 224))),
    .b32  (eCalldataLoad (pushNat (off + 256))),
    .b32  (eCalldataLoad (pushNat (off + 288))),
    .u64  (eCalldataLoad (pushNat (off + 320))),
    .b32  (eCalldataLoad (pushNat (off + 352))),
    .b16  (eCalldataLoad (pushNat (off + 384))),
    .b32  (eCalldataLoad (pushNat (off + 416)))
  ]

/-- Compute exact integer ceiling Dutch-auction `minBuyForFill` for `LocalCoReceiptTerms` at calldata
    `off`, given `sold` (`EvmStmt`) and `nowTs` (`EvmStmt`), storing result into `dstSlot`. -/
def computeMinBuyForFillAt (off : Nat) (sold nowTs : EvmStmt) (dstSlot : Nat) : EvmStmt :=
  let sellAsset := eCalldataLoad (pushNat (off + 0))
  let buyAsset  := eCalldataLoad (pushNat (off + 32))
  let totalSell := eCalldataLoad (pushNat (off + 64))
  let startMin  := eCalldataLoad (pushNat (off + 96))
  let endMin    := eCalldataLoad (pushNat (off + 128))
  let aucStart  := eCalldataLoad (pushNat (off + 160))
  let aucEnd    := eCalldataLoad (pushNat (off + 192))
  let expiry    := eCalldataLoad (pushNat (off + 224))
  let minLot    := eCalldataLoad (pushNat (off + 256))
  let recvPre   := eCalldataLoad (pushNat (off + 288))
  let ownerRoot := eCalldataLoad (pushNat (off + 320))
  let nonce     := eCalldataLoad (pushNat (off + 384))
  seqList [
    whenDo
      (eOr (eEq sellAsset buyAsset)
        (eOr (eIsZero totalSell)
          (eOr (eIsZero endMin)
            (eOr (eLt startMin endMin)
              (eOr (eIsZero minLot)
                (eOr (eGt minLot totalSell)
                  (eOr (eGt aucStart aucEnd)
                    (eOr (eGt aucEnd expiry)
                      (eOr (eIsZero recvPre)
                        (eOr (eIsZero ownerRoot) (eIsZero nonce)))))))))))
      (revertErr "InvalidTerms()"),
    whenDo (eGt nowTs expiry) (revertErr "OrderExpired()"),
    whenDo (eOr (eIsZero sold) (eGt sold totalSell)) (revertErr "InvalidFillAmount()"),
    ifThenElse (eOr (eLe nowTs aucStart) (eEq aucStart aucEnd))
      (setVar 45 startMin)
      (ifThenElse (eGe nowTs aucEnd)
        (setVar 45 endMin)
        (setVar 45
          (eSub startMin
            (eDiv
              (eMul (eSub startMin endMin) (eSub nowTs aucStart))
              (eSub aucEnd aucStart))))),
    setVar 46
      (eDiv
        (eAdd (eMul sold (getVar 45)) (eSub totalSell (pushNat 1)))
        totalSell),
    whenDo (eNe (eShr (getVar 46) (pushNat 128)) (pushNat 0)) (revertErr "InvalidFillAmount()"),
    setVar dstSlot (getVar 46)
  ]

/-! ## 4. Internal `0 -> 0` Stack-Frame Subroutines (`fns[0..3]`) -/

def vFnIdxInsertLeaf      : Nat := 0
def vFnIdxPullErc20Exact  : Nat := 1
def vFnIdxTransferOut     : Nat := 2
def vFnIdxVerifyProofCall : Nat := 3

/-- `fn[0] = _insertLeaf`: `var 32 = cm` -> `var 47 = leafIdx`.

The tree is kept as a *lazy frontier*: row `l` (slots `vSlotFrontierBase + 3l .. + 3l + 2`) holds
the roots of the completed level-`l` subtrees to the left of the rightmost partial node at level
`l + 1`. A new leaf is written into row `0` at position `leafIdx mod 4`; only when that position is
`3` does it complete a node, which is hashed with the three siblings in the row and carried one
level up, and so on until a position `< 3` takes the carried node. On average that is
`1/4 + 1/16 + ... = 1/3` node hashes per leaf; the root is folded by `commitRoot()`. -/
def vFnInsertLeaf : EvmFn := {
  name := "_insertLeaf"
  body := seqList [
    setVar 37 (eSload (pushNat vSlotNextLeafIndex)),
    require (eLt (getVar 37) (pushNat vaultMaxLeaves)) "PoolFull()",
    setVar 38 (getVar 32),                  -- carried node
    setVar 39 (getVar 37),                  -- its index at the current level
    setVar 43 (pushNat vSlotFrontierBase),  -- frontier row of the current level
    whileDo (eEq (eAnd (getVar 39) (pushNat 3)) (pushNat 3)) (seqList [
      setVar 38 (eQuadNodeHash
        (eSload (getVar 43))
        (eSload (eAdd (getVar 43) (pushNat 1)))
        (eSload (eAdd (getVar 43) (pushNat 2)))
        (getVar 38)),
      setVar 39 (eShr (getVar 39) (pushNat 2)),
      setVar 43 (eAdd (getVar 43) (pushNat 3))
    ]),
    sstore (eAdd (getVar 43) (eAnd (getVar 39) (pushNat 3))) (getVar 38),
    sstore (pushNat vSlotNextLeafIndex) (eAdd (getVar 37) (pushNat 1)),
    emitEvent "NoteInserted(uint32,bytes32)" [getVar 37, getVar 32] [],
    setVar 47 (getVar 37)
  ]
}

/-- `fn[1] = _pullErc20Exact`: `var 32 = token, var 33 = from, var 34 = expected` -> `var 47 = delta`.
    Handles both standard boolean ERC-20s and 0-returndata non-boolean USDT-style tokens. -/
def vFnPullErc20Exact : EvmFn := {
  name := "_pullErc20Exact"
  body := seqList [
    -- 1. beforeBal := IERC20(token).balanceOf(address(this))
    mstore (pushNat 0x1000) (pushWord (abiSelectorLeftWord "balanceOf(address)")),
    mstore (pushNat 0x1004) eAddress,
    mstore (pushNat 0x3000) (pushNat 0),
    setVar 37 (eStaticCall eGas (getVar 32) (pushNat 0x1000) (pushNat 36) (pushNat 0x3000) (pushNat 32)),
    require (eAnd (getVar 37) (eGe eReturndataSize (pushNat 32))) "TransferFailed()",
    setVar 38 (eMload (pushNat 0x3000)),
    -- 2. IERC20(token).transferFrom(from, address(this), expected)
    mstore (pushNat 0x1000) (pushWord (abiSelectorLeftWord "transferFrom(address,address,uint256)")),
    mstore (pushNat 0x1004) (getVar 33),
    mstore (pushNat 0x1024) eAddress,
    mstore (pushNat 0x1044) (getVar 34),
    mstore (pushNat 0x3000) (pushNat 0),
    setVar 37 (eCall eGas (getVar 32) (pushNat 0) (pushNat 0x1000) (pushNat 100) (pushNat 0x3000) (pushNat 32)),
    require
      (eAnd (getVar 37)
        (eOr (eIsZero eReturndataSize)
          (eAnd (eGe eReturndataSize (pushNat 32)) (eEq (eMload (pushNat 0x3000)) (pushNat 1)))))
      "TransferFailed()",
    -- 3. afterBal := IERC20(token).balanceOf(address(this))
    mstore (pushNat 0x1000) (pushWord (abiSelectorLeftWord "balanceOf(address)")),
    mstore (pushNat 0x1004) eAddress,
    mstore (pushNat 0x3000) (pushNat 0),
    setVar 37 (eStaticCall eGas (getVar 32) (pushNat 0x1000) (pushNat 36) (pushNat 0x3000) (pushNat 32)),
    require (eAnd (getVar 37) (eGe eReturndataSize (pushNat 32))) "TransferFailed()",
    setVar 39 (eMload (pushNat 0x3000)),
    require (eGe (getVar 39) (getVar 38)) "TransferFailed()",
    setVar 40 (eSub (getVar 39) (getVar 38)),
    require
      (eAnd (eGe (getVar 40) (getVar 34)) (eIsZero (eShr (getVar 40) (pushNat 128))))
      "TransferFailed()",
    setVar 47 (getVar 40)
  ]
}

/-- `fn[2] = _transferAssetOut`: `var 32 = asset, var 33 = to, var 34 = amount`. -/
def vFnTransferAssetOut : EvmFn := {
  name := "_transferAssetOut"
  body := ifThenElse (eIsZero (getVar 32))
    (seqList [
      setVar 37 (eCall eGas (getVar 33) (getVar 34) (pushNat 0x1000) (pushNat 0) (pushNat 0x3000) (pushNat 0)),
      require (getVar 37) "TransferFailed()"
    ])
    (seqList [
      require (eIsZero (eShr (getVar 32) (pushNat 160))) "TransferFailed()",
      mstore (pushNat 0x1000) (pushWord (abiSelectorLeftWord "transfer(address,uint256)")),
      mstore (pushNat 0x1004) (getVar 33),
      mstore (pushNat 0x1024) (getVar 34),
      mstore (pushNat 0x3000) (pushNat 0),
      setVar 37 (eCall eGas (getVar 32) (pushNat 0) (pushNat 0x1000) (pushNat 68) (pushNat 0x3000) (pushNat 32)),
      require
        (eAnd (getVar 37)
          (eOr (eIsZero eReturndataSize)
            (eAnd (eGe eReturndataSize (pushNat 32)) (eEq (eMload (pushNat 0x3000)) (pushNat 1)))))
        "TransferFailed()"
    ])
}

/-- Maximum proof-call byte length accepted by `_verifyProofCall` (`131,072 B`).
    This is a local proof limit. A 128 KiB transaction pool policy also counts ABI and envelope bytes.
    `PikkuFoldVerifier` envelopes (`12,072..17,070 B`) and the
    `WhirKeccakVerifier` openings (`37..81 KB` at `2^16..2^20` variables) pass through the
    `DreggFiVault` spend and flash paths, `DreggPortal`, and the fault court and upfront settlement of
    `DreggFiSpineBridge`. Nothing in memory above `0x1000` is live across the call,
    so the outbound buffer `0x1000 .. 0x1084 + len` may grow that far. -/
def vaultMaxProofBytes : Nat := 0x20000

/-- Return-buffer address for `_verifyProofCall` (`0x0f00`), strictly disjoint from the
    `0x0600..0x0bff` scratch arena AND the outbound proof-call buffer at `0x1000`. -/
def vaultProofRetBuf : Nat := 0x0f00

/-- Write `verifyReceipt(var 32, var 33, proof)` at `0x1000`, for the proof whose length `var 37` is
    the calldata word at `var 34`, its byte count to `var 38`, and clear the return word.
    `ProofCall.verifyReceiptInput_run` states the bytes. -/
def verifyReceiptInput : EvmStmt :=
  seqList [
    mstore (pushNat 0x1000) (pushWord (abiSelectorLeftWord "verifyReceipt(bytes32,bytes32,bytes)")),
    mstore (pushNat 0x1004) (getVar 32),
    mstore (pushNat 0x1024) (getVar 33),
    mstore (pushNat 0x1044) (pushNat 96),
    mstore (pushNat 0x1064) (getVar 37),
    mstore (eAdd (pushNat 0x1084) (getVar 37)) (pushNat 0),
    calldataCopy (pushNat 0x1084) (eAdd (getVar 34) (pushNat 32)) (getVar 37),
    setVar 38 (eAdd (pushNat 132) (eMul (pushNat 32) (eDiv (eAdd (getVar 37) (pushNat 31)) (pushNat 32)))),
    mstore (pushNat vaultProofRetBuf) (pushNat 0)
  ]

/-- Make that call to the verifier stored at `slot`: `var 47 = 1` iff it returned `true`. -/
def verifyReceiptCall (slot : Nat) : EvmStmt :=
  seqList [
    verifyReceiptInput,
    setVar 39 (eStaticCall eGas (eSload (pushNat slot)) (pushNat 0x1000) (getVar 38) (pushNat vaultProofRetBuf) (pushNat 32)),
    setVar 47
      (eAnd (getVar 39)
        (eAnd (eGe eReturndataSize (pushNat 32)) (eEq (eMload (pushNat vaultProofRetBuf)) (pushNat 1))))
  ]

/-- `fn[3] = _verifyProofCall`: `var 32 = vkDigest, var 33 = statementsRoot, var 34 = proofCdLenOff`
    -> `var 47 = 1` iff `proofVerifier.verifyReceipt(vk, stmts, proof)` returned `true`. -/
def vFnVerifyProofCall : EvmFn := {
  name := "_verifyProofCall"
  body := seqList [
    require (eLe (eAdd (getVar 34) (pushNat 32)) eCalldataSize) "InvalidProof()",
    setVar 37 (eCalldataLoad (getVar 34)), -- proof.length
    require
      (eAnd (eLe (getVar 37) (pushNat vaultMaxProofBytes))
        (eLe (eAdd (eAdd (getVar 34) (pushNat 32)) (getVar 37)) eCalldataSize))
      "InvalidProof()",
    verifyReceiptCall vSlotProofVerifier
  ]
}

/-- `fn[4]` index: validates `CrossChainCoReceiptTerms` ABI padding at calldata offset `4` and
    computes `intentId = eCrossChainIntentIdAt 4` into `var 47` (shared across all 5 cross-chain
    entrypoints to keep `DreggFiVault.bin` well below EIP-170 `24,576 B`). -/
def vFnIdxValidateCrossChainIntent : Nat := 4

/-- `fn[4] = _validateCrossChainIntentAt4`: validates `CrossChainCoReceiptTerms` at cd offset `4`
    using subroutine-private var `36`, then writes `eCrossChainIntentIdAt 4` to `var 47`. -/
def vFnValidateCrossChainIntent : EvmFn := {
  name := "_validateCrossChainIntentAt4"
  body := seqList [
    validateCrossChainTermsAbiAt 4 36,
    setVar 47 (eCrossChainIntentIdAt 4)
  ]
}

end Dreggference.Evm
