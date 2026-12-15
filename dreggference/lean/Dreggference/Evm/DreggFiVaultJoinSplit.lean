-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.DreggFiVaultCrossChain
import Dreggference.Evm.Tactics
import Dsig.Emit.TurboShake

/-!
# `DreggFiJoinSplitVault`: the EVM pool of the `Pool5JoinSplit` circuit

`DreggFiVault` hashes its tree and notes with `keccak256` (`DRGQN5K`, `DRGPN5K`). The
`Pool5JoinSplit` circuit (`PanZk.Authmesh.Pool5JoinSplitAndPoi.pool5JoinSplitCircuit`,
`dreggference-wire` `pool5_joinsplit.rs`) proves membership in a tree hashed with single-block
`TurboSHAKE256` over `Keccak-p[1600, 12]`, so no root of the keccak256 tree is a root a JoinSplit
proof can open. This contract is a second pool whose every hash is the circuit's, byte for byte:

* note commitment `TurboSHAKE256("DRGPN5\x01" || asset || amount_le8 || owner_root || app_tag || salt24)`
  (`DrgPool5Note::commitment`, `135 B`, one permutation);
* 4-ary node `TurboSHAKE256("DRGPQN1" || c0 || c1 || c2 || c3)` (`pool_spend::quad_node_hash`),
  depth `12`, empty leaf `32` zero bytes (`POOL5_QUAD_ZERO_HASHES`);
* relayer binding `TurboSHAKE256("DRGJS5/BIND/v1" || route || fee_le8 || withdraw_le8 || memo)` over
  `route = TurboSHAKE256("DRGJS5/ROUTE/v1" || recipient || relayer || target_scope)`
  (`pool5_joinsplit_binding`), recomputed here from the payout addresses so a relayer cannot swap
  the recipient, its own address, the fee, the amount or the memo;
* the 42-word public block `u16_le(42) || (u16_le(i) || u64_le(w_i))*` with
  `w_i = u64::from_le_bytes(v[8k..8k+8])` of each 32-byte value `v` in memory order
  (`Pool5JoinSplitPublic::public_io`) and the slab statements root
  `keccak256(u16_le(1) || keccak256(public_io))` (`Pool5JoinSplitPublic::statements_root`).

32-byte values cross into the circuit as their EVM memory bytes: an address is
`bytes32(uint256(uint160(a)))` (12 zero bytes, then the 20 address bytes), an asset is its token
address the same way (native ETH is `0`), and `pool_scope = target_scope` is this vault's
`keccak256("DRGPOOL5/EVM/SCOPE/v1" || chainId_be8 || address(this) || poolId)`.

`spendJoinSplit` checks the root is one this pool has had, both nullifiers are non-zero, distinct
and unspent, recomputes the binding and the statements root, has the slab verifier check the
envelope (`verifyReceipt(vkDigest, statementsRoot, envelope)`, its revert data bubbled up),
burns both nullifiers, appends both output commitments (the first with `_insertFirstOfPair`,
so the pair costs one climb of the tree, not two), and pays `public_withdraw_amount` to the
recipient and `relayer_fee` to the relayer out of the asset's liability.

The envelope (`u32_be(vkLen) || vkPayload || slabProof`) is copied to memory to be forwarded: for
the `2.94 MB` depth-12 envelope that is about `92k` words of memory, `3w + w^2/512 ≈ 16.8M` gas of
expansion on top of the calldata. `jsMaxEnvelopeBytes = 4 MiB` is a parser limit.
A cap-sized envelope exceeds a 30M gas budget even before verification. The tree
here remains depth 12. Pricing a supported size requires a full transaction.
-/

namespace Dreggference.Evm

set_option autoImplicit false

open EvmDsl

/-! ## 1. Storage, memory map and constants -/

def jsSlotInit          : Nat := 0
def jsSlotPoolId        : Nat := 1
def jsSlotPoolScope     : Nat := 2
def jsSlotVerifier      : Nat := 3
def jsSlotVk            : Nat := 4
def jsSlotNextLeafIndex : Nat := 8
def jsSlotCurrentRoot   : Nat := 9
def jsSlotZeroBase      : Nat := 10  -- slots 10..22
def jsSlotFrontierBase  : Nat := 30  -- slots 30..65

def jsMapKnownRoots : Nat := 100
def jsMapNullifiers : Nat := 101
def jsMapLiability  : Nat := 102

/-- Tree depth and capacity (`4^12`), as `POOL5_QUAD_DEPTH`. -/
def jsDepth : Nat := 12
def jsMaxLeaves : Nat := 16777216

/-- Largest envelope `spendJoinSplit` forwards (`4 MiB`). -/
def jsMaxEnvelopeBytes : Nat := 0x400000

/-- `Keccak-p` lane buffers (rounds alternate `jsKST -> jsKB -> jsKST`), `C`, round constants,
loop and scratch words (`D` lives on the stack). -/
def jsKST   : Nat := 0x1000
def jsKB    : Nat := 0x1320
def jsKC    : Nat := 0x1640
def jsKRC   : Nat := 0x1780
def jsKRound : Nat := 0x1900
def jsKLen  : Nat := 0x1920
def jsKOut  : Nat := 0x1940
def jsKTmp  : Nat := 0x1960
def jsRoute : Nat := 0x1980
/-- `TurboSHAKE256` message buffer (`160` bytes zeroed per hash). -/
def jsMB    : Nat := 0x1a00
/-- Statement record: 16 words (see `jsSR`). -/
def jsSRBase : Nat := 0x1b00
/-- Public block (`422 B`), statements-root buffer, verifier return word, outbound call. -/
def jsPB    : Nat := 0x1d40
def jsHB    : Nat := 0x1f40
def jsRet   : Nat := 0x1f80
def jsCB    : Nat := 0x2000

-- The padding MSTORE in jsFnVerifyEnvelope touches 32 bytes past the payload.
-- Total memory expansion from an empty frame, excluding calldata and callee gas.
def jsEnvelopeMemoryGas (n : Nat) : Nat :=
  let words := (jsCB + 0x84 + n + 32 + 31) / 32
  3 * words + words * words / 512

#guard jsEnvelopeMemoryGas jsMaxEnvelopeBytes > 30000000

/-- Statement-record word `k`: `0 pool_root, 1 pool_scope, 2 nf0, 3 nf1, 4 cm_out0, 5 cm_out1,
6 pub_asset, 7 withdraw, 8 fee, 9 binding, 10 poi0, 11 poi1, 12 recipient, 13 relayer, 14 memo,
15 target_scope`. -/
def jsSR (k : Nat) : Nat := jsSRBase + 32 * k

def jsM64 : Nat := 2 ^ 64 - 1

private def ld (a : Nat) : EvmStmt := eMload (pushNat a)
private def sw (a : Nat) (v : EvmStmt) : EvmStmt := mstore (pushNat a) v
private def rawOp (b : Nat) : EvmStmt := .prim (.coreOp (UInt8.ofNat b))
private def cd (off : Nat) : EvmStmt := eCalldataLoad (pushNat off)

/-! ## 2. `Keccak-p[1600, 12]` and single-block `TurboSHAKE256` -/

/-- The 12 round constants of `Keccak-p[1600, 12]`. -/
def jsRcList : List Nat :=
  [0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- `B[dst] = rotl(A[src] ^ D[src % 5], r)` (rho and pi), as `Dsig.Emit.keccakRound`. -/
def jsPiTable : List (Nat × Nat × Nat) :=
  [(0, 0, 0), (1, 6, 44), (2, 12, 43), (3, 18, 21), (4, 24, 14),
   (5, 3, 28), (6, 9, 20), (7, 10, 3), (8, 16, 45), (9, 22, 61),
   (10, 1, 1), (11, 7, 6), (12, 13, 25), (13, 19, 8), (14, 20, 18),
   (15, 4, 27), (16, 5, 36), (17, 11, 10), (18, 17, 15), (19, 23, 56),
   (20, 2, 62), (21, 8, 55), (22, 14, 39), (23, 15, 41), (24, 21, 2)]

/-- `rotl64(x, r)` of a 64-bit `x`: `DUP1 PUSH r SHL SWAP1 PUSH (64 - r) SHR OR PUSH m64 AND`. -/
def jsRotl (r : Nat) (x : EvmStmt) : EvmStmt :=
  if r % 64 == 0 then x
  else seqList [x, rawOp 0x80, pushNat r, rawOp 0x1b, rawOp 0x90, pushNat (64 - r), rawOp 0x1c,
    rawOp 0x17, pushNat jsM64, rawOp 0x16]

private def xorList : List EvmStmt → EvmStmt
  | [] => pushNat 0
  | [x] => x
  | x :: xs => eXor x (xorList xs)

private def lane (i : Nat) : Nat := jsKST + 32 * i

/-- `x * jsTriple = x | x << 64 | x << 128` for a 64-bit `x`: lanes are stored tripled, so a
rotation of a lane is one shift and one mask, `rotl(x, r) = (x3 >> (64 - r)) & m64`, and a rotation
by one of a tripled lane is the doubled `(x3 >> 63) & m128`. -/
def jsTriple : Nat := 1 + 2 ^ 64 + 2 ^ 128
def jsM128 : Nat := 2 ^ 128 - 1

private def dupN (n : Nat) : EvmStmt := rawOp (0x7f + n)
private def popS : EvmStmt := rawOp 0x50

/-- One round of `Keccak-p[1600]` from the tripled lanes at `src` to the tripled lanes at `dst`.
`C[x]` goes to `jsKC`; `D[0..4]` stay on the stack (doubled in their low 128 bits). Each output
row `y` pushes its five `B[5y + x] = rotl(A[src] ^ D[src % 5], r)` (rho and pi, `jsPiTable`), then
writes `chi` (and, for lane `0`, `iota` with `rc`) tripled to `dst`, and pops them. -/
def jsKeccakRound (src dst : Nat) (rc : EvmStmt) : EvmStmt :=
  let a (i : Nat) := ld (src + 32 * i)
  seqList (
    ((List.range 5).map fun x =>
      sw (jsKC + 32 * x) (xorList ((List.range 5).map fun y => a (5 * y + x)))) ++
    ((List.range 5).map fun x =>
      eXor (ld (jsKC + 32 * ((x + 4) % 5)))
        (eAnd (eShr (ld (jsKC + 32 * ((x + 1) % 5))) (pushNat 63)) (pushNat jsM128))) ++
    ((List.range 5).flatMap fun y =>
      ((List.range 5).flatMap fun x =>
        let (_, srcLane, r) := jsPiTable.getD (5 * y + x) (0, 0, 0)
        [a srcLane, dupN (6 - srcLane % 5 + x), rawOp 0x18, pushNat (64 - r), rawOp 0x1c,
         pushNat jsM64, rawOp 0x16]) ++
      ((List.range 5).flatMap fun x =>
        [dupN (5 - (x + 2) % 5), dupN (6 - (x + 1) % 5), rawOp 0x19, rawOp 0x16, dupN (6 - x),
         rawOp 0x18] ++
        (if y = 0 ∧ x = 0 then [rc, rawOp 0x18] else []) ++
        [pushNat jsTriple, rawOp 0x02, pushNat (dst + 32 * (5 * y + x)), rawOp 0x52]) ++
      List.replicate 5 popS) ++
    List.replicate 5 popS)

/-- Masks selecting the low byte of every 16-bit, the low half of every 32-bit and the low half
of every 64-bit group of a word. -/
def jsMask8 : Nat := (List.range 16).foldl (fun acc k => acc ||| (0xff <<< (16 * k))) 0
def jsMask16 : Nat := (List.range 8).foldl (fun acc k => acc ||| (0xffff <<< (32 * k))) 0
def jsMask32 : Nat := (List.range 4).foldl (fun acc k => acc ||| (0xffffffff <<< (64 * k))) 0

/-- Swap the halves selected by `mask` and `width`: `((x & m) << w) | ((x >> w) & m)`. -/
private def swapStep (mask width : Nat) : List EvmStmt :=
  [rawOp 0x80, pushNat mask, rawOp 0x16, pushNat width, rawOp 0x1b, rawOp 0x90,
   pushNat width, rawOp 0x1c, pushNat mask, rawOp 0x16, rawOp 0x17]

/-- Byte-reverse a 64-bit value (`u64::to_le_bytes` as a big-endian word and back). -/
def jsBswap64 (x : EvmStmt) : EvmStmt :=
  seqList ([x] ++ swapStep 0x00ff00ff00ff00ff 8 ++ swapStep 0x0000ffff0000ffff 16 ++
    [rawOp 0x80, pushNat 32, rawOp 0x1b, rawOp 0x90, pushNat 32, rawOp 0x1c, rawOp 0x17,
     pushNat jsM64, rawOp 0x16])

def jsFnIdxBswap   : Nat := 0
def jsFnIdxPermute : Nat := 1
def jsFnIdxTshake  : Nat := 2
def jsFnIdxInsert  : Nat := 3
def jsFnIdxBinding : Nat := 4
def jsFnIdxRoot    : Nat := 5
def jsFnIdxPull    : Nat := 6
def jsFnIdxPayOut  : Nat := 7
def jsFnIdxVerify  : Nat := 8
def jsFnIdxInsertFirst : Nat := 9

/-- `fn 0`: byte-reverse each 64-bit group of the word at `jsKTmp`, in place. -/
def jsFnBswapLanes : EvmFn := {
  name := "_bswap_lanes"
  body := sw jsKTmp (seqList ([ld jsKTmp] ++ swapStep jsMask8 8 ++ swapStep jsMask16 16 ++
    swapStep jsMask32 32))
}

/-- `fn 1`: `Keccak-p[1600, 12]` on the 25 tripled lanes at `jsKST`, two rounds per iteration
(`jsKST -> jsKB -> jsKST`). -/
def jsFnPermute : EvmFn := {
  name := "_keccak_p12"
  body :=
    let rc := eMload (eAdd (pushNat jsKRC) (eShl (ld jsKRound) (pushNat 5)))
    let inc := sw jsKRound (eAdd (ld jsKRound) (pushNat 1))
    seqList (
      (jsRcList.zipIdx.map fun (rc, i) => sw (jsKRC + 32 * i) (pushNat rc)) ++
      [sw jsKRound (pushNat 0),
       whileDo (eLt (ld jsKRound) (pushNat 12))
         (seqList [jsKeccakRound jsKST jsKB rc, inc, jsKeccakRound jsKB jsKST rc, inc])])
}

/-- `fn 2`: `TurboSHAKE256(msg, 0x1F)[0..32]` of the `jsKLen ≤ 135` bytes at `jsMB` (bytes
`jsKLen..136` zero) into `jsKOut`: lanes are the little-endian 8-byte groups of the rate block,
the domain byte `0x1F` goes at `jsKLen` and `0x80` at byte `135`. -/
def jsFnTshake : EvmFn := {
  name := "_turboshake256_1blk"
  body := seqList (
    ((List.range 4).flatMap fun k =>
      [sw jsKTmp (ld (jsMB + 32 * k)), .callFn jsFnIdxBswap,
       sw (lane (4 * k)) (eShr (ld jsKTmp) (pushNat 192)),
       sw (lane (4 * k + 1)) (eAnd (eShr (ld jsKTmp) (pushNat 128)) (pushNat jsM64)),
       sw (lane (4 * k + 2)) (eAnd (eShr (ld jsKTmp) (pushNat 64)) (pushNat jsM64)),
       sw (lane (4 * k + 3)) (eAnd (ld jsKTmp) (pushNat jsM64))]) ++
    [sw jsKTmp (ld (jsMB + 128)), .callFn jsFnIdxBswap,
     sw (lane 16) (eShr (ld jsKTmp) (pushNat 192))] ++
    ((List.range 8).map fun i => sw (lane (17 + i)) (pushNat 0)) ++
    [mstore (eAdd (pushNat jsKST) (eShl (eShr (ld jsKLen) (pushNat 3)) (pushNat 5)))
       (eXor (eMload (eAdd (pushNat jsKST) (eShl (eShr (ld jsKLen) (pushNat 3)) (pushNat 5))))
         (eShl (pushNat 0x1F) (eShl (eAnd (ld jsKLen) (pushNat 7)) (pushNat 3)))),
     sw (lane 16) (eXor (ld (lane 16)) (pushNat (0x80 <<< 56)))] ++
    ((List.range 17).map fun i => sw (lane i) (eMul (ld (lane i)) (pushNat jsTriple))) ++
    [.callFn jsFnIdxPermute,
     sw jsKTmp (eOr (eShl (eAnd (ld (lane 0)) (pushNat jsM64)) (pushNat 192))
       (eOr (eShl (eAnd (ld (lane 1)) (pushNat jsM64)) (pushNat 128))
         (eOr (eShl (eAnd (ld (lane 2)) (pushNat jsM64)) (pushNat 64)) (eAnd (ld (lane 3)) (pushNat jsM64))))),
     .callFn jsFnIdxBswap,
     sw jsKOut (ld jsKTmp)])
}

/-- A field of a `TurboSHAKE256` message: a 32-byte value in memory order, a `u64` written
little-endian, or a left-aligned `bytes24`. -/
inductive TsField where
  | b32 (e : EvmStmt)
  | u64le (e : EvmStmt)
  | b24 (e : EvmStmt)

def TsField.len : TsField → Nat
  | .b32 _ => 32
  | .u64le _ => 8
  | .b24 _ => 24

/-- Zero `jsMB[0..160)`, write `tag` then `fields` in order, set `jsKLen`. -/
def jsTsPack (tag : List UInt8) (fields : List TsField) : EvmStmt :=
  let step (acc : List EvmStmt × Nat) (f : TsField) : List EvmStmt × Nat :=
    let (rev, off) := acc
    let w := match f with
      | .b32 e => mstore (pushNat (jsMB + off)) e
      | .u64le e => mstore (pushNat (jsMB + off)) (eShl (jsBswap64 e) (pushNat 192))
      | .b24 e => mstore (pushNat (jsMB + off)) e
    (w :: rev, off + f.len)
  let (rev, total) := fields.foldl step ([], tag.length)
  seqList (
    ((List.range 5).map fun k => sw (jsMB + 32 * k) (pushNat 0)) ++
    [sw jsMB (pushWord (bytesToWordBE (tag ++ List.replicate (32 - tag.length) 0)))] ++
    rev.reverse ++ [sw jsKLen (pushNat total)])

/-- The digest of `tag || fields` (pushes one word). Field expressions must not hash. -/
def eTsHash (tag : List UInt8) (fields : List TsField) : EvmStmt :=
  seqList [jsTsPack tag fields, .callFn jsFnIdxTshake, ld jsKOut]

def jsNodeTag : List UInt8 := asciiBytes "DRGPQN1"
def jsNoteTag : List UInt8 := asciiBytes "DRGPN5" ++ [0x01]
def jsRouteTag : List UInt8 := asciiBytes "DRGJS5/ROUTE/v1"
def jsBindTag : List UInt8 := asciiBytes "DRGJS5/BIND/v1"

/-- `quad_node_hash([c0, c1, c2, c3])`. -/
def eJsQuad (c0 c1 c2 c3 : EvmStmt) : EvmStmt :=
  eTsHash jsNodeTag [.b32 c0, .b32 c1, .b32 c2, .b32 c3]

/-- `DrgPool5Note::commitment` (`salt` a left-aligned `bytes24`). -/
def eJsNote (asset amount ownerRoot appTag salt : EvmStmt) : EvmStmt :=
  eTsHash jsNoteTag [.b32 asset, .u64le amount, .b32 ownerRoot, .b32 appTag, .b24 salt]

/-! ## 3. Tree insertion, binding, statements root, verifier call -/

/-- `fn 3 = _insertLeaf`: `var 32 = cm` -> `var 47 = leafIdx`; the frontier insertion of
`DreggFiVault._insertLeaf` with the circuit's node hash. Every root it produces is known. -/
def jsFnInsertLeaf : EvmFn := {
  name := "_insertLeaf"
  body := seqList [
    setVar 37 (eSload (pushNat jsSlotNextLeafIndex)),
    require (eLt (getVar 37) (pushNat jsMaxLeaves)) "PoolFull()",
    setVar 38 (getVar 32),
    setVar 39 (getVar 37),
    setVar 40 (pushNat 0),
    whileDo (eLt (getVar 40) (pushNat jsDepth)) (seqList [
      setVar 41 (eAnd (getVar 39) (pushNat 3)),
      setVar 42 (eSload (eAdd (pushNat jsSlotZeroBase) (getVar 40))),
      setVar 43 (eAdd (pushNat jsSlotFrontierBase) (eMul (pushNat 3) (getVar 40))),
      ifThenElse (eEq (getVar 41) (pushNat 0))
        (seqList [
          sstore (getVar 43) (getVar 38),
          setVar 38 (eJsQuad (getVar 38) (getVar 42) (getVar 42) (getVar 42))
        ])
        (ifThenElse (eEq (getVar 41) (pushNat 1))
          (seqList [
            sstore (eAdd (getVar 43) (pushNat 1)) (getVar 38),
            setVar 38 (eJsQuad (eSload (getVar 43)) (getVar 38) (getVar 42) (getVar 42))
          ])
          (ifThenElse (eEq (getVar 41) (pushNat 2))
            (seqList [
              sstore (eAdd (getVar 43) (pushNat 2)) (getVar 38),
              setVar 38 (eJsQuad (eSload (getVar 43)) (eSload (eAdd (getVar 43) (pushNat 1)))
                (getVar 38) (getVar 42))
            ])
            (setVar 38 (eJsQuad (eSload (getVar 43)) (eSload (eAdd (getVar 43) (pushNat 1)))
              (eSload (eAdd (getVar 43) (pushNat 2))) (getVar 38))))),
      setVar 39 (eShr (getVar 39) (pushNat 2)),
      setVar 40 (eAdd (getVar 40) (pushNat 1))
    ]),
    sstore (pushNat jsSlotNextLeafIndex) (eAdd (getVar 37) (pushNat 1)),
    sstore (pushNat jsSlotCurrentRoot) (getVar 38),
    sstoreMap (getVar 38) jsMapKnownRoots (pushNat 1),
    emitEvent "NoteInserted(uint32,bytes32,bytes32)" [getVar 37, getVar 32] [getVar 38],
    setVar 47 (getVar 37)
  ]
}

/-- `fn 9 = _insertFirstOfPair`: `var 32 = cm` -> `var 47 = leafIdx`, for a leaf the caller
appends `_insertLeaf` right after. Climbing from the leaf, at the first level where this node and
the next leaf's node share a parent, the node goes into the frontier and the climb stops: every
node above it is recomputed (and stored) by the next insertion, which reads this one from the
frontier. Below that level this node is its parent's fourth child (`pos = 3`), so it is hashed up
as `_insertLeaf` does. Neither the root nor the known roots change here. -/
def jsFnInsertFirstOfPair : EvmFn := {
  name := "_insertFirstOfPair"
  body := seqList [
    setVar 37 (eSload (pushNat jsSlotNextLeafIndex)),
    require (eLt (eAdd (getVar 37) (pushNat 1)) (pushNat jsMaxLeaves)) "PoolFull()",
    setVar 38 (getVar 32),
    setVar 39 (getVar 37),
    setVar 40 (pushNat 0),
    setVar 44 (pushNat 1),
    whileDo (eAnd (getVar 44) (eLt (getVar 40) (pushNat jsDepth))) (seqList [
      setVar 43 (eAdd (pushNat jsSlotFrontierBase) (eMul (pushNat 3) (getVar 40))),
      ifThenElse (eEq (eShr (getVar 39) (pushNat 2)) (eShr (eAdd (getVar 39) (pushNat 1)) (pushNat 2)))
        (seqList [
          sstore (eAdd (getVar 43) (eAnd (getVar 39) (pushNat 3))) (getVar 38),
          setVar 44 (pushNat 0)
        ])
        (seqList [
          setVar 38 (eJsQuad (eSload (getVar 43)) (eSload (eAdd (getVar 43) (pushNat 1)))
            (eSload (eAdd (getVar 43) (pushNat 2))) (getVar 38)),
          setVar 39 (eShr (getVar 39) (pushNat 2)),
          setVar 40 (eAdd (getVar 40) (pushNat 1))
        ])
    ]),
    sstore (pushNat jsSlotNextLeafIndex) (eAdd (getVar 37) (pushNat 1)),
    emitEvent "NoteInserted(uint32,bytes32,bytes32)" [getVar 37, getVar 32] [pushNat 0],
    setVar 47 (getVar 37)
  ]
}

/-- `fn 4`: `jsSR 9 := pool5_joinsplit_binding(recipient = jsSR 12, relayer = jsSR 13,
fee = jsSR 8, withdraw = jsSR 7, target_scope = jsSR 15, memo = jsSR 14)`. -/
def jsFnBinding : EvmFn := {
  name := "_relayerBinding"
  body := seqList [
    sw jsRoute (eTsHash jsRouteTag [.b32 (ld (jsSR 12)), .b32 (ld (jsSR 13)), .b32 (ld (jsSR 15))]),
    sw (jsSR 9) (eTsHash jsBindTag
      [.b32 (ld jsRoute), .u64le (ld (jsSR 8)), .u64le (ld (jsSR 7)), .b32 (ld (jsSR 14))])
  ]
}

/-- The public-word source of word `i` of the 42: `(record word, chunk)` of a 32-byte value, or
the record word of a `u64`. -/
def jsPubWordSrc (i : Nat) : Sum (Nat × Nat) Nat :=
  if i < 28 then .inl (i / 4, i % 4)
  else if i = 28 then .inr 7
  else if i = 29 then .inr 8
  else .inl (9 + (i - 30) / 4, (i - 30) % 4)

/-- The 8 memory bytes (as a 64-bit big-endian value) that word `i` contributes to the block. -/
def jsPubChunk (i : Nat) : EvmStmt :=
  match jsPubWordSrc i with
  | .inl (f, 0) => eShr (ld (jsSR f)) (pushNat 192)
  | .inl (f, 3) => eAnd (ld (jsSR f)) (pushNat jsM64)
  | .inl (f, k) => eAnd (eShr (ld (jsSR f)) (pushNat (192 - 64 * k))) (pushNat jsM64)
  | .inr f => jsBswap64 (ld (jsSR f))

/-- `fn 5`: `var 47 := keccak256(u16_le(1) || keccak256(public_io))` over the record. -/
def jsFnStatementsRoot : EvmFn := {
  name := "_statementsRoot"
  body := seqList (
    [sw jsPB (pushNat (42 <<< 248))] ++
    ((List.range 42).map fun i =>
      sw (jsPB + 2 + 10 * i)
        (if i = 0 then eShl (jsPubChunk i) (pushNat 176)
         else eOr (pushNat (i <<< 248)) (eShl (jsPubChunk i) (pushNat 176)))) ++
    [sw jsHB (pushNat (1 <<< 248)),
     sw (jsHB + 2) (eKeccakMem (pushNat jsPB) (pushNat 422)),
     setVar 47 (eKeccakMem (pushNat jsHB) (pushNat 34))])
}

/-- `fn 8`: `var 32 = vkDigest, var 33 = statementsRoot, var 34 = calldata offset of the envelope
length word`. `STATICCALL`s `verifyReceipt(bytes32,bytes32,bytes)` on the pinned verifier; a revert
is re-raised with its data, a return other than `true` is `InvalidProof()`. -/
def jsFnVerifyEnvelope : EvmFn := {
  name := "_verifyEnvelope"
  body := seqList [
    require (eLe (eAdd (getVar 34) (pushNat 32)) eCalldataSize) "InvalidProof()",
    setVar 37 (eCalldataLoad (getVar 34)),
    require
      (eAnd (eLe (getVar 37) (pushNat jsMaxEnvelopeBytes))
        (eLe (eAdd (eAdd (getVar 34) (pushNat 32)) (getVar 37)) eCalldataSize))
      "InvalidProof()",
    sw jsCB (pushWord (abiSelectorLeftWord "verifyReceipt(bytes32,bytes32,bytes)")),
    sw (jsCB + 0x04) (getVar 32),
    sw (jsCB + 0x24) (getVar 33),
    sw (jsCB + 0x44) (pushNat 96),
    sw (jsCB + 0x64) (getVar 37),
    mstore (eAdd (pushNat (jsCB + 0x84)) (getVar 37)) (pushNat 0),
    calldataCopy (pushNat (jsCB + 0x84)) (eAdd (getVar 34) (pushNat 32)) (getVar 37),
    setVar 38 (eAdd (pushNat 132) (eMul (pushNat 32) (eDiv (eAdd (getVar 37) (pushNat 31)) (pushNat 32)))),
    sw jsRet (pushNat 0),
    setVar 39 (eStaticCall eGas (eSload (pushNat jsSlotVerifier)) (pushNat jsCB) (getVar 38)
      (pushNat jsRet) (pushNat 32)),
    bubbleRevertIfZero 39,
    require (eAnd (eGe eReturndataSize (pushNat 32)) (eEq (ld jsRet) (pushNat 1))) "InvalidProof()"
  ]
}

/-! ## 4. Entry points -/

/-- `initialize(bytes32 poolId, address proofVerifier, bytes32 joinSplitVkDigest)`: write-once. -/
def jsInitialize : EvmStmt :=
  seqList [
    vRequireNonPayable,
    requireCalldataMin 100,
    require (eIsZero (eSload (pushNat jsSlotInit))) "InvalidConfig()",
    setVar 1 (cd 4),
    decodeAbiUintToVar 160 (pushNat 36) 2,
    setVar 3 (cd 68),
    whenDo (eOr (eIsZero (getVar 1)) (eOr (eIsZero (getVar 2))
        (eOr (eIsZero (getVar 3)) (eNe (eShr eChainId (pushNat 64)) (pushNat 0)))))
      (revertErr "InvalidConfig()"),
    sstore (pushNat jsSlotInit) (pushNat 1),
    sstore (pushNat jsSlotPoolId) (getVar 1),
    sstore (pushNat jsSlotPoolScope) (eEvmPoolScope eChainId eAddress (getVar 1)),
    sstore (pushNat jsSlotVerifier) (getVar 2),
    sstore (pushNat jsSlotVk) (getVar 3),
    setVar 4 (pushNat 0),
    sstore (pushNat jsSlotZeroBase) (pushNat 0),
    setVar 5 (pushNat 1),
    whileDo (eLe (getVar 5) (pushNat jsDepth)) (seqList [
      setVar 4 (eJsQuad (getVar 4) (getVar 4) (getVar 4) (getVar 4)),
      sstore (eAdd (pushNat jsSlotZeroBase) (getVar 5)) (getVar 4),
      setVar 5 (eAdd (getVar 5) (pushNat 1))
    ]),
    sstore (pushNat jsSlotCurrentRoot) (getVar 4),
    sstoreMap (getVar 4) jsMapKnownRoots (pushNat 1),
    stopOk
  ]

def jsRequireInitialized : EvmStmt :=
  require (eEq (eSload (pushNat jsSlotInit)) (pushNat 1)) "InvalidConfig()"

/-- Credit `amount` (var `amt`) of `asset` (var `as`) as the note `cm` (var `c`), insert it,
log it and return `(leafIndex, cm)`. -/
def jsCreditAndInsert (as amt c : Nat) : EvmStmt :=
  seqList [
    setVar 10 (eAdd (eSloadMap (getVar as) jsMapLiability) (getVar amt)),
    require (eIsZero (eShr (getVar 10) (pushNat 128))) "AmountOverflow()",
    sstoreMap (getVar as) jsMapLiability (getVar 10),
    setVar 32 (getVar c),
    .callFn jsFnIdxInsert,
    setVar 11 (getVar 47),
    emitEvent "JoinSplitDeposit(bytes32,uint32,bytes32,uint64)"
      [getVar as, getVar 11, getVar c] [getVar amt],
    vReleaseOuterAndReturn [getVar 11, getVar c]
  ]

/-- `depositEth(bytes32 ownerRoot, bytes24 salt)`: a standard note of `msg.value` wei. -/
def jsDepositEth : EvmStmt :=
  seqList [
    vAcquireOuterMutex,
    jsRequireInitialized,
    requireCalldataMin 68,
    setVar 1 (cd 4),
    decodeAbiFixedBytesToVar 24 (pushNat 36) 2,
    whenDo (eOr (eIsZero eCallvalue) (eNe (eShr eCallvalue (pushNat 64)) (pushNat 0)))
      (revertErr "ZeroAmount()"),
    setVar 3 eCallvalue,
    setVar 4 (pushNat 0),
    setVar 5 (eJsNote (getVar 4) (getVar 3) (getVar 1) (pushNat 0) (getVar 2)),
    jsCreditAndInsert 4 3 5
  ]

/-- `depositErc20(address token, uint64 amount, bytes32 ownerRoot, bytes24 salt)`: a standard
note of the amount the vault actually received. -/
def jsDepositErc20 : EvmStmt :=
  seqList [
    vAcquireOuterMutex,
    jsRequireInitialized,
    vRequireNonPayable,
    requireCalldataMin 132,
    decodeAbiUintToVar 160 (pushNat 4) 4,
    decodeAbiUintToVar 64 (pushNat 36) 6,
    setVar 1 (cd 68),
    decodeAbiFixedBytesToVar 24 (pushNat 100) 2,
    whenDo (eOr (eIsZero (getVar 4)) (eIsZero (getVar 6))) (revertErr "ZeroAmount()"),
    setVar 32 (getVar 4),
    setVar 33 eCaller,
    setVar 34 (getVar 6),
    .callFn jsFnIdxPull,
    setVar 3 (getVar 47),
    require (eIsZero (eShr (getVar 3) (pushNat 64))) "AmountOverflow()",
    setVar 5 (eJsNote (getVar 4) (getVar 3) (getVar 1) (pushNat 0) (getVar 2)),
    jsCreditAndInsert 4 3 5
  ]

/-- `JoinSplitParams` at calldata `4` (13 static words):
`4 poolRoot, 36 nf0, 68 nf1, 100 cmOut0, 132 cmOut1, 164 pubAsset, 196 publicWithdrawAmount (uint64),
228 relayerFee (uint64), 260 recipient (address), 292 relayer (address), 324 memoHash,
356 poiLinkCommit0, 388 poiLinkCommit1`. Decodes the typed words into vars `1..4` and fills the
statement record with this vault's scope; the caller then runs `_relayerBinding` and
`_statementsRoot`. -/
def jsLoadParams : EvmStmt :=
  seqList [
    decodeAbiUintToVar 64 (pushNat 196) 1,
    decodeAbiUintToVar 64 (pushNat 228) 2,
    decodeAbiUintToVar 160 (pushNat 260) 3,
    decodeAbiUintToVar 160 (pushNat 292) 4,
    sw (jsSR 0) (cd 4),
    sw (jsSR 1) (eSload (pushNat jsSlotPoolScope)),
    sw (jsSR 2) (cd 36),
    sw (jsSR 3) (cd 68),
    sw (jsSR 4) (cd 100),
    sw (jsSR 5) (cd 132),
    sw (jsSR 6) (cd 164),
    sw (jsSR 7) (getVar 1),
    sw (jsSR 8) (getVar 2),
    sw (jsSR 10) (cd 356),
    sw (jsSR 11) (cd 388),
    sw (jsSR 12) (getVar 3),
    sw (jsSR 13) (getVar 4),
    sw (jsSR 14) (cd 324),
    sw (jsSR 15) (ld (jsSR 1))
  ]

def jsSpendSig : String :=
  "spendJoinSplit((bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,uint64,uint64,address,address,bytes32,bytes32,bytes32),bytes)"

/-- `spendJoinSplit(JoinSplitParams, bytes envelope)`. -/
def jsSpendJoinSplit : EvmStmt :=
  seqList [
    vAcquireOuterMutex,
    jsRequireInitialized,
    vRequireNonPayable,
    requireCalldataMin 484,
    jsLoadParams,
    setVar 5 (cd 420),
    require
      (eAnd (eGe (getVar 5) (pushNat 448))
        (eAnd (eLe (getVar 5) (pushNat jsMaxEnvelopeBytes))
          (eLe (eAdd (pushNat 36) (getVar 5)) eCalldataSize)))
      "InvalidTerms()",
    require (eNe (eSloadMap (cd 4) jsMapKnownRoots) (pushNat 0)) "UnknownRoot()",
    setVar 6 (cd 36),
    setVar 7 (cd 68),
    whenDo (eOr (eIsZero (getVar 6)) (eIsZero (getVar 7))) (revertErr "ZeroNullifier()"),
    whenDo (eEq (getVar 6) (getVar 7)) (revertErr "DuplicateNullifier()"),
    whenDo (eOr (eNe (eSloadMap (getVar 6) jsMapNullifiers) (pushNat 0))
               (eNe (eSloadMap (getVar 7) jsMapNullifiers) (pushNat 0)))
      (revertErr "NullifierAlreadySpent()"),
    setVar 8 (cd 164),
    setVar 9 (eAdd (getVar 1) (getVar 2)),
    whenDo (eGt (getVar 9) (pushNat 0)) (seqList [
      require (eIsZero (eShr (getVar 8) (pushNat 160))) "InvalidTerms()",
      require (eGe (eSloadMap (getVar 8) jsMapLiability) (getVar 9)) "InsufficientVaultLiability()"
    ]),
    whenDo (eAnd (eGt (getVar 1) (pushNat 0)) (eIsZero (getVar 3))) (revertErr "InvalidTerms()"),
    whenDo (eAnd (eGt (getVar 2) (pushNat 0)) (eIsZero (getVar 4))) (revertErr "InvalidTerms()"),
    .callFn jsFnIdxBinding,
    .callFn jsFnIdxRoot,
    setVar 10 (getVar 47),
    setVar 32 (eSload (pushNat jsSlotVk)),
    setVar 33 (getVar 10),
    setVar 34 (eAdd (pushNat 4) (getVar 5)),
    .callFn jsFnIdxVerify,
    sstoreMap (getVar 6) jsMapNullifiers (pushNat 1),
    sstoreMap (getVar 7) jsMapNullifiers (pushNat 1),
    setVar 32 (cd 100),
    .callFn jsFnIdxInsertFirst,
    setVar 11 (getVar 47),
    setVar 32 (cd 132),
    .callFn jsFnIdxInsert,
    whenDo (eGt (getVar 9) (pushNat 0))
      (sstoreMap (getVar 8) jsMapLiability (eSub (eSloadMap (getVar 8) jsMapLiability) (getVar 9))),
    whenDo (eGt (getVar 1) (pushNat 0)) (seqList [
      setVar 32 (getVar 8), setVar 33 (getVar 3), setVar 34 (getVar 1), .callFn jsFnIdxPayOut]),
    whenDo (eGt (getVar 2) (pushNat 0)) (seqList [
      setVar 32 (getVar 8), setVar 33 (getVar 4), setVar 34 (getVar 2), .callFn jsFnIdxPayOut]),
    emitEvent "JoinSplitSpend(bytes32,bytes32,bytes32,uint64,uint64,address,address,bytes32,uint32,bytes32)"
      [getVar 6, getVar 7, getVar 8]
      [getVar 1, getVar 2, getVar 3, getVar 4, cd 324, getVar 11, getVar 10],
    vReleaseOuterAndStop
  ]

def jsParamsTuple : String :=
  "(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,uint64,uint64,address,address,bytes32,bytes32,bytes32)"

private def view (body : List EvmStmt) : EvmStmt := seqList (vRequireNonPayable :: body)

/-- Read-only entry points. -/
def jsViewRoutes : List (String × EvmStmt) := [
  ("joinSplitStatementsRoot(" ++ jsParamsTuple ++ ")", view [
    requireCalldataMin 420, jsLoadParams, .callFn jsFnIdxBinding, .callFn jsFnIdxRoot,
    returnWords [getVar 47, ld (jsSR 9)]]),
  ("joinSplitStatementsRootRaw(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,uint64,uint64,bytes32,bytes32,bytes32)",
    view ([requireCalldataMin 388,
      decodeAbiUintToVar 64 (pushNat 228) 1,
      decodeAbiUintToVar 64 (pushNat 260) 2] ++
      ((List.range 7).map fun k => sw (jsSR k) (cd (4 + 32 * k))) ++
      [sw (jsSR 7) (getVar 1), sw (jsSR 8) (getVar 2),
       sw (jsSR 9) (cd 292), sw (jsSR 10) (cd 324), sw (jsSR 11) (cd 356),
       .callFn jsFnIdxRoot, returnWords [getVar 47]])),
  ("joinSplitBinding(bytes32,bytes32,uint64,uint64,bytes32,bytes32)", view [
    requireCalldataMin 196,
    decodeAbiUintToVar 64 (pushNat 68) 1,
    decodeAbiUintToVar 64 (pushNat 100) 2,
    sw (jsSR 12) (cd 4), sw (jsSR 13) (cd 36), sw (jsSR 8) (getVar 1), sw (jsSR 7) (getVar 2),
    sw (jsSR 15) (cd 132), sw (jsSR 14) (cd 164),
    .callFn jsFnIdxBinding, returnWords [ld (jsSR 9)]]),
  ("noteCommitment(bytes32,uint64,bytes32,bytes32,bytes24)", view [
    requireCalldataMin 164,
    decodeAbiUintToVar 64 (pushNat 36) 1,
    decodeAbiFixedBytesToVar 24 (pushNat 132) 2,
    setVar 3 (eJsNote (cd 4) (getVar 1) (cd 68) (cd 100) (getVar 2)),
    returnWords [getVar 3]]),
  ("quadNodeHash(bytes32,bytes32,bytes32,bytes32)", view [
    requireCalldataMin 132,
    setVar 1 (eJsQuad (cd 4) (cd 36) (cd 68) (cd 100)),
    returnWords [getVar 1]]),
  ("MAX_LEAVES()", view [returnWords [pushNat jsMaxLeaves]]),
  ("MAX_ENVELOPE_BYTES()", view [returnWords [pushNat jsMaxEnvelopeBytes]]),
  ("poolId()", view [returnWords [eSload (pushNat jsSlotPoolId)]]),
  ("poolScope()", view [returnWords [eSload (pushNat jsSlotPoolScope)]]),
  ("proofVerifier()", view [returnWords [eSload (pushNat jsSlotVerifier)]]),
  ("joinSplitVkDigest()", view [returnWords [eSload (pushNat jsSlotVk)]]),
  ("nextLeafIndex()", view [returnWords [eSload (pushNat jsSlotNextLeafIndex)]]),
  ("currentRoot()", view [returnWords [eSload (pushNat jsSlotCurrentRoot)]]),
  ("zeroHashes(uint256)", view [
    requireCalldataMin 36,
    require (eLe (cd 4) (pushNat jsDepth)) "InvalidTerms()",
    returnWords [eSload (eAdd (pushNat jsSlotZeroBase) (cd 4))]]),
  ("knownRoots(bytes32)", view [requireCalldataMin 36, returnWords [eSloadMap (cd 4) jsMapKnownRoots]]),
  ("nullifiers(bytes32)", view [requireCalldataMin 36, returnWords [eSloadMap (cd 4) jsMapNullifiers]]),
  ("vaultLiability(bytes32)", view [requireCalldataMin 36, returnWords [eSloadMap (cd 4) jsMapLiability]])
]

/-- Single-source structured EVM program of `DreggFiJoinSplitVault`. -/
def dreggFiJoinSplitVaultProg : EvmProg := {
  fns := #[jsFnBswapLanes, jsFnPermute, jsFnTshake, jsFnInsertLeaf, jsFnBinding, jsFnStatementsRoot,
    vFnPullErc20Exact, vFnTransferAssetOut, jsFnVerifyEnvelope, jsFnInsertFirstOfPair]
  main := selectorDispatch ([
    (jsSpendSig, jsSpendJoinSplit),
    ("depositEth(bytes32,bytes24)", jsDepositEth),
    ("depositErc20(address,uint64,bytes32,bytes24)", jsDepositErc20),
    ("initialize(bytes32,address,bytes32)", jsInitialize)
  ] ++ jsViewRoutes) (revertErr "InvalidConfig()")
}

/-! ## 5. Known answers through `EvmProg.eval`

The compiled program's hashes against the model `Dsig.Emit.turboShake256List (tag ++ body) 0x1F 32`
and against `dreggference-wire` constants: `POOL5_QUAD_ZERO_HASHES[1]` and the
`relayer_recipient_binding` words of the `pool5_joinsplit_d12` fixture statement (recipient
`[0xDD; 32]`, relayer `[0xCC; 32]`, fee `20`, withdraw `80`, target scope `[0xBB; 32]`, memo
`[0xEE; 32]`). -/

namespace JsKat

def ctx (calldata : List UInt8) : Jaune.CallContext :=
  { (default : Jaune.CallContext) with
    caller := 0x1111111111111111111111111111111111111111
    recipient := 0x2222222222222222222222222222222222222222
    calldata := calldata
    block := { (default : Jaune.BlockContext) with
      fork := .osaka, number := 1, timestamp := 1700000000, gasLimit := 30000000, chainId := 1 } }

def state0 : Jaune.Frame.State :=
  { machine := { stack := [], memory := .empty, gasLeft := 1000000000,
                 stateGas := { left := 0, baseline := 0, spilled := 0, committedSpill := 0 }, returnData := [] }
    world := { state := .empty, transientStorage := .empty }
    substate := { logs := [], refund := 0, selfDestructs := .emptyWithCapacity,
                  accessedAddresses := .emptyWithCapacity, accessedStorageKeys := .emptyWithCapacity,
                  touchedAccounts := .emptyWithCapacity }
    trail := { createdAccounts := .emptyWithCapacity } }

/-- The output of a successful call, `none` when it reverts or halts. -/
def runOut (calldata : List UInt8) : Option (List UInt8) :=
  match dreggFiJoinSplitVaultProg.eval (ctx calldata) state0 with
  | .ok e => if e.failed then none else some e.output
  | .error _ => none

def sel (sig : String) : List UInt8 := natToBytesBE 4 (abiSelector32 sig).toNat
def w32 (n : Nat) : List UInt8 := natToBytesBE 32 n
def rep (n : Nat) (b : UInt8) : List UInt8 := List.replicate n b
def model (tag body : List UInt8) : List UInt8 := Dsig.Emit.turboShake256List (tag ++ body) 0x1F 32
def le8 (n : Nat) : List UInt8 := (natToBytesBE 8 n).reverse
def unhex (s : String) : List UInt8 :=
  let v (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  let rec go : List Char → List UInt8
    | a :: b :: rest => (16 * v a + v b).toUInt8 :: go rest
    | _ => []
  go s.toList

def callQuad (c : List (List UInt8)) : Option (List UInt8) :=
  runOut (sel "quadNodeHash(bytes32,bytes32,bytes32,bytes32)" ++ c.flatten)
def callNote (asset : List UInt8) (amount : Nat) (owner appTag : List UInt8) (salt : List UInt8) :
    Option (List UInt8) :=
  runOut (sel "noteCommitment(bytes32,uint64,bytes32,bytes32,bytes24)" ++ asset ++ w32 amount ++
    owner ++ appTag ++ salt ++ rep 8 0)
def callBinding (recipient relayer : List UInt8) (fee withdraw : Nat) (scope memo : List UInt8) :
    Option (List UInt8) :=
  runOut (sel "joinSplitBinding(bytes32,bytes32,uint64,uint64,bytes32,bytes32)" ++ recipient ++
    relayer ++ w32 fee ++ w32 withdraw ++ scope ++ memo)

end JsKat

open JsKat in
#guard callQuad [rep 32 0, rep 32 0, rep 32 0, rep 32 0] ==
  some (unhex "3f410f43bb33b782b0012147de486ff7947ccc2ee3e45ac1524f9f9b779f7415")

open JsKat in
#guard callQuad [rep 32 1, rep 32 0x7f, rep 32 0x80, rep 32 0xff] ==
  some (model jsNodeTag (rep 32 1 ++ rep 32 0x7f ++ rep 32 0x80 ++ rep 32 0xff))

open JsKat in
#guard callNote (rep 32 0x07) 700 (rep 32 0x5a) (rep 32 0) (rep 24 0x11) ==
  some (model jsNoteTag (rep 32 0x07 ++ le8 700 ++ rep 32 0x5a ++ rep 32 0 ++ rep 24 0x11))

open JsKat in
#guard callNote (rep 12 0 ++ rep 20 0xab) (2 ^ 64 - 1) (rep 32 0xc3) (rep 32 0x09) (rep 24 0xfe) ==
  some (model jsNoteTag (rep 12 0 ++ rep 20 0xab ++ le8 (2 ^ 64 - 1) ++ rep 32 0xc3 ++ rep 32 0x09 ++
    rep 24 0xfe))

open JsKat in
#guard callBinding (rep 32 0xDD) (rep 32 0xCC) 20 80 (rep 32 0xBB) (rep 32 0xEE) ==
  some (unhex "41ec909e631c5ad32cce08674e96fb8517722279f7747d855ebf362110bc14cb")

open JsKat in
#guard callBinding (rep 32 0xDD) (rep 32 0xCC) 20 80 (rep 32 0xBB) (rep 32 0xEE) ==
  some (model jsBindTag
    (model jsRouteTag (rep 32 0xDD ++ rep 32 0xCC ++ rep 32 0xBB) ++ le8 20 ++ le8 80 ++ rep 32 0xEE))

-- A `bytes24` salt with dirty padding is refused.
open JsKat in
#guard (runOut (sel "noteCommitment(bytes32,uint64,bytes32,bytes32,bytes24)" ++ rep 32 0 ++ w32 1 ++
  rep 32 0 ++ rep 32 0 ++ rep 24 0x11 ++ rep 7 0 ++ [1])).isNone

-- The bytecode fits EIP-170.
#guard match dreggFiJoinSplitVaultProg.compile with | .ok c => c.size ≤ maxCodeSize | .error _ => false

/-! ## 6. Refinement and guard theorems -/

/-- The emitted `DreggFiJoinSplitVault.bin` refines `dreggFiJoinSplitVaultProg` under `Jaune`. -/
theorem dreggFiJoinSplitVault_refine (code : ByteArray)
    (hComp : EvmProg.compile dreggFiJoinSplitVaultProg = .ok code)
    (f : Jaune.Frame) (hCode : f.message.context.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    (Jaune.Frame.run ⟨0, f.message.context, s⟩ >>= Jaune.settle f) =
      (dreggFiJoinSplitVaultProg.eval f.message.context s >>= Jaune.settle f) :=
  evmCompile_sound_jaune dreggFiJoinSplitVaultProg code hComp f hCode s hEmpty

/-- The same from any `Jaune.enter` call frame. -/
theorem dreggFiJoinSplitVault_refine_entered (code : ByteArray)
    (hComp : EvmProg.compile dreggFiJoinSplitVaultProg = .ok code)
    (f : Jaune.Frame) (r : Jaune.Frame.Running)
    (hEnter : Jaune.enter f = .run r) (hCode : f.message.context.code = code) :
    (Jaune.Frame.run r >>= Jaune.settle f) =
      (dreggFiJoinSplitVaultProg.eval r.context r.state >>= Jaune.settle f) :=
  evmCompile_sound_jaune_entered dreggFiJoinSplitVaultProg code hComp f r hEnter hCode

open Tactics in
/-- `initialize` reverts whenever `msg.value ≠ 0`. -/
theorem jsInitialize_reverts_on_value (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) (hVal : ctx.value ≠ 0) :
    EvmHaltsWhen fns ctx rank hidden (fun _ => True) IsRevertOrHalt jsInitialize := by
  unfold jsInitialize vRequireNonPayable
  evm_vcgen

open Tactics in
/-- `spendJoinSplit` reverts when re-entered (the EIP-1153 outer mutex is held), so a payout
callback cannot spend again inside a spend. -/
theorem jsSpendJoinSplit_reverts_on_reentrancy (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) :
    EvmHaltsWhen fns ctx rank hidden
      (fun s => (s.world.transientStorage.getD ctx.recipient .empty).get
        (Jaune.Nat.toU256 vTSlotOuterMutex) ≠ 0)
      IsRevertOrHalt jsSpendJoinSplit := by
  unfold jsSpendJoinSplit vAcquireOuterMutex
  evm_vcgen

open Tactics in
/-- Both deposits revert when re-entered. -/
theorem jsDepositEth_reverts_on_reentrancy (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) :
    EvmHaltsWhen fns ctx rank hidden
      (fun s => (s.world.transientStorage.getD ctx.recipient .empty).get
        (Jaune.Nat.toU256 vTSlotOuterMutex) ≠ 0)
      IsRevertOrHalt jsDepositEth := by
  unfold jsDepositEth vAcquireOuterMutex
  evm_vcgen

open Tactics in
theorem jsDepositErc20_reverts_on_reentrancy (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) :
    EvmHaltsWhen fns ctx rank hidden
      (fun s => (s.world.transientStorage.getD ctx.recipient .empty).get
        (Jaune.Nat.toU256 vTSlotOuterMutex) ≠ 0)
      IsRevertOrHalt jsDepositErc20 := by
  unfold jsDepositErc20 vAcquireOuterMutex
  evm_vcgen

end Dreggference.Evm
