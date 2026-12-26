-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabField

/-!
# `Dreggference.Evm.KeccakSlabKernels` — shared kernels of the EVM `SolanaKeccakSlab` verifier

Memory map, calling convention, the Keccak-256 Fiat–Shamir transcript (`KeccakTranscript` of
`dsig-solana-wire/src/transcript.rs`), calldata readers, `eq` tables and the bit-MLE of a `u64`.

## Calling convention

Every subroutine is `0 → 0` on the operand stack (`EvmProg` discipline). Arguments and results
pass through the fixed registers below (`reg i = 0x1000 + 32 i`). Kernels only touch their own
registers, so a caller's registers in `reg 32 ..` survive every kernel call.

## Envelope

`verifyReceipt(bytes32 vkDigest, bytes32 statementsRoot, bytes envelope)`, with
`envelope = vkLen (4 B big-endian) ‖ vkPayload ‖ slabProof`. `keccak256(vkPayload) = vkDigest`
is the `dsig-solana-wire` VK digest (`encode_vk_payload`). `rVK` is the calldata offset of
`vkPayload`, `rP0` of `slabProof`, `rPLEN` its length.
-/

namespace Dreggference.Evm.KeccakSlab

set_option autoImplicit false

open Dreggference.Evm EvmDsl

/-! ## 1. Registers (`reg 0 .. reg 9` belong to `KeccakSlabField`) -/

-- transcript
def rTRS : Nat := reg 10     -- 32-byte state as a word
def rTRC : Nat := reg 11     -- squeeze counter
def rTag : Nat := reg 12
def rSrc : Nat := reg 13
def rLen : Nat := reg 14
def rSq : Nat := reg 15      -- last squeezed digest word
def rCh : Nat := reg 16      -- last challenge (polynomial basis)
def rCnt : Nat := reg 17
def rU64 : Nat := reg 18
-- eq / mle kernels
def rEqDst : Nat := reg 19
def rEqR : Nat := reg 20
def rEqN : Nat := reg 21
def rEqA : Nat := reg 22
def rEqB : Nat := reg 23
def rEqOut : Nat := reg 24
def rMleW : Nat := reg 25
def rMleTbl : Nat := reg 26
def rMle : Nat := reg 27
def rKi : Nat := reg 28
def rKj : Nat := reg 29
def rKt : Nat := reg 30
def rKu : Nat := reg 31
-- envelope (set once by the entry point)
def rVK : Nat := reg 32
def rVKLEN : Nat := reg 33
def rP0 : Nat := reg 34
def rPLEN : Nat := reg 35
def rCUR : Nat := reg 36      -- proof cursor (relative to rP0)
def rVKD : Nat := reg 37      -- vkDigest argument
def rSTR : Nat := reg 38      -- statementsRoot argument
/-- First register free for phase code. -/
def regPhase : Nat := 40

/-! ## 2. Buffers -/

/-- Transcript frame: `state[32] | tag | len_le[4] | data` (data up to `0x1000 - 37` bytes). -/
def mTR : Nat := 0x2000
def mTREnd : Nat := 0x3000

/-- `(word_vars, code_word_vars, final_vars, num_trees)` of `BaseFoldParams::evm` (pad 9, fold
schedule `1, 2, 2, ...` over `num_trees` trees). The constraint contract and the commitment contract
each take a proof's sizes from it. -/
def baseFoldShapes : List (Nat × Nat × Nat × Nat) :=
  [(8, 11, 2, 5), (9, 11, 2, 5), (10, 12, 3, 5), (11, 13, 2, 6), (12, 14, 3, 6), (13, 15, 2, 7), (14, 16, 3, 7)]

/-- Hand-off block between the constraint phases (`KeccakSlabFront`) and the commitment phases
(`KeccakSlabPcs`): one word each, polynomial basis for field elements. The constraint contract
passes these `hoWords` words to the commitment contract in calldata, which copies them back to the
same addresses. -/
def mHO : Nat := 0x3000
def hoSegVal : Nat := mHO + 32 * 0
def hoRhoB : Nat := mHO + 32 * 1
def hoZkGEval : Nat := mHO + 32 * 2      -- `mask_eval` (`ST_ZK_G_EVAL`)
def hoZkLambda : Nat := mHO + 32 * 3
def hoInnerClaim : Nat := mHO + 32 * 4
def hoGamma : Nat := mHO + 32 * 5
def hoWv : Nat := mHO + 32 * 6           -- word_vars (the proof's `wv_s`)
def hoRv : Nat := mHO + 32 * 7           -- row_vars
def hoCwv : Nat := mHO + 32 * 8          -- code_word_vars
def hoPad : Nat := mHO + 32 * 9          -- pad_vars
def hoLir : Nat := mHO + 32 * 10         -- log_inv_rate (4)
def hoFinalVars : Nat := mHO + 32 * 11
def hoTrees : Nat := mHO + 32 * 12
def hoQueries : Nat := mHO + 32 * 13
def hoPow : Nat := mHO + 32 * 14
def hoTier : Nat := mHO + 32 * 15
def hoRoot0 : Nat := mHO + 32 * 16       -- 32-byte stage-0 root (proof bytes 12..44) as a word
def hoZkGOut : Nat := mHO + 32 * 17      -- the outer mask at the outer point (`ST_ZK_G_OUT`)
def hoRhoJ : Nat := mHO + 32 * 20        -- 6 words: rho[0..6]
def hoRhoW : Nat := mHO + 32 * 26        -- up to 14 words: rho[6 .. 6 + wv]
def hoROut : Nat := mHO + 32 * 40        -- up to 21 words: r_outer = r_j (6), r_i (rv), r_rb
def hoWords : Nat := 61
/-- Words of the commitment contract's `state` argument: the hand-off block, then the transcript
state, the squeeze counter and the proof cursor. -/
def stateWords : Nat := hoWords + 3
/-- `eq(rho_j, ·)` over `0..64` (64 words; `SCR_EQ_RHO_J` after `STEP_PUB_AND_INNER`). -/
def mEqRhoJ : Nat := 0x3800
-- The hand-off block holds the longest outer point (`row_vars ≤ 14`) and ends below the tables.
#guard hoROut + 32 * (6 + 14 + 1) = mHO + 32 * hoWords ∧ mHO + 32 * hoWords ≤ mEqRhoJ
/-- `eq(r_j, ·)` over `0..64` (64 words; `SCR_EQ_R_J`). -/
def mEqRJ : Nat := 0x3800 + 64 * 32
/-- Free memory for the commitment phases starts here (`0x20000`, above the `phi` tables);
the constraint phases' large tables live above `mFrontBig` and are dead after `INNER_FINAL`. -/
def mPcsBase : Nat := 0x20000
def mFrontBig : Nat := 0x20000

/-! ## 3. Helpers -/

def inc (a : Nat) : EvmStmt := sw a (eAdd (ld a) (pushNat 1))
def cd (off : EvmStmt) : EvmStmt := eCalldataLoad off
def isZ (v : EvmStmt) : EvmStmt := eIsZero v
def wordAt (base : Nat) (i : EvmStmt) : EvmStmt := eAdd (pushNat base) (eShl i (pushNat 5))
def ldI (base : Nat) (i : EvmStmt) : EvmStmt := eMload (wordAt base i)
def swI (base : Nat) (i v : EvmStmt) : EvmStmt := mstore (wordAt base i) v

/-- Little-endian `n`-byte value (`n ≤ 8`) whose first byte is the top byte of word `w`. -/
def leOfTop (n : Nat) (w : EvmStmt) : EvmStmt :=
  (List.range n).foldl (fun acc k =>
    eOr acc (eShl (eAnd (eShr w (pushNat (248 - 8 * k))) (pushNat 0xff)) (pushNat (8 * k)))) (pushNat 0)

/-- Revert with `SlabReject(uint256 code)`. -/
def reject (code : Nat) : EvmStmt :=
  seqList [
    mstore (pushNat 0x0e00) (pushWord (abiSelectorLeftWord "SlabReject(uint256)")),
    mstore (pushNat 0x0e04) (pushNat code),
    pushNat 36, pushNat 0x0e00, .halt .revertOp]

def need (c : EvmStmt) (code : Nat) : EvmStmt := unlessDo c (reject code)

def errProofFormat : Nat := 5
def errPublicIo : Nat := 6
def errOuter : Nat := 7
def errInner : Nat := 9
def errRingSwitch : Nat := 10
def errBaseFold : Nat := 11
def errPow : Nat := 12
def errMerkle : Nat := 13
def errFinalPoly : Nat := 14
def errVk : Nat := 16
def errTier : Nat := 19

/-- Calldata offset of proof byte `i`. -/
def pAt (i : EvmStmt) : EvmStmt := eAdd (ld rP0) i
/-- Calldata offset of VK payload byte `i`. -/
def vAt (i : EvmStmt) : EvmStmt := eAdd (ld rVK) i
/-- Little-endian `n`-byte proof field at proof byte `i`. -/
def pLe (n : Nat) (i : EvmStmt) : EvmStmt := leOfTop n (cd (pAt i))
/-- Little-endian `n`-byte VK field at VK byte `i`. -/
def vLe (n : Nat) (i : EvmStmt) : EvmStmt := leOfTop n (cd (vAt i))

/-- Advance the proof cursor by `n` bytes, refusing to pass the end of the proof. -/
def advance (n : Nat) : EvmStmt := seqList [
  sw rCUR (eAdd (ld rCUR) (pushNat n)),
  need (eLe (ld rCUR) (ld rPLEN)) errProofFormat]


/-! ## 4. Kernel function indices (`KeccakSlabField` owns `0` and `1`) -/

def fnBswap64 : Nat := 2
def fnToPoly3 : Nat := 3
def fnTrAbsorbCd : Nat := 4
def fnTrAbsorbMem : Nat := 5
def fnTrSqueeze : Nat := 6
def fnTrChal : Nat := 7
def fnTrChalNZ : Nat := 8
def fnTrAbsorbU64 : Nat := 9
def fnTrAbsorbExtCd : Nat := 10
def fnMleU64 : Nat := 11
def fnEqFill : Nat := 12
def fnEqEval : Nat := 13
def fnNibbles : Nat := 14
def kernelCount : Nat := 15

/-- The polynomial-basis `Ext3` at proof byte `i` (24 wire bytes). -/
def pExt (i : EvmStmt) : EvmStmt := seqList [sw rW (cd (pAt i)), .callFn fnToPoly3, ld rW]

/-- `rW := phi3(rW)`: the wire `Ext3` in the top 24 bytes of `rW`, in the polynomial basis. -/
def fToPoly3 : EvmFn := {
  name := "_to_poly3"
  body := seqList [ld rW, toPoly3Code, pushNat rW, opMstore]
}

/-- `v` (`< 2^32`) as the big-endian word of its 4 little-endian bytes. -/
def le32Word (v : EvmStmt) : EvmStmt :=
  xorList [eShl (eAnd v (pushNat 0xff)) (pushNat 24), eShl (eAnd (eShr v (pushNat 8)) (pushNat 0xff)) (pushNat 16),
    eShl (eAnd (eShr v (pushNat 16)) (pushNat 0xff)) (pushNat 8), eAnd (eShr v (pushNat 24)) (pushNat 0xff)]

/-- The transcript header word `tag | len_le32` placed at `mTR + 32`. -/
def trHeaderWord : EvmStmt :=
  eOr (eShl (ld rTag) (pushNat 248)) (eShl (le32Word (ld rLen)) (pushNat 216))

/-- `absorb(rTag, calldata[rSrc .. rSrc + rLen])`. -/
def fTrAbsorbCd : EvmFn := {
  name := "_tr_absorb_cd"
  body := seqList [
    need (eLe (ld rLen) (pushNat (mTREnd - mTR - 37))) errProofFormat,
    sw mTR (ld rTRS), sw (mTR + 32) trHeaderWord,
    calldataCopy (pushNat (mTR + 37)) (ld rSrc) (ld rLen),
    sw rTRS (eKeccakMem (pushNat mTR) (eAdd (ld rLen) (pushNat 37))),
    sw rTRC (pushNat 0)]
}

/-- `absorb(rTag, memory[rSrc .. rSrc + rLen])` (source outside the frame). -/
def fTrAbsorbMem : EvmFn := {
  name := "_tr_absorb_mem"
  body := seqList [
    need (eLe (ld rLen) (pushNat (mTREnd - mTR - 37))) errProofFormat,
    sw mTR (ld rTRS), sw (mTR + 32) trHeaderWord,
    mcopy (pushNat (mTR + 37)) (ld rSrc) (ld rLen),
    sw rTRS (eKeccakMem (pushNat mTR) (eAdd (ld rLen) (pushNat 37))),
    sw rTRC (pushNat 0)]
}

/-- `rSq := keccak256(state | 0xFF | counter_le32)`, `counter += 1`. -/
def fTrSqueeze : EvmFn := {
  name := "_tr_squeeze"
  body := seqList [
    sw mTR (ld rTRS),
    sw (mTR + 32) (eOr (pushNat (0xff <<< 248)) (eShl (le32Word (ld rTRC)) (pushNat 216))),
    sw rSq (eKeccakMem (pushNat mTR) (pushNat 37)),
    sw rTRC (eAnd (eAdd (ld rTRC) (pushNat 1)) (pushNat 0xffffffff))]
}

/-- `rCh := challenge_ext3()` in the polynomial basis. -/
def fTrChal : EvmFn := {
  name := "_tr_chal"
  body := seqList [.callFn fnTrSqueeze, sw rW (ld rSq), .callFn fnToPoly3, sw rCh (ld rW)]
}

/-- `rCh := challenge_nonzero_ext3()`. -/
def fTrChalNZ : EvmFn := {
  name := "_tr_chal_nz"
  body := seqList [
    .callFn fnTrChal,
    whileDo (isZ (ld rCh)) (.callFn fnTrChal)]
}

/-- `rU64 := bswap64(rU64)` (`rU64 < 2^64`). -/
def fBswap64 : EvmFn := {
  name := "_bswap64"
  body := seqList [
    sw rU64 (eOr (eShl (eAnd (ld rU64) (pushNat 0x00ff00ff00ff00ff)) (pushNat 8))
                (eAnd (eShr (ld rU64) (pushNat 8)) (pushNat 0x00ff00ff00ff00ff))),
    sw rU64 (eOr (eShl (eAnd (ld rU64) (pushNat 0x0000ffff0000ffff)) (pushNat 16))
                (eAnd (eShr (ld rU64) (pushNat 16)) (pushNat 0x0000ffff0000ffff))),
    sw rU64 (eOr (eShl (eAnd (ld rU64) (pushNat 0xffffffff)) (pushNat 32)) (eShr (ld rU64) (pushNat 32)))]
}

/-- `absorb_u64(rTag, rU64)` (8 little-endian bytes). Clobbers `rU64`. -/
def fTrAbsorbU64 : EvmFn := {
  name := "_tr_absorb_u64"
  body := seqList [
    .callFn fnBswap64,
    sw rLen (pushNat 8),
    sw mTR (ld rTRS), sw (mTR + 32) trHeaderWord,
    -- the 8 bytes at `mTR + 37`: store the big-endian word `bswap(v) << 192` there
    mstore (pushNat (mTR + 37)) (eShl (ld rU64) (pushNat 192)),
    sw rTRS (eKeccakMem (pushNat mTR) (pushNat 45)),
    sw rTRC (pushNat 0)]
}

/-- `absorb_ext3(rTag, rCnt elements at calldata rSrc)`: at most 8 elements inline, more
as `absorb_u64(tag, 24 n)` and chunks of 8 under `tag ^ 0x80`. -/
def fTrAbsorbExtCd : EvmFn := {
  name := "_tr_absorb_ext_cd"
  body := ifThenElse (eLe (ld rCnt) (pushNat 8))
    (seqList [sw rLen (eMul (ld rCnt) (pushNat 24)), .callFn fnTrAbsorbCd])
    (seqList [
      sw rU64 (eMul (ld rCnt) (pushNat 24)), .callFn fnTrAbsorbU64,
      sw rTag (eXor (ld rTag) (pushNat 0x80)),
      whileDo (ld rCnt) (seqList [
        sw rKt (ld rCnt),
        whenDo (eGt (ld rKt) (pushNat 8)) (sw rKt (pushNat 8)),
        sw rLen (eMul (ld rKt) (pushNat 24)),
        .callFn fnTrAbsorbCd,
        sw rSrc (eAdd (ld rSrc) (ld rLen)),
        sw rCnt (eSub (ld rCnt) (ld rKt))])])
}

/-- The sixteen nibble tables of one 64-word table: entry `e` of table `n` is the sum of the words `4 n + k` over the
bits `k` of `e`. -/
def mNib : Nat := 0x6000

/-- Fill the nibble tables from the 64 words at `rMleTbl`. Uses `rKt`, `rKu`. -/
def fNibbles : EvmFn := {
  name := "_nibbles"
  body := seqList [
    sw rKt (pushNat mNib), sw rKu (ld rMleTbl),
    whileDo (eLt (ld rKt) (pushNat (mNib + 16 * 512))) (seqList (
      [mstore (ld rKt) (pushNat 0)] ++
      ((List.range 15).map fun i =>
        let k := (i + 1).log2
        mstore (eAdd (ld rKt) (pushNat (32 * (i + 1))))
          (eXor (eMload (eAdd (ld rKt) (pushNat (32 * (i + 1 - 2 ^ k))))) (eMload (eAdd (ld rKu) (pushNat (32 * k)))))) ++
      [sw rKt (eAdd (ld rKt) (pushNat 512)), sw rKu (eAdd (ld rKu) (pushNat 128))]))]
}

/-- Nibble `n` of `rMleW`, times 32. -/
def nibbleOff (n : Nat) : EvmStmt :=
  eAnd (if 4 * n < 5 then eShl (ld rMleW) (pushNat (5 - 4 * n)) else eShr (ld rMleW) (pushNat (4 * n - 5))) (pushNat 0x1e0)

/-- `rMle := sum_{bit j of rMleW} T[j]` for the table `T` that `fNibbles` read (`rMleW < 2^64`). -/
def fMleU64 : EvmFn := {
  name := "_mle_u64"
  body := sw rMle (xorList ((List.range 16).map fun n => eMload (eAdd (pushNat (mNib + 512 * n)) (nibbleOff n))))
}

/-- `eq` table: `mem[rEqDst + 32 x] := rEqOut * eq(r, x)` for `x < 2^rEqN`, `r` the words at
`rEqR` (bit `k` of `x` binds `r[k]`, `fill_eq_table`). Uses `rKi`, `rKj`, `rKt`, `rKu`. -/
def fEqFill : EvmFn := {
  name := "_eq_fill"
  body := seqList [
    mstore (ld rEqDst) (ld rEqOut),
    sw rKi (pushNat 0),
    whileDo (eLt (ld rKi) (ld rEqN)) (seqList [
      sw rEB (eMload (eAdd (ld rEqR) (eShl (ld rKi) (pushNat 5)))),
      sw rKt (eShl (pushNat 1) (ld rKi)),      -- half
      sw rKj (pushNat 0),
      whileDo (eLt (ld rKj) (ld rKt)) (seqList [
        sw rEA (eMload (eAdd (ld rEqDst) (eShl (ld rKj) (pushNat 5)))),
        .callFn fnExtMul,
        mstore (eAdd (ld rEqDst) (eShl (eAdd (ld rKj) (ld rKt)) (pushNat 5))) (ld rER),
        mstore (eAdd (ld rEqDst) (eShl (ld rKj) (pushNat 5))) (eXor (ld rEA) (ld rER)),
        inc rKj]),
      inc rKi])]
}

/-- `rEqOut := prod_{k < rEqN} (1 + a_k + b_k)` for the word arrays at `rEqA`, `rEqB`. -/
def fEqEval : EvmFn := {
  name := "_eq_eval"
  body := seqList [
    sw rEqOut (pushNat 1),
    sw rKi (pushNat 0),
    whileDo (eLt (ld rKi) (ld rEqN)) (seqList [
      sw rEA (ld rEqOut),
      sw rEB (xorList [pushNat 1, eMload (eAdd (ld rEqA) (eShl (ld rKi) (pushNat 5))),
        eMload (eAdd (ld rEqB) (eShl (ld rKi) (pushNat 5)))]),
      .callFn fnExtMul,
      sw rEqOut (ld rER),
      inc rKi])]
}

/-- The kernels, in index order. -/
def kernelFns : Array EvmFn :=
  #[fInitPhi, fExtMul, fBswap64, fToPoly3, fTrAbsorbCd, fTrAbsorbMem, fTrSqueeze, fTrChal,
    fTrChalNZ, fTrAbsorbU64, fTrAbsorbExtCd, fMleU64, fEqFill, fEqEval, fNibbles]

/-! ## 5. Statement-level helpers for phase code -/

/-- `dst := a * b` (`Ext3`, polynomial basis). -/
def emul (dst : Nat) (a b : EvmStmt) : EvmStmt :=
  seqList [sw rEA a, sw rEB b, .callFn fnExtMul, sw dst (ld rER)]

/-- The table `start * eq(r, x)`, `x < 2^n`, at `dst`. -/
def eqFill (dst r n : EvmStmt) (start : EvmStmt := pushNat 1) : EvmStmt :=
  seqList [sw rEqOut start, sw rEqDst dst, sw rEqR r, sw rEqN n, .callFn fnEqFill]

/-- Absorb `n` proof `Ext3` elements at the cursor under `tag` and advance the cursor. -/
def absorbProofExts (tag n : Nat) : EvmStmt := seqList [
  sw rTag (pushNat tag), sw rSrc (pAt (ld rCUR)), sw rCnt (pushNat n), .callFn fnTrAbsorbExtCd,
  advance (24 * n)]

/-- Absorb the 32-byte word in register `r` under `tag`. -/
def absorbWord (tag r : Nat) : EvmStmt := seqList [
  sw rTag (pushNat tag), sw rSrc (pushNat r), sw rLen (pushNat 32), .callFn fnTrAbsorbMem]

/-- `dst[k] := challenge` for `k < n` (word array at `dst`). -/
def fillChallenges (dst : Nat) (n : EvmStmt) : EvmStmt := seqList [
  sw rKu (pushNat 0),
  whileDo (eLt (ld rKu) n) (seqList [
    .callFn fnTrChal, swI dst (ld rKu) (ld rCh), inc rKu])]

/-- `GF(2)`-basis constants of the tower embedded through `phi`. -/
def pX0 : Nat := phi 2
def pX0p1 : Nat := phi 3
/-- `X0 (X0 + 1)`. -/
def pX0X0p1 : Nat := pmul pX0 pX0p1

/-- `keccak256("DSIG.SOLANA.KECCAK.SLAB.v2" ‖ label)`: the transcript's initial state. -/
def trInitState (label : String) : Nat :=
  (keccak256Word (asciiBytes "DSIG.SOLANA.KECCAK.SLAB.v2" ++ asciiBytes label)).toNat

/-! ## 6. Kernel test program -/

/-- The kernels behind one selector each, for known-answer tests: the basis conversions, the `Ext3`
product, `mleU64`, and `trKat(init, data)`, one fixed transcript run from the state `init`. `trKat`
absorbs a digest, the number 1, three and then eleven `Ext3`s of `data`, draws two challenges after the
three and one after the eleven, and returns the five states and three challenges in order. -/
def kernelTestProg : EvmProg := {
  fns := kernelFns
  main := selectorDispatch [
    ("toPoly3(uint256)", seqList [
      .callFn fnInitPhi, cd (pushNat 4), toPoly3Code, pushNat rW, opMstore, returnWords [ld rW]]),
    ("toPoly1(uint256)", seqList [
      .callFn fnInitPhi, cd (pushNat 4), toPoly1Code, pushNat rW, opMstore, returnWords [ld rW]]),
    ("extMul(uint256,uint256)", seqList [
      sw rEA (cd (pushNat 4)), sw rEB (cd (pushNat 36)), .callFn fnExtMul, returnWords [ld rER]]),
    ("mleU64(uint256,uint256[64])", seqList [
      calldataCopy (pushNat 0x4000) (pushNat 36) (pushNat 2048),
      sw rMleTbl (pushNat 0x4000), .callFn fnNibbles,
      sw rMleW (cd (pushNat 4)), .callFn fnMleU64, returnWords [ld rMle]]),
    -- transcript(bytes32 init, uint256 tag, bytes elems3, bytes elems11): mirrors the Rust KAT
    ("trKat(bytes32,bytes)", seqList [
      .callFn fnInitPhi,
      sw rTRS (cd (pushNat 4)), sw rTRC (pushNat 0),
      -- bytes arg: offset at 36, length at 4 + off, data after
      sw rKi (eAdd (pushNat 36) (cd (pushNat 36))),
      -- absorb_digest(0x01, 32 bytes of data[0..32])
      sw rTag (pushNat 1), sw rSrc (ld rKi), sw rLen (pushNat 32), .callFn fnTrAbsorbCd,
      sw (reg 50) (ld rTRS),
      sw rTag (pushNat 5), sw rU64 (pushNat 1), .callFn fnTrAbsorbU64,
      sw (reg 51) (ld rTRS),
      sw rTag (pushNat 0x10), sw rSrc (eAdd (ld rKi) (pushNat 32)), sw rCnt (pushNat 3), .callFn fnTrAbsorbExtCd,
      sw (reg 52) (ld rTRS),
      .callFn fnTrChal, sw (reg 53) (ld rCh), .callFn fnTrChal, sw (reg 54) (ld rCh),
      sw (reg 55) (ld rTRS),
      sw rTag (pushNat 0x53), sw rSrc (eAdd (ld rKi) (pushNat (32 + 72))), sw rCnt (pushNat 11), .callFn fnTrAbsorbExtCd,
      sw (reg 56) (ld rTRS),
      .callFn fnTrChal, sw (reg 57) (ld rCh),
      returnWords [ld (reg 50), ld (reg 51), ld (reg 52), ld (reg 53), ld (reg 54), ld (reg 55), ld (reg 56), ld (reg 57)]])
  ] (revertErr "InvalidTerms()")
}

#guard match kernelTestProg.compile with | .ok c => c.size ≤ maxCodeSize | .error _ => false

end Dreggference.Evm.KeccakSlab
