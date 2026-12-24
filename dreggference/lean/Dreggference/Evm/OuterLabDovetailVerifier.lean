-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.WhirKeccakVerifier
import Dreggference.Evm.OuterLabDovetailKatData
import Dsig.Tactics.StdAxioms

/-!
# `Dreggference.Evm.OuterLabDovetailVerifier` — the front of a Dovetail opening's verifier, on the EVM

**Not a verifier of openings.** The contract runs the checks before the `OuterLab71` tail and returns `true` for a proof that is altered in the
tail alone, which the Rust verifier refuses. It was written to measure what the front costs. Nothing may rely on its answer, and its entry point and
its artifacts are named for the front.

Lean-authored EVM bytecode (no Solidity) for `dsig_lattice_pcs::dovetail_lift::verify` on the EVM
transcript (`dsig_whir::evm::KeccakChannel::new("dsig-lattice-pcs/dovetail")`, under which
`FastBool`'s ternary cores are expanded with `KECCAK256`, `fastbool::keccak_column`). One contract
per shape of `Kat.profiles` (the `bench_dovetail` layouts at `2^16 … 2^22` cells).

## The statement

`dovetailFront(bytes data)` with `data = root || r_h || v_h || balance || DovetailProof::to_bytes()`
(the commitment's wire bytes, `h` little-endian `GF(2^128)` words, the binary claim, the balance as a
little-endian `u64`) returns `true` when every check below passes and reverts with a custom error
otherwise.

## What runs (every step of the Rust verifier up to the `OuterLab71` tail)

* `dovetail_lift::verify`: the balance is below `p`; the 382 coefficients of `C'` decode from their
  61-bit little-endian stream with zero padding, each canonical (`NonCanonical()`); the parity
  `(C' mod 2) mod φ` equals `v_h` (`Parity()`); the transcript binds root, `v_h`, balance and `C'`;
  `ξ, ρ` are drawn and the claim is `v = C'(ξ) + ρ S`.
* `verifier::verify_open_linear` → `verify_open_with` for `ColumnKind::Bit`: the linear-form header
  (parameters, kind, root, `DovetailForm::absorb`), `v`, the Hamming weight (at most `N`,
  `WeightBoundExceeded()`), `FastBool`'s retry and per-chain norm bounds (`FastBoolNormBound()`), its
  seed, outputs and `λ`, the opening terms, every sumcheck round, then the final check
  `(c_sq + c_zero) w² + (c_eval W(z*) + w_λ(z*) - c_zero) w = claim` (`SumcheckFinalMismatch()`) with
  `W = DovetailForm::weight_at` and `w_λ = FastBoolCores::eval_weight_at`, and the row-evaluation
  check `Σ eq(z*_row, i) U_i = w` (`RowEvalMismatch()`).

What does not run here is the rest of `verify_open_with`: the row-evaluation duals, `u_v`, the
row-fold challenges and the outer-committed LaBRADOR tail (`outer_lab::verify_round0_jl`,
`OuterLab71FoldPublic::aggregated_lane_inner`, `verify_after_round0_jl_inner`). A proof altered
only there (`tail_u_v` among the fixtures) is accepted by this contract.

## Arithmetic

* `Ext5` products through `WhirKeccak.fExtMul`.
* `GF(2^128)` products (`fGfMulTab`): the multiplicand's sixteen multiples by 4-bit windows in
  memory, 32 window steps on one 256-bit word (the product has degree at most 254), then
  `X^128 = X^7 + X^2 + X + 1` folded twice.
* The lift's `{0,1}`-coefficient polynomials at `ξ` (`fLutEval`): 32 nibble tables of sums of powers
  of `ξ`, stored as two words of 85- and 128-bit lanes (sums of at most 128 canonical values).
* `FastBool`: column `k` of a core is half of `keccak256(seed || chain << 40 | layer << 32 | k >> 1)`;
  each group of four rows of a column is one byte, which indexes a 256-entry table of signed sums of
  the four rows' `ω` (`fBuildLut`), so a column of 43 rows is 11 table reads.
-/

namespace Dreggference.Evm.OuterLabDovetail

set_option autoImplicit false

open Dreggference.Evm EvmDsl
open Dreggference.Evm.WhirKeccak (op dupN swapN popS opAdd opMul opMod opMstore opMload opAnd opShr
  opLt opSub opOr opXor opEq opGt opShl opCdLoad opIsZero pP ld st gv sv inc addrOff forUp lm xld
  limbs xAdd xSub xMulB xCopy xZero xOne xEq fExtMul fnExtMul xMul labelNat V P INV2 mask61 mask64 M128
  extMulModel katCtx katState chunk5 reduceStore)

/-! ## 1. Shapes -/

/-- `FastBool`'s layer widths. -/
def fbWidths : List Nat := [43, 43, 43, 43, 40]

/-- Everything the emitted code depends on, from one profile. -/
structure Shape where
  n : Nat
  chunks : List Nat
  h : Nat
  wordMax : Nat
  numWords : Nat
  kappa0 : Nat
  mRows : Nat
  lCol : Nat
  fbExps : List Nat
  fbCap : Nat
  descriptor : List UInt8

def Shape.ofProfile (p : Kat.Profile) : Shape :=
  { n := p.numVars, chunks := p.chunks, h := p.chunks.foldl (· + ·) 0, wordMax := p.wordMax,
    numWords := p.numWords, kappa0 := p.kappa0, mRows := p.mRows, lCol := p.lCol, fbExps := p.fbExps,
    fbCap := p.fbCap, descriptor := natToBytesBE 120 p.descriptor }

/-- `⌊log₂ M⌋ + 1`. -/
def bitWidth (m : Nat) : Nat := Nat.log2 m + 1

def Shape.wordBits (s : Shape) : Nat := bitWidth s.wordMax
/-- `log₂` of the next power of two at or above the word's bits. -/
def Shape.wordLog (s : Shape) : Nat := Nat.log2 (2 * s.wordBits - 1)
def Shape.topWeight (s : Shape) : Nat := s.wordMax + 1 - 2 ^ (s.wordBits - 1)
/-- `(1, 2, …, 2^(n-2), M + 1 - 2^(n-1), 0, …)`, `2^wordLog` of them. -/
def Shape.wordWeights (s : Shape) : List Nat :=
  ((List.range (s.wordBits - 1)).map (2 ^ ·)) ++ [s.topWeight] ++
    List.replicate (2 ^ s.wordLog - s.wordBits) 0

def liftCoeffs : Nat := 382
def liftBytes : Nat := (liftCoeffs * 61 + 7) / 8
def ringBytes : Nat := 534

-- Calldata offsets (`data` starts at 68).
def Shape.oRoot (_ : Shape) : Nat := 68
def Shape.rootBytes (s : Shape) : Nat := ringBytes * s.kappa0
def Shape.oRh (s : Shape) : Nat := s.oRoot + s.rootBytes
def Shape.oVh (s : Shape) : Nat := s.oRh + 16 * s.h
def Shape.oBal (s : Shape) : Nat := s.oVh + 16
def Shape.oLift (s : Shape) : Nat := s.oBal + 8
def Shape.oOpen (s : Shape) : Nat := s.oLift + liftBytes
def Shape.oWt (s : Shape) : Nat := s.oOpen + 1
def Shape.oFb (s : Shape) : Nat := s.oOpen + 17
def Shape.oSc (s : Shape) : Nat := s.oFb + 641
def Shape.oScf (s : Shape) : Nat := s.oSc + 80 * s.n
def Shape.oRows (s : Shape) : Nat := s.oScf + 40
/-- The bytes this contract reads; the `OuterLab71` tail follows. -/
def Shape.frontEnd (s : Shape) : Nat := s.oRows + 40 * s.mRows

/-- Chunk `j` starts at coordinate `chunkOff j`. -/
def Shape.chunkOff (s : Shape) (j : Nat) : Nat := (s.chunks.take j).foldl (· + ·) 0
def Shape.fbOff (s : Shape) (i : Nat) : Nat := (s.fbExps.take i).foldl (· + ·) 0
def Shape.fbExp (s : Shape) (i : Nat) : Nat := s.fbExps.getD i 0

/-! ## 2. Memory map -/

def X (i : Nat) : Nat := 0x1800 + 160 * i
def EA := X 0
def EB := X 1
def EC := X 2
def XI := X 3
def RHO := X 4
def VCL := X 5
def T1 := X 6
def T2 := X 7
def T3 := X 8
def T4 := X 9
def CSQ := X 10
def CEV := X 11
def CZE := X 12
def CLAIM := X 13
def SCF := X 14
def WZ := X 15
def AUX := X 16
def LAMY := X 17
def HW := X 18
def WW := X 19
def XI128 := X 20
def ACC := X 21
def PRE := X 22

/-- `keccak256` input of a `FastBool` column: the seed, then the index word. -/
def HB : Nat := 0x2700
/-- `z*` (`Ext5`): round `r`'s challenge lands at `n - 1 - r`. -/
def ZST : Nat := 0x2800
/-- `r_h` (`GF(2^128)` words). -/
def RHB : Nat := 0x3700
/-- One chunk's `GF(2^128)` equality table (at most 128 words). -/
def GEQ : Nat := 0x3a00
/-- The sixteen 4-bit multiples of a `GF(2^128)` multiplicand. -/
def GTAB : Nat := 0x4a00
/-- The `Ext5` table being folded (at most 128). -/
def FT : Nat := 0x4c00
/-- `ξ^0 … ξ^127` (`Ext5`). -/
def XPU : Nat := 0x9c00
/-- The same powers in 85/128-bit lanes (two words). -/
def XP85 : Nat := 0xec00
/-- 32 nibble tables of 16 entries, two words each. -/
def NL : Nat := 0x10c00
/-- `λ` (160 `Ext5`). -/
def LAM : Nat := 0x18c00
/-- `FastBool`'s outputs as residues. -/
def YV : Nat := 0x1f000
/-- `C'` as 8-byte big-endian words. -/
def CBUF : Nat := 0x20400
/-- `FastBool` equality tables of layers 2..5 (eight `Ext5` each). -/
def EQL : Nat := 0x21200
/-- Layer 1's equality table, split in 64 low and up to 32 high entries. -/
def EQLO : Nat := 0x22600
def EQHI : Nat := 0x24e00
/-- The current `ω` (43 `Ext5`) and the next one's unreduced sums. -/
def OMG : Nat := 0x26200
def NXT : Nat := 0x27d00
/-- `eq(z*_row, i)`. -/
def ROWE : Nat := 0x29800
/-- Transcript buffer: `h`, the label word, then the absorbed data. -/
def TB : Nat := 0x2ac00
/-- 11 tables of 256 signed sums of four rows of `ω`, two words each. -/
def FLUT : Nat := 0x2ba00
/-- Layer 1's column sums over the four chains (two words a column). -/
def TOT : Nat := FLUT + 11 * 0x4000

#guard ZST + 24 * 160 ≤ RHB ∧ RHB + 24 * 32 ≤ GEQ ∧ GEQ + 128 * 32 ≤ GTAB ∧ GTAB + 16 * 32 ≤ FT
#guard FT + 128 * 160 ≤ XPU ∧ XPU + 128 * 160 ≤ XP85 ∧ XP85 + 128 * 64 ≤ NL ∧ NL + 32 * 16 * 64 ≤ LAM
#guard LAM + 160 * 160 ≤ YV ∧ YV + 160 * 32 ≤ CBUF ∧ CBUF + 8 * 382 + 32 ≤ EQL ∧ EQL + 4 * 8 * 160 ≤ EQLO
#guard EQLO + 64 * 160 ≤ EQHI ∧ EQHI + 32 * 160 ≤ OMG ∧ OMG + 43 * 160 ≤ NXT ∧ NXT + 43 * 160 ≤ ROWE
#guard ROWE + 32 * 160 ≤ TB ∧ TB + 64 + 8 * 382 + 32 ≤ FLUT ∧ X 23 ≤ HB

/-- Scalar variables (`WhirKeccak.V`). -/
def vUSED := 0
def vW := 1
def vX := 2
def vDST := 3
def vLBL := 4
def vSRC := 5
def vLEN := 6
def vI := 7
def vJ := 8
def vK := 9
def vT := 10
def vU := 11
def vS := 12
def vBAD := 13
def vGA := 14
def vGC := 15
def vPT := 16
def vNK := 17
def vDT := 18
def vHALF := 19
def vRI := 20
def vCH := 21
def vIDX := 22
def vHASH := 23
def vA := 24
def vPAR0 := 25
-- `vPAR0 + 1`, `vPAR0 + 2` hold the other parity words.
def vPTR := 28
def vEND := 29
def vWT := 30
def vNORM := 31
def vQ := 32
def vEQP := 33
def vRADIX := 34
def vD1 := 35
def vTMP := 36
def vL := 37

/-! ## 3. Stack fragments -/

def ops (xs : List EvmStmt) : EvmStmt := seqList xs
def c (n : Nat) : EvmStmt := pushNat n

/-- The byte masks of a lane swap. -/
def mask8 : Nat := ((2 ^ 256 - 1) / (2 ^ 16 - 1)) * 0xff
def mask16 : Nat := ((2 ^ 256 - 1) / (2 ^ 32 - 1)) * 0xffff
def mask32 : Nat := ((2 ^ 256 - 1) / (2 ^ 64 - 1)) * 0xffffffff
def mask64w : Nat := ((2 ^ 256 - 1) / (2 ^ 128 - 1)) * (2 ^ 64 - 1)
def M85 : Nat := 2 ^ 85 - 1

/-- Swap the two halves of every `2k`-bit lane of the top word. -/
def swapStep (k mask : Nat) : List EvmStmt :=
  [dupN 1, c mask, opAnd, c k, opShl, swapN 1, c k, opShr, c mask, opAnd, opOr]

/-- Reverse the bytes of every 64-bit lane of the top word. -/
def bswapLanes : List EvmStmt := swapStep 8 mask8 ++ swapStep 16 mask16 ++ swapStep 32 mask32

/-- Reverse the 32 bytes of the top word: a little-endian read of the calldata it came from. -/
def bswap256 : List EvmStmt :=
  bswapLanes ++ swapStep 64 mask64w ++ [dupN 1, c 128, opShl, swapN 1, c 128, opShr, opOr]

/-- The little-endian `u64` at calldata `off`. -/
def cdU64LE (off : EvmStmt) : EvmStmt := ops ([eShr (eCalldataLoad off) (c 192)] ++ bswapLanes)

/-- The little-endian 32 bytes at calldata `off`, as a number. -/
def cdLE256 (off : EvmStmt) : EvmStmt := ops ([eCalldataLoad off] ++ bswap256)

/-- `d := a - 1` in `Ext5` (`d` may be `a`). -/
def xDecr (d a : EvmStmt) : EvmStmt :=
  seqList [xCopy d a, mstore (lm d 0) (eAddMod (xld d 0) (c (P - 1)) pP)]

/-- `d := 1 - a` (`d` may be `a`). -/
def xOneMinus (d a : EvmStmt) : EvmStmt :=
  limbs fun l => mstore (lm d l) (eAddMod (c (if l = 0 then 1 else 0)) (eSub (c P) (xld a l)) pP)

/-! ## 4. The channel (`KeccakChannel`) -/

def fnDrawWord : Nat := 1
def fnDrawFp : Nat := 2
def fnDrawExt : Nat := 3
def fnAbsorbBuf : Nat := 4
def fnAbsorbCd : Nat := 5
def fnLoadExtLE : Nat := 6

def fDrawWord : EvmFn := {
  name := "_draw_word"
  body := seqList [
    whenDo (eEq (gv vUSED) (c 4)) (seqList [st TB (eKeccakMem (c TB) (c 32)), sv vUSED (c 0)]),
    sv vW (eAnd (eShr (ld TB) (eSub (c 192) (eShl (gv vUSED) (c 6)))) (c mask64)),
    inc vUSED]
}

def fDrawFp : EvmFn := {
  name := "_draw_fp"
  body := seqList [
    sv vX (c P),
    whileDo (eIsZero (eLt (gv vX) (c P))) (seqList [.callFn fnDrawWord, sv vX (eAnd (gv vW) (c mask61))])]
}

def fDrawExt : EvmFn := {
  name := "_draw_ext"
  body := limbs fun l => seqList [.callFn fnDrawFp, mstore (lm (gv vDST) l) (gv vX)]
}

/-- Absorb `(LBL, TB[64 .. 64 + LEN))`. -/
def fAbsorbBuf : EvmFn := {
  name := "_absorb_buf"
  body := seqList [
    st (TB + 32) (gv vLBL),
    st TB (eKeccakMem (c TB) (eAdd (gv vLEN) (c 64))),
    sv vUSED (c 4)]
}

/-- Absorb `(LBL, calldata[SRC .. SRC + LEN))`. -/
def fAbsorbCd : EvmFn := {
  name := "_absorb_cd"
  body := seqList [
    calldataCopy (c (TB + 64)) (gv vSRC) (gv vLEN),
    .callFn fnAbsorbBuf]
}

/-- The `Ext5` at calldata `SRC` (five little-endian `u64`): its limbs to `DST`, their big-endian
bytes to `PT` (what the channel absorbs), `BAD` set when a limb is `≥ p`. -/
def fLoadExtLE : EvmFn := {
  name := "_load_ext_le"
  body := forUp vL (c 0) (c 5) (ops
    [cdU64LE (eAdd (gv vSRC) (eShl (gv vL) (c 3))),
     dupN 1, gv vDST, eShl (gv vL) (c 5), opAdd, opMstore,
     dupN 1, c 192, opShl, gv vPT, eShl (gv vL) (c 3), opAdd, opMstore,
     c (P - 1), opLt, gv vBAD, opOr, c (V vBAD), opMstore])
}

def absorbBuf (label : String) (len : EvmStmt) : EvmStmt :=
  seqList [sv vLBL (c (labelNat label)), sv vLEN len, .callFn fnAbsorbBuf]

def absorbCd (label : String) (src len : EvmStmt) : EvmStmt :=
  seqList [sv vLBL (c (labelNat label)), sv vSRC src, sv vLEN len, .callFn fnAbsorbCd]

def drawExt (dst : EvmStmt) : EvmStmt := seqList [sv vDST dst, .callFn fnDrawExt]

/-- Load the `Ext5` at calldata `src` to `dst`, its absorb bytes to `buf`. -/
def loadExtLE (dst src buf : EvmStmt) : EvmStmt :=
  seqList [sv vDST dst, sv vSRC src, sv vPT buf, .callFn fnLoadExtLE]

/-- Write the five limbs of the `Ext5` at `a` as big-endian `u64` at `buf`. -/
def extBE (buf a : Nat) : EvmStmt :=
  limbs fun l => mstore (c (buf + 8 * l)) (eShl (ld (a + 32 * l)) (c 192))

/-! ## 5. `GF(2^128)` -/

def fnGfTab : Nat := 7
def fnGfMulTab : Nat := 8

/-- `GTAB[i] := i · GA` for `i < 16` (carryless). -/
def fGfTab : EvmFn := {
  name := "_gf_tab"
  body := seqList ([st GTAB (c 0), st (GTAB + 32) (gv vGA)] ++ (List.range 14).map fun j =>
    let i := j + 2
    if i % 2 = 0 then st (GTAB + 32 * i) (eShl (ld (GTAB + 32 * (i / 2))) (c 1))
    else st (GTAB + 32 * i) (eXor (ld (GTAB + 32 * (i - 1))) (gv vGA)))
}

/-- `GC := GA · T` with `GA`'s table in `GTAB` and `T` on the stack (popped). -/
def fGfMulTab : EvmFn := {
  name := "_gf_mul_tab"
  body := seqList (
    [gv vT, c 0] ++
    ((List.range 32).reverse.flatMap fun w =>
      (if w = 31 then [] else [c 4, opShl]) ++
      [dupN 2] ++
      (if 4 * w ≥ 5 then [c (4 * w - 5), opShr] else [c (5 - 4 * w), opShl]) ++
      [c 0x1e0, opAnd, c GTAB, opAdd, opMload, opXor]) ++
    [swapN 1, popS, c (V vGC), opMstore,
     -- `hi X^128 = hi (X^7 + X^2 + X + 1)`; bits of `hi` pushed past `X^127` fold once more
     sv vU (eShr (gv vGC) (c 128)),
     sv vS (eXor (eXor (eShr (gv vU) (c 121)) (eShr (gv vU) (c 126))) (eShr (gv vU) (c 127))),
     sv vGC (eAnd (eXor (eXor (eXor (eXor (eXor (eXor (eXor (eXor (eAnd (gv vGC) (c M128)) (gv vU))
        (eShl (gv vU) (c 1))) (eShl (gv vU) (c 2))) (eShl (gv vU) (c 7))) (gv vS)) (eShl (gv vS) (c 1)))
        (eShl (gv vS) (c 2))) (eShl (gv vS) (c 7))) (c M128))])
}

/-- `GC := GA · b`. -/
def gfMul (a b : EvmStmt) : EvmStmt :=
  seqList [sv vGA a, .callFn fnGfTab, sv vT b, .callFn fnGfMulTab]

/-! ## 6. Tables of `Ext5` -/

def fnEqTable : Nat := 9
def fnMleFold : Nat := 10
def fnLutEval : Nat := 11

/-- `DT[x] := eq(PT[0 .. NK), x)` for `x < 2^NK` (little-endian), by doubling. -/
def fEqTable : EvmFn := {
  name := "_eq_table"
  body := seqList [
    xOne (gv vDT),
    forUp vI (c 0) (gv vNK) (seqList [
      sv vHALF (eShl (c 1) (gv vI)),
      forUp vJ (c 0) (gv vHALF) (seqList [
        sv vU (eAdd (gv vDT) (eMul (gv vJ) (c 160))),
        sv vS (eAdd (gv vU) (eMul (gv vHALF) (c 160))),
        xMul (gv vS) (gv vU) (eAdd (gv vPT) (eMul (gv vI) (c 160))),
        xSub (gv vU) (gv vU) (gv vS)])])]
}

/-- Fold `FT[0 .. 2^NK)` at `PT[0 .. NK)` (`mle_eval`: coordinate 0 pairs neighbours); the value
is left in `FT[0]`. -/
def fMleFold : EvmFn := {
  name := "_mle_fold"
  body := seqList [
    sv vHALF (eShl (c 1) (gv vNK)),
    forUp vI (c 0) (gv vNK) (seqList [
      sv vHALF (eShr (gv vHALF) (c 1)),
      forUp vJ (c 0) (gv vHALF) (seqList [
        sv vU (eAdd (c FT) (eMul (gv vJ) (c 320))),
        xSub (c T1) (eAdd (gv vU) (c 160)) (gv vU),
        xMul (c T1) (eAdd (gv vPT) (eMul (gv vI) (c 160))) (c T1),
        xAdd (eAdd (c FT) (eMul (gv vJ) (c 160))) (gv vU) (c T1)])])]
}

/-- Unpack two lane words (85, 85, 86 / 128, 128 bits; on the stack, the 128-bit word on top) into
the five reduced limbs at `dst`. -/
def unpack85 (dst : Nat) : List EvmStmt :=
  [dupN 1, c M128, opAnd] ++ reduceStore (dst + 96) ++ [c 128, opShr] ++ reduceStore (dst + 128) ++
  [dupN 1, c M85, opAnd] ++ reduceStore dst ++
  [dupN 1, c 85, opShr, c M85, opAnd] ++ reduceStore (dst + 32) ++
  [c 170, opShr] ++ reduceStore (dst + 64)

/-- The two lane words of the five limbs at `a` (`neg`: of `p - limb`). -/
def pack85 (a : EvmStmt) (neg : Bool) : List EvmStmt :=
  let limb (l : Nat) : EvmStmt := if neg then eSub (c P) (xld a l) else xld a l
  [eOr (eOr (limb 0) (eShl (limb 1) (c 85))) (eShl (limb 2) (c 170)),
   eOr (limb 3) (eShl (limb 4) (c 128))]

/-- `DST :=` the lift of the `GF(2^128)` element `GA` at `ξ`: 32 nibble-table reads. -/
def fLutEval : EvmFn := {
  name := "_lut_eval"
  body := seqList (
    [gv vGA, c 0, c 0] ++
    ((List.range 32).flatMap fun q =>
      [dupN 3] ++
      (if 4 * q ≥ 6 then [c (4 * q - 6), opShr] else [c (6 - 4 * q), opShl]) ++
      [c 0x3c0, opAnd, c (NL + 1024 * q), opAdd,
       dupN 1, opMload, swapN 1, c 32, opAdd, opMload,
       swapN 2, opAdd, swapN 2, opAdd, swapN 1]) ++
    -- stack: g w1 w0
    [swapN 1] ++ unpack85 EB ++ [popS])
}

/-- `dst := ` the lift of `GA` (through `EB`). -/
def lutEval (dst : EvmStmt) : EvmStmt := seqList [.callFn fnLutEval, xCopy dst (c EB)]

/-! ## 7. `FastBool` -/

def fnBuildLut : Nat := 12
def fnUpper : Nat := 13
def fnLayer1 : Nat := 14
def fnFastBool : Nat := 15

/-- `FLUT[q][b] :=` the sum over the four rows `u = 4q + i < NK` of `ω_u` (code `01` in bits
`2i, 2i + 1` of `b`), `-ω_u` (code `11`) or nothing, for the eleven groups of four rows of `OMG`.
Built by doubling: row `i` adds the blocks of codes `01` and `11` to what rows `< i` give, and copies
it for code `10`. Lanes hold sums of at most four values `≤ p`. -/
def fBuildLut : EvmFn := {
  name := "_build_lut"
  body := forUp vQ (c 0) (c 11) (seqList (
    [sv vPTR (eAdd (c FLUT) (eShl (gv vQ) (c 14))),
     mstore (gv vPTR) (c 0), mstore (eAdd (gv vPTR) (c 32)) (c 0)] ++
    (List.range 4).map fun i =>
      let s := 4 ^ i
      seqList [
        sv vU (eAdd (eShl (gv vQ) (c 2)) (c i)),
        sv vA (eAdd (c OMG) (eMul (gv vU) (c 160))),
        ifThenElse (eLt (gv vU) (gv vNK)) (ops (pack85 (gv vA) false ++ pack85 (gv vA) true)) (ops [c 0, c 0, c 0, c 0]),
        eAdd (gv vPTR) (c (64 * s)),
        gv vPTR,
        -- stack (top first): ptr end neg1 neg0 pos1 pos0
        whileDo (ops [dupN 2, dupN 2, opLt]) (ops [
          dupN 1, opMload, dupN 7, opAdd, dupN 2, c (64 * s), opAdd, opMstore,
          dupN 1, c 32, opAdd, opMload, dupN 6, opAdd, dupN 2, c (64 * s + 32), opAdd, opMstore,
          dupN 1, opMload, dupN 5, opAdd, dupN 2, c (192 * s), opAdd, opMstore,
          dupN 1, c 32, opAdd, opMload, dupN 4, opAdd, dupN 2, c (192 * s + 32), opAdd, opMstore,
          c 64, opAdd]),
        popS, popS, popS, popS, popS, popS,
        mcopy (eAdd (gv vPTR) (c (128 * s))) (gv vPTR) (c (64 * s))]))
}

/-- Push column `K` of the core `IDX = chain << 40 | layer << 32`: one half of
`keccak256(seed || IDX | K >> 1)` (the high half for even `K`). -/
def pushColumn : EvmStmt :=
  ifThenElse (eAnd (gv vK) (c 1))
    (eAnd (gv vHASH) (c M128))
    (seqList [st (HB + 32) (eOr (gv vIDX) (eShr (gv vK) (c 1))), sv vHASH (eKeccakMem (c HB) (c 64)),
      eShr (gv vHASH) (c 128)])

/-- A column on the stack becomes its two lane words `w0 w1` (`w1` on top): eleven table reads,
one per byte. -/
def columnSum : List EvmStmt :=
  [c 0, c 0] ++
  ((List.range 11).flatMap fun q =>
    [dupN 3] ++
    (if q = 0 then [c 6, opShl] else [c (8 * q - 6), opShr]) ++
    [c 0x3fc0, opAnd, c (FLUT + 0x4000 * q), opAdd,
     dupN 1, opMload, swapN 1, c 32, opAdd, opMload,
     swapN 2, opAdd, swapN 2, opAdd, swapN 1]) ++
  [swapN 2, popS]

/-- One upper core of chain `CH` (`IDX`), `RADIX` digit values, equality table at `EQP`:
`NXT[v] := Σ_a eq[a] Σ_u ω_u A(u, a · 43 + v)`, then `OMG := NXT` reduced. -/
def fUpper : EvmFn := {
  name := "_upper"
  body := seqList [
    forUp vI (c 0) (c (43 * 5)) (mstore (eAdd (c NXT) (eShl (gv vI) (c 5))) (c 0)),
    sv vK (c 0),
    forUp vA (c 0) (gv vRADIX) (seqList [
      xCopy (c EA) (eAdd (gv vEQP) (eMul (gv vA) (c 160))),
      forUp vJ (c 0) (c 43) (seqList (
        [pushColumn] ++ columnSum.map id ++ unpack85 EB ++
        [.callFn fnExtMul,
         sv vU (eAdd (c NXT) (eMul (gv vJ) (c 160))),
         limbs fun l => mstore (lm (gv vU) l) (eAdd (xld (gv vU) l) (ld (EC + 32 * l))),
         inc vK]))]),
    forUp vI (c 0) (c (43 * 5)) (seqList [
      sv vU (eShl (gv vI) (c 5)),
      mstore (eAdd (c OMG) (gv vU)) (eMod (eMload (eAdd (c NXT) (gv vU))) (c P))])]
}

/-- Layer 1 of chain `CH`: `TOT[a] += Σ_u ω_u A_1(u, a)` (lane words) for `a < D1`. -/
def fLayer1 : EvmFn := {
  name := "_layer1"
  body := forUp vK (c 0) (gv vD1) (seqList (
    [pushColumn] ++ columnSum ++
    [eAdd (c TOT) (eShl (gv vK) (c 6)),
     -- acc0 acc1 addr
     dupN 1, c 32, opAdd, dupN 1, opMload, dupN 4, opAdd, swapN 1, opMstore,
     dupN 1, opMload, dupN 4, opAdd, swapN 1, opMstore,
     popS, popS]))
}

/-- `AUX := w_λ(z*)` (`FastBoolCores::eval_weight_at`) for the shape's schedule. -/
def fFastBool (s : Shape) : EvmFn :=
  let e (i : Nat) := s.fbExp i
  let d1 := 2 ^ e 0
  let eqTable (pt nk dt : Nat) : EvmStmt :=
    seqList [sv vPT (c pt), sv vNK (c nk), sv vDT (c dt), .callFn fnEqTable]
  let lay1 : EvmStmt := if e 0 ≤ 6 then eqTable ZST (e 0) EQLO
    else seqList [eqTable ZST 6 EQLO, eqTable (ZST + 160 * 6) (e 0 - 6) EQHI]
  let upper (idx : Nat) : EvmStmt :=
    let layer := idx + 1
    seqList [
      sv vNK (c (fbWidths.getD layer 0)), .callFn fnBuildLut,
      sv vIDX (eOr (eShl (gv vCH) (c 40)) (c (layer * 2 ^ 32))),
      sv vRADIX (c (2 ^ e layer)), sv vEQP (c (EQL + 1280 * idx)),
      .callFn fnUpper]
  let unpackTot (idx : EvmStmt) : EvmStmt := seqList [
    sv vU (eAdd (c TOT) (eShl idx (c 6))),
    ops ([eMload (gv vU), eMload (eAdd (gv vU) (c 32))] ++ unpack85 EB)]
  { name := "_fastbool"
    body := seqList ([
      seqList ((List.range 4).map fun idx => eqTable (ZST + 160 * s.fbOff (idx + 1)) (e (idx + 1)) (EQL + 1280 * idx)),
      lay1,
      forUp vCH (c 0) (c 4) (seqList ([
        mcopy (c OMG) (eAdd (c LAM) (eMul (gv vCH) (c (40 * 160)))) (c (40 * 160))] ++
        [3, 2, 1, 0].map upper ++ [
        sv vNK (c 43), .callFn fnBuildLut,
        sv vIDX (eShl (gv vCH) (c 40)), sv vD1 (c d1),
        .callFn fnLayer1])),
      xZero (c AUX)] ++
      (if e 0 ≤ 6 then
        [forUp vI (c 0) (c d1) (seqList [
          unpackTot (gv vI), xCopy (c EA) (eAdd (c EQLO) (eMul (gv vI) (c 160))), .callFn fnExtMul,
          xAdd (c AUX) (c AUX) (c EC)])]
      else
        [forUp vJ (c 0) (c (2 ^ (e 0 - 6))) (seqList [
          xZero (c ACC),
          forUp vI (c 0) (c 64) (seqList [
            unpackTot (eAdd (eShl (gv vJ) (c 6)) (gv vI)),
            xCopy (c EA) (eAdd (c EQLO) (eMul (gv vI) (c 160))), .callFn fnExtMul,
            xAdd (c ACC) (c ACC) (c EC)]),
          xMul (c ACC) (c ACC) (eAdd (c EQHI) (eMul (gv vJ) (c 160))),
          xAdd (c AUX) (c AUX) (c ACC)])]))
  }

/-! ## 8. The lift -/

def fnLift : Nat := 16
def fnRound : Nat := 17
def fnWeightAt : Nat := 18
def fnVerify : Nat := 19

/-- Decode the 382 coefficients of `C'` (61-bit little-endian stream at `oLift`) into `CBUF`
(big-endian 8-byte words, the bytes the channel absorbs), OR their low bits into the parity words
`PAR0..2`, set `BAD` for a coefficient `≥ p`, and check the two padding bits. -/
def fLift (s : Shape) : EvmFn := {
  name := "_lift"
  body := seqList [
    sv vBAD (c 0), sv vPAR0 (c 0), sv (vPAR0 + 1) (c 0), sv (vPAR0 + 2) (c 0), sv vT (c 0),
    forUp vI (c 0) (c liftCoeffs) (ops [
      eAnd (eShr (cdLE256 (eAdd (c s.oLift) (eShr (gv vT) (c 3)))) (eAnd (gv vT) (c 7))) (c mask61),
      dupN 1, c 192, opShl, eAdd (c CBUF) (eShl (gv vI) (c 3)), opMstore,
      dupN 1, c 1, opAnd, eAnd (gv vI) (c 127), opShl,
      eAdd (c (V vPAR0)) (eShl (eShr (gv vI) (c 7)) (c 5)),
      dupN 1, opMload, dupN 3, opOr, swapN 1, opMstore, popS,
      c (P - 1), opLt, gv vBAD, opOr, c (V vBAD), opMstore,
      inc vT 61]),
    require (eIsZero (eShr (eCalldataLoad (c (s.oLift + liftBytes - 1))) (c 254))) "LiftEncoding()",
    require (eIsZero (gv vBAD)) "NonCanonical()"]
}

/-! ## 9. The opening sumcheck -/

/-- Round `RI`: the message `(p(0), p(2))` (canonical, absorbed), `r` into `z*[n - 1 - RI]`, and
`CLAIM := p(r)` with `p(1) = CLAIM - p(0)`:
`p(r) = e0 + r ((e1 - e0) + (r - 1)(e2 - 2 e1 + e0) / 2)`. -/
def fRound (s : Shape) : EvmFn := {
  name := "_round"
  body := seqList [
    sv vS (eAdd (c s.oSc) (eMul (gv vRI) (c 80))),
    loadExtLE (c T1) (gv vS) (c (TB + 64)),
    loadExtLE (c T2) (eAdd (gv vS) (c 40)) (c (TB + 104)),
    absorbBuf "outerlab/sc_round2" (c 80),
    sv vU (eAdd (c ZST) (eMul (eSub (c (s.n - 1)) (gv vRI)) (c 160))),
    drawExt (gv vU),
    xSub (c T3) (c CLAIM) (c T1),
    xSub (c T4) (c T3) (c T1),
    xSub (c T2) (c T2) (c T3), xSub (c T2) (c T2) (c T3), xAdd (c T2) (c T2) (c T1),
    xMulB (c T2) (c T2) (c INV2),
    xDecr (c T3) (gv vU),
    xMul (c T2) (c T3) (c T2),
    xAdd (c T2) (c T2) (c T4),
    xMul (c T2) (gv vU) (c T2),
    xAdd (c CLAIM) (c T1) (c T2)]
}

/-! ## 10. `DovetailForm::weight_at` -/

/-- `WZ := (1 - z_h) Π_j mle(ℓ_j(·; ξ), z_j) + z_h ρ mle(wt, z[..wl]) Σ_{t<T} eq(z[wl..h], t)`. -/
def fWeightAt (s : Shape) : EvmFn :=
  let chunk (j : Nat) : EvmStmt :=
    let w := s.chunks.getD j 0
    let off := s.chunkOff j
    seqList ([st GEQ (c 1)] ++
      (List.range w).map (fun i => seqList [
        sv vGA (ld (RHB + 32 * (off + i))), .callFn fnGfTab,
        forUp vJ (c 0) (c (2 ^ i)) (seqList [
          sv vT (eMload (eAdd (c GEQ) (eShl (gv vJ) (c 5)))), .callFn fnGfMulTab,
          mstore (eAdd (c (GEQ + 32 * 2 ^ i)) (eShl (gv vJ) (c 5))) (gv vGC),
          mstore (eAdd (c GEQ) (eShl (gv vJ) (c 5)))
            (eXor (eMload (eAdd (c GEQ) (eShl (gv vJ) (c 5)))) (gv vGC))])]) ++
      [forUp vJ (c 0) (c (2 ^ w)) (seqList [
        sv vGA (eMload (eAdd (c GEQ) (eShl (gv vJ) (c 5)))),
        lutEval (eAdd (c FT) (eMul (gv vJ) (c 160)))]),
       sv vPT (c (ZST + 160 * off)), sv vNK (c w), .callFn fnMleFold,
       xMul (c HW) (c HW) (c FT)])
  let wl := s.wordLog
  let nb := s.h - wl
  let tw := s.numWords
  let prefixCode : List EvmStmt :=
    if tw ≥ 2 ^ nb then [xOne (c PRE)] else
      [xZero (c ACC), xOne (c PRE)] ++ (List.range nb).reverse.map fun i =>
        let z := ZST + 160 * (wl + i)
        if tw / 2 ^ i % 2 = 1 then
          seqList [xOneMinus (c T1) (c z), xMul (c T1) (c PRE) (c T1), xAdd (c ACC) (c ACC) (c T1),
            xMul (c PRE) (c PRE) (c z)]
        else seqList [xOneMinus (c T1) (c z), xMul (c PRE) (c PRE) (c T1)]
  let prefixValue : EvmStmt := if tw ≥ 2 ^ nb then .skip else xCopy (c PRE) (c ACC)
  { name := "_weight_at"
    body := seqList ([xOne (c HW)] ++ (List.range 3).map chunk ++
      [forUp vJ (c 0) (c (5 * 2 ^ wl)) (mstore (eAdd (c FT) (eShl (gv vJ) (c 5))) (c 0)),
       forUp vJ (c 0) (c (s.wordBits - 1)) (mstore (eAdd (c FT) (eMul (gv vJ) (c 160))) (eShl (c 1) (gv vJ))),
       st (FT + 160 * (s.wordBits - 1)) (c s.topWeight)] ++
      [sv vPT (c ZST), sv vNK (c wl), .callFn fnMleFold, xCopy (c WW) (c FT)] ++
      prefixCode ++ [prefixValue,
      xMul (c WW) (c WW) (c PRE),
      xOneMinus (c T1) (c (ZST + 160 * s.h)),
      xMul (c HW) (c HW) (c T1),
      xMul (c WW) (c WW) (c RHO),
      xMul (c WW) (c WW) (c (ZST + 160 * s.h)),
      xAdd (c WZ) (c HW) (c WW)])
  }

/-! ## 11. Verification -/

def le64 (x : Nat) : List UInt8 := (natToBytesBE 8 x).reverse

/-- The words of a byte string, zero-padded on the right. -/
def bytesWords (bs : List UInt8) : List Nat :=
  (List.range ((bs.length + 31) / 32)).map fun i =>
    let ch := (bs.drop (32 * i)).take 32
    bytesToNatBE (ch ++ List.replicate (32 - ch.length) 0)

/-- `KeccakChannel::new("dsig-lattice-pcs/dovetail")`. -/
def chanH0 : Nat :=
  bytesToNatBE (keccak256Bytes (asciiBytes "dsig-whir/keccak256-channel/v1" ++ asciiBytes "dsig-lattice-pcs/dovetail"))

/-- Zero the five raw accumulator limbs at `ACC`. -/
def accZero : EvmStmt := xZero (c ACC)

/-- `ACC += ξ^(I - base) · c_I` for `I ∈ [lo, hi)`, unreduced (`< 2^129`), then reduced into `dst`. -/
def liftBlock (lo hi base dst : Nat) : EvmStmt := seqList [
  accZero,
  forUp vI (c lo) (c hi) (ops ([
    eShr (eMload (eAdd (c CBUF) (eShl (gv vI) (c 3)))) (c 192),
    eAdd (c XPU) (eMul (eSub (gv vI) (c base)) (c 160))] ++
    ((List.range 5).flatMap fun l =>
      [c (ACC + 32 * l), opMload, dupN 3, dupN 3, c (32 * l), opAdd, opMload, opMul, opAdd,
       c (ACC + 32 * l), opMstore]) ++
    [popS, popS])),
  limbs fun l => st (dst + 32 * l) (eMod (ld (ACC + 32 * l)) (c P))]

/-- `NL[q][m] := Σ_{bits t of m} ξ^(4q + t)` for the 32 nibbles `q`, from the lane words `XP85`. -/
def nibbleTables : EvmStmt :=
  let entry (m o : Nat) (t : Nat) : EvmStmt :=
    mstore (eAdd (gv vPTR) (c (64 * (m + 2 ^ t) + o)))
      (eAdd (eMload (eAdd (gv vPTR) (c (64 * m + o)))) (eMload (eAdd (gv vA) (c o))))
  let bit (t : Nat) : EvmStmt := seqList (
    [sv vA (eAdd (c XP85) (eShl (eAdd (eShl (gv vQ) (c 2)) (c t)) (c 6)))] ++
    (List.range (2 ^ t)).flatMap (fun m => [entry m 0 t, entry m 32 t]))
  forUp vQ (c 0) (c 32) (seqList ([
    sv vPTR (eAdd (c NL) (eShl (gv vQ) (c 10))),
    mstore (gv vPTR) (c 0), mstore (eAdd (gv vPTR) (c 32)) (c 0)] ++ (List.range 4).map bit))

def fVerify (s : Shape) (dbg : Nat := 0) : EvmFn :=
  let formDesc : List UInt8 :=
    (s.chunks.flatMap le64) ++ le64 s.wordMax ++ le64 s.numWords
  let mRowsLog := Nat.log2 s.mRows
  -- `dbg = k > 0` (a measurement build, never deployed): return the registers after stage `k`.
  let stage (k : Nat) : EvmStmt :=
    if dbg = k then whenDo (c 1) (seqList [c 0x1100, c 0x1800, .halt .returnOp]) else .skip
  { name := "_verify"
    body := seqList [
      -- `dovetail_lift::verify`: the balance, then `C'`
      sv vT (cdU64LE (c s.oBal)),
      require (eLt (gv vT) (c P)) "Layout()",
      .callFn fnLift,
      sv vGA (gv (vPAR0 + 2)), .callFn fnGfTab, sv vT (c 0x87), .callFn fnGfMulTab,
      sv vGA (eXor (gv vGC) (gv (vPAR0 + 1))), .callFn fnGfTab, sv vT (c 0x87), .callFn fnGfMulTab,
      require (eEq (eXor (gv vGC) (gv vPAR0)) (eAnd (cdLE256 (c s.oVh)) (c M128))) "Parity()",
      stage 1,
      -- the transcript of the statement and the lift
      st TB (c chanH0), sv vUSED (c 4),
      absorbCd "dovetail/root" (c s.oRoot) (c s.rootBytes),
      absorbCd "dovetail/v_h" (c s.oVh) (c 16),
      absorbCd "dovetail/balance" (c s.oBal) (c 8),
      mcopy (c (TB + 64)) (c CBUF) (c (8 * liftCoeffs)),
      absorbBuf "dovetail/lift" (c (8 * liftCoeffs)),
      drawExt (c XI), drawExt (c RHO),
      -- powers of `ξ`, their lane words, the nibble tables
      xOne (c XPU),
      forUp vI (c 1) (c 128)
        (xMul (eAdd (c XPU) (eMul (gv vI) (c 160))) (eAdd (c (XPU - 160)) (eMul (gv vI) (c 160))) (c XI)),
      xMul (c XI128) (c (XPU + 160 * 127)) (c XI),
      forUp vI (c 0) (c 128) (ops (pack85 (eAdd (c XPU) (eMul (gv vI) (c 160))) false ++
        [eAdd (c (XP85 + 32)) (eShl (gv vI) (c 6)), opMstore, eAdd (c XP85) (eShl (gv vI) (c 6)), opMstore])),
      nibbleTables,
      stage 2,
      -- `v = C'(ξ) + ρ S`, `C'(ξ) = A0 + ξ^128 (A1 + ξ^128 A2)`
      liftBlock 0 128 0 T1, liftBlock 128 256 128 T2, liftBlock 256 liftCoeffs 256 T3,
      xMul (c T3) (c T3) (c XI128), xAdd (c T2) (c T2) (c T3),
      xMul (c T2) (c T2) (c XI128), xAdd (c VCL) (c T1) (c T2),
      xMulB (c T1) (c RHO) (cdU64LE (c s.oBal)), xAdd (c VCL) (c VCL) (c T1),
      -- `absorb_linear_header`
      seqList ((bytesWords s.descriptor).zipIdx.map fun (w, i) => st (TB + 64 + 32 * i) (c w)),
      absorbBuf "outerlab71/params" (c s.descriptor.length),
      mstore8 (c (TB + 64)) (c 1), absorbBuf "outerlab71/kind" (c 1),
      absorbCd "outerlab71/root" (c s.oRoot) (c s.rootBytes),
      absorbBuf "outerlab71/linear-form/v2" (c 0),
      st (TB + 64) (c (bytesToNatBE (formDesc.take 32))),
      st (TB + 96) (c (bytesToNatBE (formDesc.drop 32 ++ List.replicate 24 0))),
      calldataCopy (c (TB + 104)) (c s.oRh) (c (16 * s.h)),
      absorbBuf "dovetail/form" (c (40 + 16 * s.h)),
      extBE (TB + 64) XI, extBE (TB + 104) RHO, absorbBuf "dovetail/form-chals" (c 80),
      -- `verify_open_with`: kind, `v`, weight
      require (eEq (eShr (eCalldataLoad (c s.oOpen)) (c 248)) (c 1)) "KindMismatch()",
      extBE (TB + 64) VCL, absorbBuf "outerlab71/v_claim" (c 40),
      sv vWT (eAnd (cdLE256 (c s.oWt)) (c M128)),
      require (eLe (gv vWT) (c (2 ^ s.n))) "WeightBoundExceeded()",
      st (TB + 64) (eShl (eAnd (gv vWT) (c mask64)) (c 192)),
      st (TB + 72) (eShl (eShr (gv vWT) (c 64)) (c 192)),
      absorbBuf "outerlab71/weight" (c 16),
      stage 3,
      -- `FastBool`: retry and norms, then seed, outputs, `λ`
      require (eLt (eShr (eCalldataLoad (c s.oFb)) (c 248)) (c 4)) "FastBoolNormBound()",
      sv vNORM (c 0),
      forUp vI (c 0) (c 160) (seqList [
        sv vU (eAnd (eShr (cdU64LE (eAdd (c (s.oFb + 1)) (eShl (eShr (gv vI) (c 1)) (c 3))))
          (eShl (eAnd (gv vI) (c 1)) (c 5))) (c 0xffffffff)),
        ifThenElse (eShr (gv vU) (c 31))
          (seqList [sv vU (eSub (c (2 ^ 32)) (gv vU)),
            mstore (eAdd (c YV) (eShl (gv vI) (c 5))) (eSub (c P) (gv vU))])
          (mstore (eAdd (c YV) (eShl (gv vI) (c 5))) (gv vU)),
        sv vNORM (eAdd (gv vNORM) (eMul (gv vU) (gv vU))),
        whenDo (eEq (eMod (gv vI) (c 40)) (c 39)) (seqList [
          require (eLe (gv vNORM) (c s.fbCap)) "FastBoolNormBound()",
          sv vNORM (c 0)])]),
      mstore8 (c (TB + 64)) (eShr (eCalldataLoad (c s.oFb)) (c 248)),
      absorbBuf "fastbool/retry" (c 1),
      .callFn fnDrawWord, .callFn fnDrawWord, .callFn fnDrawWord, .callFn fnDrawWord,
      st HB (ops ([ld TB] ++ bswapLanes)),
      forUp vI (c 0) (c 20) (mstore (eAdd (c (TB + 64)) (eShl (gv vI) (c 5)))
        (ops ([eCalldataLoad (eAdd (c (s.oFb + 1)) (eShl (gv vI) (c 5)))] ++ bswapLanes))),
      absorbBuf "fastbool/y" (c 640),
      forUp vI (c 0) (c 160) (drawExt (eAdd (c LAM) (eMul (gv vI) (c 160)))),
      accZero,
      forUp vI (c 0) (c 160) (seqList [
        sv vU (eAdd (c LAM) (eMul (gv vI) (c 160))),
        sv vT (eMload (eAdd (c YV) (eShl (gv vI) (c 5)))),
        limbs fun l => st (ACC + 32 * l) (eAdd (ld (ACC + 32 * l)) (eMul (xld (gv vU) l) (gv vT)))]),
      limbs fun l => st (LAMY + 32 * l) (eMod (ld (ACC + 32 * l)) (c P)),
      stage 4,
      -- opening terms and the sumcheck
      drawExt (c CSQ), drawExt (c CEV), drawExt (c CZE),
      xMulB (c CLAIM) (c CSQ) (gv vWT),
      xMul (c T1) (c CEV) (c VCL), xAdd (c CLAIM) (c CLAIM) (c T1),
      xAdd (c CLAIM) (c CLAIM) (c LAMY),
      sv vBAD (c 0),
      forUp vRI (c 0) (c s.n) (.callFn fnRound),
      require (eIsZero (gv vBAD)) "NonCanonical()",
      stage 5,
      -- the final check
      forUp vI (c 0) (c s.h) (mstore (eAdd (c RHB) (eShl (gv vI) (c 5)))
        (eAnd (cdLE256 (eAdd (c s.oRh) (eShl (gv vI) (c 4)))) (c M128))),
      .callFn fnWeightAt,
      stage 6,
      .callFn fnFastBool,
      stage 7,
      loadExtLE (c SCF) (c s.oScf) (c (TB + 64)),
      require (eIsZero (gv vBAD)) "NonCanonical()",
      xAdd (c T1) (c CSQ) (c CZE), xMul (c T2) (c SCF) (c SCF), xMul (c T1) (c T1) (c T2),
      xMul (c T2) (c CEV) (c WZ), xAdd (c T2) (c T2) (c AUX), xSub (c T2) (c T2) (c CZE),
      xMul (c T2) (c T2) (c SCF), xAdd (c T1) (c T1) (c T2),
      stage 8,
      require (xEq (c T1) (c CLAIM)) "SumcheckFinalMismatch()",
      absorbBuf "outerlab71/sc_final" (c 40),
      -- the row evaluations
      sv vPT (c (ZST + 160 * (6 + s.lCol))), sv vNK (c mRowsLog), sv vDT (c ROWE), .callFn fnEqTable,
      xZero (c ACC),
      forUp vI (c 0) (c s.mRows) (seqList [
        loadExtLE (c T1) (eAdd (c s.oRows) (eMul (gv vI) (c 40))) (eAdd (c (TB + 64)) (eMul (gv vI) (c 40))),
        xMul (c T1) (c T1) (eAdd (c ROWE) (eMul (gv vI) (c 160))),
        xAdd (c ACC) (c ACC) (c T1)]),
      require (eIsZero (gv vBAD)) "NonCanonical()",
      require (xEq (c ACC) (c SCF)) "RowEvalMismatch()",
      absorbBuf "outerlab71/row_evals" (c (40 * s.mRows))]
  }

/-! ## 12. Entry point -/

/-- `dovetailFront(bytes)` with `data` at the canonical offset `0x20`, long enough for what this
contract reads, inside the calldata. -/
def decodeArgs (s : Shape) : EvmStmt :=
  seqList [
    requireCalldataMin 68,
    require (eEq (eCalldataLoad (c 4)) (c 32)) "InvalidTerms()",
    sv vLEN (eCalldataLoad (c 36)),
    require (eLt (gv vLEN) (c (2 ^ 24))) "InvalidTerms()",
    require (eLe (c (s.frontEnd - 68)) (gv vLEN)) "InvalidTerms()",
    require (eLe (eAdd (gv vLEN) (c 68)) eCalldataSize) "InvalidTerms()"]

def progFor (p : Kat.Profile) (dbg : Nat := 0) : EvmProg :=
  let s := Shape.ofProfile p
  { fns := #[fExtMul, fDrawWord, fDrawFp, fDrawExt, fAbsorbBuf, fAbsorbCd, fLoadExtLE, fGfTab,
      fGfMulTab, fEqTable, fMleFold, fLutEval, fBuildLut, fUpper, fLayer1, fFastBool s, fLift s,
      fRound s, fWeightAt s, fVerify s dbg]
    main := selectorDispatch [
      ("dovetailFront(bytes)", seqList [decodeArgs s, .callFn fnVerify, returnWords [c 1]])
    ] (revertErr "InvalidTerms()") }

/-! ## 13. Known answers -/

-- Every shape fits EIP-170 (and the static stack and call-graph checks of `EvmProg.compile`).
#guard Kat.profiles.all fun p => match (progFor p).compile with
  | .ok code => code.size ≤ maxCodeSize | .error _ => false

/-- What the code assumes of a shape: the Dovetail layout is valid (`dovetail_lift::is_valid`), the
`FastBool` schedule covers `n`, the row/column split matches `m_rows`, and every table fits its
memory region. -/
def shapeFits (s : Shape) : Bool :=
  s.n == s.h + 1 && s.chunks.length == 3 && s.chunks.all (· ≤ 7) && 12 ≤ s.n && s.n ≤ 24 &&
  2 ^ s.h * 128 ^ 2 < P && s.numWords * s.wordMax < P && s.numWords * 2 ^ s.wordLog ≤ 2 ^ s.h &&
  s.wordLog ≤ 5 && 2 ≤ s.wordBits && s.wordWeights.length == 2 ^ s.wordLog &&
  s.fbExps.length == 5 && s.fbExps.foldl (· + ·) 0 == s.n && s.fbExp 0 ≤ 12 &&
  (List.range 4).all (fun i => s.fbExp (i + 1) ≤ 3) &&
  s.mRows == 2 ^ (s.n - 6 - s.lCol) && s.mRows ≤ 32 && s.descriptor.length == 120 &&
  40 + 16 * s.h ≤ 8 * 382 && 16 * s.h ≤ 24 * 32

#guard Kat.profiles.all fun p => shapeFits (Shape.ofProfile p)

-- The channel starts where `KeccakChannel::new("dsig-lattice-pcs/dovetail")` does.
#guard chanH0 == Kat.chanH0
#guard bytesToNatBE ((keccak256Bytes (natToBytesBE 32 chanH0)).take 8) == Kat.chanWord0

/-- Carryless product of two polynomials over `GF(2)`. -/
def clmulModel (a b : Nat) : Nat :=
  (List.range 128).foldl (fun acc i => if b.testBit i then acc ^^^ (a <<< i) else acc) 0

/-- `GF(2)[X] / (X^128 + X^7 + X^2 + X + 1)`, reducing from the top. -/
def gfModel (a b : Nat) : Nat :=
  ((List.range 127).reverse.foldl (fun r k =>
    if r.testBit (k + 128) then r ^^^ ((2 ^ 128 + 0x87) <<< k) else r) (clmulModel a b))

-- The model is `Gf128::mul` on the Rust known answers.
#guard Kat.gf128Products.all fun (a, b, prod) => gfModel a b == prod

/-- `gfMul(uint256,uint256)`: the bytecode's `GF(2^128)` product alone. -/
def gfKernelProg : EvmProg := {
  fns := #[fExtMul, fDrawWord, fDrawFp, fDrawExt, fAbsorbBuf, fAbsorbCd, fLoadExtLE, fGfTab, fGfMulTab]
  main := selectorDispatch [
    ("gfMul(uint256,uint256)", seqList [
      sv vGA (eCalldataLoad (c 4)), .callFn fnGfTab, sv vT (eCalldataLoad (c 36)), .callFn fnGfMulTab,
      returnWords [gv vGC]])
  ] (revertErr "InvalidTerms()")
}

def runGf (a b : Nat) : Option Nat :=
  let cd := natToBytesBE 4 (abiSelector32 "gfMul(uint256,uint256)").toNat ++ natToBytesBE 32 a ++ natToBytesBE 32 b
  match gfKernelProg.eval (katCtx cd) (katState 1000000) with
  | .ok e => if e.failed then none else some (bytesToNatBE e.output)
  | .error _ => none

-- The bytecode computes the Rust products.
#guard Kat.gf128Products.all fun (a, b, prod) => runGf a b == some prod

/-- `keccak_column(seed, chain, layer, k)`: the half of `keccak256(seed || index)` the code reads. -/
def columnModel (seed : List UInt8) (chain layer k : Nat) : Nat :=
  let h := bytesToNatBE (keccak256Bytes (seed ++ natToBytesBE 32 (chain * 2 ^ 40 + layer * 2 ^ 32 + k / 2)))
  if k % 2 = 0 then h / 2 ^ 128 else h % 2 ^ 128

-- The column rule is `fastbool::keccak_column` on the Rust known answers.
#guard Kat.columns.all fun (ch, ly, k, col) =>
  columnModel ((List.range 32).map fun i => UInt8.ofNat (7 * i + 3)) ch ly k == col

/-! ## 14. Theorems -/

/-- **The emitted bytecode runs the program.** For every shape, the code `EvmProg.compile` returns
and `(progFor p).eval` exit observationally equal under Jaune from every state with an empty stack. -/
theorem progFor_refines (p : Kat.Profile) (dbg : Nat) (code : ByteArray)
    (hComp : (progFor p dbg).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((progFor p dbg).eval ctx s) :=
  evmCompile_sound_jaune_exit (progFor p dbg) code hComp ctx hCode s hEmpty

/-- The lazy sums stay inside their lanes and words: a table entry is at most four values `≤ p`, a
`FastBool` column eleven entries, layer 1's totals four chains of those (`< 2^85`, the narrowest
lane); a nibble-table lookup sums at most 128 canonical powers; the lift's `C'(ξ)` blocks and
`⟨λ, y⟩` sum at most 160 products of canonical values (`< 2^256`); a column's `Ext5` product feeds
at most eight terms into a 256-bit accumulator. -/
theorem lane_bounds :
    4 * 11 * 4 * P < 2 ^ 85 ∧ 128 * P < 2 ^ 85 ∧ 160 * ((P - 1) * (P - 1)) < 2 ^ 256 ∧
    8 * P < 2 ^ 256 ∧ (2 ^ 32) ^ 2 * 40 < 2 ^ 256 := by
  decide

#assert_std_axioms progFor_refines lane_bounds

end Dreggference.Evm.OuterLabDovetail
