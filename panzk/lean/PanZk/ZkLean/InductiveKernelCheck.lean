import PanZk.ZkLean.ClosureNbeAndPropErasure
import PanZk.ZkLean.TypeCheckCert
import PanZk.ZkLean.Teeth
import PanZk.Zkvm.SemDsl
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.ZkLean.InductiveKernelCheck` — Efficient In-Circuit `.zolean` Custom User Inductives

Single-source Lean 4 specification, 2-word 128-bit SWAR `LevelNorm` inequality/zero/nonzero algebra,
linear-pass `O(#fields)` inductive & recursor kernel checker (`0` AST re-hashing over already
authenticated `exprCertArr` / `lvlCertArr` DAG pointers), `zkLeanSemBook` extension regions
(`R_17 .. R_23`), soundness theorems, and adversarial negative teeth:

1. **2-Word 128-Bit SWAR `LevelNorm` Inequality & Guard Algebra (`swar128Leq`, `swar128IsZero`,
   `swar128IsNeverZero`, `swar128SuccBitwise`, `swar128MaxBitwise`, `swar128ImaxBitwise`):**
   * Decides full polymorphic `Level.leq u v` across all `2^3 = 8` `imax` zero-sets (`20 × 6`-bit
     lanes packed into `(nfLo, nfHi) : Swar128`) in straight-line bitwise/subtraction word ops
     with zero loops, zero branching, and zero `2^k` table blowup (`level_leq_iff_swar128Leq`).
   * Decides `Level.isZero` in 2 ops (`(nfLo ||| nfHi) == 0`, `level_isZero_iff_swar128IsZero`)
     and `Level.isNeverZero` in 1 op (`(nfLo &&& 0x3F) != 0`, `level_isNeverZero_iff_swar128IsNeverZero`).
2. **Linear-Pass Custom Inductive Kernel Checker (`checkCustomInductive`):**
   * **Strict Positivity (`inductiveCheck_strict_positivity_sound`):** Verifies every recursive
     occurrence of `I` in constructor fields appears strictly to the right of arrows (`Π ys, I params idx`)
     with zero occurrences in left domains, zero unapproved type-family/alias wrappers (`Hide Bad`,
     `ConstBad`), and zero `OpaqueSubterm` smuggling.
   * **Universe Bounds & `Prop` Large-Elimination Guard (`inductiveCheck_prop_large_elim_guard_sound`):**
     Enforces `swar128Leq u_j u_res` on every constructor field when `¬ swar128IsZero u_res`, and
     matches Lean 4's `smallOnlyOf` (`elim_only_at_universe_zero`) identically so `Prop` inductives
     allow large elimination iff `0` constructors or `1` constructor whose every field is in `Prop`
     or occurs as a result index.
   * **Recursor & `ι`-Reduction Synthesis (`recursorSynth_iota_sound`):** Verifies canonical recursor
     types (`params`, `motive`, `minors`, `indices`, `major`) and proves that each synthesized
     `RecRule` computes its redex (`RawConv`) and equates it at every type the redex has (`DefEq`).
3. **Adversarial Negative Exploit Teeth (`#assert_std_axioms`):**
   * `tooth_nonpositive_inductive_bad_rejected`: rejects `(Bad -> False) -> Bad` and `Hide Bad`,
     plus constructive proof that admitting unchecked `Bad` inhabits `False`.
   * `tooth_prop_two_ctor_large_elim_rejected`: rejects large elimination on 2-ctor `PropBool : Prop`,
     plus constructive proof that admitting large-eliminating `PropBool.rec` equates `0` and `1` at `Nat`.
   * `tooth_universe_bump_smuggling_rejected`: rejects `Type 1` (`Sort 2`) field inside `Type 0`
     (`Sort 1`) inductive via `swar128Leq`, `checkCustomInductive`, and `checkDecl`.
4. **Single-Source Narrow `zkLeanSemBook` Regions (`R_17 .. R_23`):**
   * `R_17: ind_swar_lvl`, `R_18: ind_expr_pos`, `R_19: ind_check_ctor`,
     `R_20: ind_check_minor_rhs`, `R_21: ind_check_rec_inst`, `R_22: ind_merkle_fold`,
     `R_23: custom_ind_root` (0 `mul`/`block` ops; 0 sponges in AST/level walks `R_17..R_20`).
-/

namespace PanZk.ZkLean.InductiveKernelCheck

open PanZk.ZkLean
open PanZk.ZkLean.ClosureNbeAndPropErasure
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl

set_option autoImplicit false

/-! ## 1. Domain Constants & 2-Word 128-Bit SWAR `LevelNorm` Bitwise Algebra -/

/-- Minimum constant ID reserved for user-submitted custom inductive blocks (`2^48`).
All base environment declarations live strictly below this threshold, preventing constant-ID
shadowing between base axioms/types (e.g. `False`, `Nat`) and custom inductives in `O(1)`. -/
def customIndConstIdBase : Nat := 2 ^ 48
def customIndConstIdBaseBv : BitVec 64 := 0x0001000000000000#64

/-- Domain tags matching `PanZk.ZkLean.SemVmBook` bit-for-bit. -/
def domEnvRootBv    : BitVec 64 := 0x5A4C454E56525431#64 -- "ZLENVRT1"
def domEnvLeafBv    : BitVec 64 := 0x5A4C454E564C4631#64 -- "ZLENVLF1"
def domInstBodyBv   : BitVec 64 := 0x5A4C494E53544231#64 -- "ZLINSTB1"
def domZoleanPreBv  : BitVec 64 := 0x5A4F4C4E50524531#64 -- "ZOLNPRE1"
def domZoleanGoalBv : BitVec 64 := 0x5A4F4C4E474F414C#64 -- "ZOLNGOAL"
def emptyCtxBv      : BitVec 64 := 0xFFFFFFFF#64

/-- Even-lane 6-bit mask (`lanes 0, 2, 4, 6, 8` = `0x003F03F03F03F03F`). -/
def evenMask60 : BitVec 64 := pack10x6 63 0 63 0 63 0 63 0 63 0

/-- Even-lane unit mask (`1` in LSB of lanes `0, 2, 4, 6, 8`). -/
def evenOne60 : BitVec 64 := pack10x6 1 0 1 0 1 0 1 0 1 0

/-- Guard bit directly above each even 6-bit lane (`bits 6, 18, 30, 42, 54` = `0x0040040040040040`). -/
def borrowGuard60 : BitVec 64 := evenOne60 <<< 6

/-- All 10 lanes set to `62` (strict `< 63` overflow guard before `swar128Succ`). -/
def all62Mask60 : BitVec 64 := pack10x6 62 62 62 62 62 62 62 62 62 62

/-- `cHat` lane unit masks (`+1` unconditionally in `swar128Succ`). -/
def cHatOneLo : BitVec 64 := pack10x6 1 1 0 1 0 1 0 1 0 0
def cHatOneHi : BitVec 64 := pack10x6 1 0 0 1 0 0 1 0 0 0

/-- `k_p` lane full masks (`+1` only when non-zero in `swar128Succ`). -/
def kMaskLo : BitVec 64 := pack10x6 0 0 63 0 63 0 63 0 63 63
def kMaskHi : BitVec 64 := pack10x6 0 63 63 0 63 63 0 63 63 63

/-- Precomputed 128-bit SWAR images of universe parameters `0, 1, 2`. -/
def swarParam0 : Swar128 := swar128Param 0
def swarParam1 : Swar128 := swar128Param 1
def swarParam2 : Swar128 := swar128Param 2

/-- 5-even-lane SWAR unsigned `≤` on masked words (`aE, bE` live inside `evenMask60`).
Each lane computes `(64 + b_i) - a_i ∈ [1, 127]`, never borrowing across lanes; bit `6` of each
lane remains `1` iff `a_i ≤ b_i`. -/
def swarEvenLeq (aE bE : BitVec 64) : Bool :=
  ((((bE ||| borrowGuard60) - aE) &&& borrowGuard60) == borrowGuard60)

/-- Full 10×6-bit SWAR lanewise `≤` in straight-line word ops (`0` loops, `0` branches). -/
def swar60Leq (a b : BitVec 64) : Bool :=
  let aE := a &&& evenMask60
  let bE := b &&& evenMask60
  let aO := (a >>> 6) &&& evenMask60
  let bO := (b >>> 6) &&& evenMask60
  swarEvenLeq aE bE && swarEvenLeq aO bO

/-- Full 2-word 128-bit SWAR polymorphic `Level.leq` across all 8 `imax` zero-sets (`20` lanes). -/
def swar128Leq (a b : Swar128) : Bool :=
  swar60Leq a.1 b.1 && swar60Leq a.2 b.2

/-- Exact 2-op SWAR `Level.isZero`: `a ≡ 0` iff all 120 bits are `0`. -/
def swar128IsZero (a : Swar128) : Bool :=
  (a.1 ||| a.2) == 0#64

/-- Exact 1-op SWAR `Level.isNeverZero`: `eval (fun _ => 0) l ≥ 1` iff `(zTuple 7 l).cHat ≠ 0`,
which occupies the lowest 6 bits (`lane 0`) of `nfLo`. -/
def swar128IsNeverZero (a : Swar128) : Bool :=
  (a.1 &&& 0x3F#64) != 0#64

/-- 5-even-lane SWAR unsigned `max` on masked words (`aE, bE` live inside `evenMask60`). -/
def swarEvenMax (aE bE : BitVec 64) : BitVec 64 :=
  let g := ((bE ||| borrowGuard60) - aE) &&& borrowGuard60
  let m := g - (g >>> 6)
  (bE &&& m) ||| (aE &&& (evenMask60 ^^^ m))

/-- Full 10×6-bit SWAR lanewise `max` in straight-line word ops. -/
def swar60Max (a b : BitVec 64) : BitVec 64 :=
  let maxE := swarEvenMax (a &&& evenMask60) (b &&& evenMask60)
  let maxO := swarEvenMax ((a >>> 6) &&& evenMask60) ((b >>> 6) &&& evenMask60)
  maxE ||| (maxO <<< 6)

/-- Bitwise 2-word `Swar128` `max` matching `swar128Max` bit-for-bit. -/
def swar128MaxBitwise (a b : Swar128) : Swar128 :=
  (swar60Max a.1 b.1, swar60Max a.2 b.2)

/-- 5-even-lane SWAR nonzero-increment indicator (`1` in LSB of even lane iff lane `> 0`). -/
def swarEvenNzInc (xE : BitVec 64) : BitVec 64 :=
  (((xE + evenMask60) &&& borrowGuard60) >>> 6)

/-- Bitwise 10×6-bit `succ` (`+1` on `cHat` lanes, `+1` iff nonzero on `k_p` lanes). -/
def swar60Succ (cHatOne kMask a : BitVec 64) : BitVec 64 :=
  let ak := a &&& kMask
  let kE := ak &&& evenMask60
  let kO := (ak >>> 6) &&& evenMask60
  let incK := swarEvenNzInc kE ||| (swarEvenNzInc kO <<< 6)
  a + cHatOne + incK

/-- Bitwise 2-word `Swar128` `succ` matching `swar128Succ` bit-for-bit (for lanes `< 63`). -/
def swar128SuccBitwise (a : Swar128) : Swar128 :=
  (swar60Succ cHatOneLo kMaskLo a.1, swar60Succ cHatOneHi kMaskHi a.2)

/-- Group bit-masks for the 8 `imax` zero-sets inside `(nfLo, nfHi)`. -/
def imaxMaskM7Lo : BitVec 64 := pack10x6 63  0  0  0  0  0  0  0  0  0
def imaxMaskM6Lo : BitVec 64 := pack10x6  0 63 63  0  0  0  0  0  0  0
def imaxMaskM5Lo : BitVec 64 := pack10x6  0  0  0 63 63  0  0  0  0  0
def imaxMaskM3Lo : BitVec 64 := pack10x6  0  0  0  0  0 63 63  0  0  0
def imaxMaskM4Lo : BitVec 64 := pack10x6  0  0  0  0  0  0  0 63 63 63
def imaxMaskM2Hi : BitVec 64 := pack10x6 63 63 63  0  0  0  0  0  0  0
def imaxMaskM1Hi : BitVec 64 := pack10x6  0  0  0 63 63 63  0  0  0  0
def imaxMaskM0Hi : BitVec 64 := pack10x6  0  0  0  0  0  0 63 63 63 63

/-- Bitwise 2-word `Swar128` `imax` matching `swar128Imax` bit-for-bit. -/
def swar128ImaxBitwise (a b : Swar128) : Swar128 :=
  let (mLo, mHi) := swar128MaxBitwise a b
  let keep (nz : Bool) (mask : BitVec 64) : BitVec 64 := if nz then mask else 0#64
  let maskLo :=
    keep ((b.1 &&& 0x3F#64) != 0#64) imaxMaskM7Lo |||
    keep (((b.1 >>> 6) &&& 0x3F#64) != 0#64) imaxMaskM6Lo |||
    keep (((b.1 >>> 18) &&& 0x3F#64) != 0#64) imaxMaskM5Lo |||
    keep (((b.1 >>> 30) &&& 0x3F#64) != 0#64) imaxMaskM3Lo |||
    keep (((b.1 >>> 42) &&& 0x3F#64) != 0#64) imaxMaskM4Lo
  let maskHi :=
    keep ((b.2 &&& 0x3F#64) != 0#64) imaxMaskM2Hi |||
    keep (((b.2 >>> 18) &&& 0x3F#64) != 0#64) imaxMaskM1Hi |||
    keep (((b.2 >>> 36) &&& 0x3F#64) != 0#64) imaxMaskM0Hi
  (mLo &&& maskLo, mHi &&& maskHi)

/-! ### Bit-Exact Soundness & Completeness of SWAR 128-Bit Arithmetic -/

private def pack5EvenNat (x0 x2 x4 x6 x8 : Nat) : Nat :=
  x0 + 2 ^ 12 * x2 + 2 ^ 24 * x4 + 2 ^ 36 * x6 + 2 ^ 48 * x8

private theorem pack10x6_getLsbD (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Nat)
    (i : Nat) (hi : i < 64) :
    (pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9).getLsbD i =
      if i < 6 then c0.testBit i
      else if i < 12 then c1.testBit (i - 6)
      else if i < 18 then c2.testBit (i - 12)
      else if i < 24 then c3.testBit (i - 18)
      else if i < 30 then c4.testBit (i - 24)
      else if i < 36 then c5.testBit (i - 30)
      else if i < 42 then c6.testBit (i - 36)
      else if i < 48 then c7.testBit (i - 42)
      else if i < 54 then c8.testBit (i - 48)
      else if i < 60 then c9.testBit (i - 54)
      else false := by
  unfold pack10x6
  simp only [BitVec.getLsbD_or,
    placeField64_getLsbD 0  6 _ (by decide) i hi,
    placeField64_getLsbD 6  6 _ (by decide) i hi,
    placeField64_getLsbD 12 6 _ (by decide) i hi,
    placeField64_getLsbD 18 6 _ (by decide) i hi,
    placeField64_getLsbD 24 6 _ (by decide) i hi,
    placeField64_getLsbD 30 6 _ (by decide) i hi,
    placeField64_getLsbD 36 6 _ (by decide) i hi,
    placeField64_getLsbD 42 6 _ (by decide) i hi,
    placeField64_getLsbD 48 6 _ (by decide) i hi,
    placeField64_getLsbD 54 6 _ (by decide) i hi,
    BitVec.getLsbD_ofNat]
  by_cases h0 : i < 6
  · simp [h0, hi, show ¬(6 ≤ i) by omega, show ¬(12 ≤ i) by omega, show ¬(18 ≤ i) by omega,
      show ¬(24 ≤ i) by omega, show ¬(30 ≤ i) by omega, show ¬(36 ≤ i) by omega,
      show ¬(42 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(54 ≤ i) by omega]
  · by_cases h1 : i < 12
    · simp [h0, h1, show 6 ≤ i by omega, show i - 6 < 64 by omega, show ¬(12 ≤ i) by omega,
        show ¬(18 ≤ i) by omega, show ¬(24 ≤ i) by omega, show ¬(30 ≤ i) by omega,
        show ¬(36 ≤ i) by omega, show ¬(42 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(54 ≤ i) by omega]
    · by_cases h2 : i < 18
      · simp [h0, h1, h2, show 12 ≤ i by omega, show i - 12 < 64 by omega, show ¬(18 ≤ i) by omega,
          show ¬(24 ≤ i) by omega, show ¬(30 ≤ i) by omega, show ¬(36 ≤ i) by omega,
          show ¬(42 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(54 ≤ i) by omega]
      · by_cases h3 : i < 24
        · simp [h0, h1, h2, h3, show 18 ≤ i by omega, show i - 18 < 64 by omega, show ¬(24 ≤ i) by omega,
            show ¬(30 ≤ i) by omega, show ¬(36 ≤ i) by omega, show ¬(42 ≤ i) by omega,
            show ¬(48 ≤ i) by omega, show ¬(54 ≤ i) by omega]
        · by_cases h4 : i < 30
          · simp [h0, h1, h2, h3, h4, show 24 ≤ i by omega, show i - 24 < 64 by omega, show ¬(30 ≤ i) by omega,
              show ¬(36 ≤ i) by omega, show ¬(42 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(54 ≤ i) by omega]
          · by_cases h5 : i < 36
            · simp [h0, h1, h2, h3, h4, h5, show 30 ≤ i by omega, show i - 30 < 64 by omega,
                show ¬(36 ≤ i) by omega, show ¬(42 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(54 ≤ i) by omega]
            · by_cases h6 : i < 42
              · simp [h0, h1, h2, h3, h4, h5, h6, show 36 ≤ i by omega, show i - 36 < 64 by omega,
                  show ¬(42 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(54 ≤ i) by omega]
              · by_cases h7 : i < 48
                · simp [h0, h1, h2, h3, h4, h5, h6, h7, show 42 ≤ i by omega, show i - 42 < 64 by omega,
                    show ¬(48 ≤ i) by omega, show ¬(54 ≤ i) by omega]
                · by_cases h8 : i < 54
                  · simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, show 48 ≤ i by omega,
                      show i - 48 < 64 by omega, show ¬(54 ≤ i) by omega]
                  · by_cases h9 : i < 60
                    · simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, show 54 ≤ i by omega, show i - 54 < 64 by omega]
                    · simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem pack10x6_or (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat) :
    (pack10x6 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ||| pack10x6 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) =
      pack10x6 (a0 ||| b0) (a1 ||| b1) (a2 ||| b2) (a3 ||| b3) (a4 ||| b4)
               (a5 ||| b5) (a6 ||| b6) (a7 ||| b7) (a8 ||| b8) (a9 ||| b9) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, pack10x6_getLsbD _ _ _ _ _ _ _ _ _ _ i hi,
      pack10x6_getLsbD _ _ _ _ _ _ _ _ _ _ i hi, pack10x6_getLsbD _ _ _ _ _ _ _ _ _ _ i hi]
  by_cases h0 : i < 6; · simp [h0, Nat.testBit_or]
  by_cases h1 : i < 12; · simp [h0, h1, Nat.testBit_or]
  by_cases h2 : i < 18; · simp [h0, h1, h2, Nat.testBit_or]
  by_cases h3 : i < 24; · simp [h0, h1, h2, h3, Nat.testBit_or]
  by_cases h4 : i < 30; · simp [h0, h1, h2, h3, h4, Nat.testBit_or]
  by_cases h5 : i < 36; · simp [h0, h1, h2, h3, h4, h5, Nat.testBit_or]
  by_cases h6 : i < 42; · simp [h0, h1, h2, h3, h4, h5, h6, Nat.testBit_or]
  by_cases h7 : i < 48; · simp [h0, h1, h2, h3, h4, h5, h6, h7, Nat.testBit_or]
  by_cases h8 : i < 54; · simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, Nat.testBit_or]
  by_cases h9 : i < 60; · simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, Nat.testBit_or]
  simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem pack10x6_and (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat) :
    (pack10x6 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 &&& pack10x6 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) =
      pack10x6 (a0 &&& b0) (a1 &&& b1) (a2 &&& b2) (a3 &&& b3) (a4 &&& b4)
               (a5 &&& b5) (a6 &&& b6) (a7 &&& b7) (a8 &&& b8) (a9 &&& b9) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, pack10x6_getLsbD _ _ _ _ _ _ _ _ _ _ i hi,
      pack10x6_getLsbD _ _ _ _ _ _ _ _ _ _ i hi, pack10x6_getLsbD _ _ _ _ _ _ _ _ _ _ i hi]
  by_cases h0 : i < 6; · simp [h0, Nat.testBit_and]
  by_cases h1 : i < 12; · simp [h0, h1, Nat.testBit_and]
  by_cases h2 : i < 18; · simp [h0, h1, h2, Nat.testBit_and]
  by_cases h3 : i < 24; · simp [h0, h1, h2, h3, Nat.testBit_and]
  by_cases h4 : i < 30; · simp [h0, h1, h2, h3, h4, Nat.testBit_and]
  by_cases h5 : i < 36; · simp [h0, h1, h2, h3, h4, h5, Nat.testBit_and]
  by_cases h6 : i < 42; · simp [h0, h1, h2, h3, h4, h5, h6, Nat.testBit_and]
  by_cases h7 : i < 48; · simp [h0, h1, h2, h3, h4, h5, h6, h7, Nat.testBit_and]
  by_cases h8 : i < 54; · simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, Nat.testBit_and]
  by_cases h9 : i < 60; · simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, Nat.testBit_and]
  simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem nat_and_63_of_lt {x : Nat} (hx : x < 64) : x &&& 63 = x := by
  have := Nat.and_two_pow_sub_one_eq_mod x 6
  rw [show 2 ^ 6 - 1 = 63 by decide] at this
  rw [this, Nat.mod_eq_of_lt hx]

private theorem pack10x6_toNat (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Nat)
    (h0 : c0 < 64) (h1 : c1 < 64) (h2 : c2 < 64) (h3 : c3 < 64) (h4 : c4 < 64)
    (h5 : c5 < 64) (h6 : c6 < 64) (h7 : c7 < 64) (h8 : c8 < 64) (h9 : c9 < 64) :
    (pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9).toNat =
      c0 + 2^6 * c1 + 2^12 * c2 + 2^18 * c3 + 2^24 * c4 +
      2^30 * c5 + 2^36 * c6 + 2^42 * c7 + 2^48 * c8 + 2^54 * c9 := by
  have heq : pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 =
      BitVec.ofNat 64 (c0 + 2^6 * c1 + 2^12 * c2 + 2^18 * c3 + 2^24 * c4 +
        2^30 * c5 + 2^36 * c6 + 2^42 * c7 + 2^48 * c8 + 2^54 * c9) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [pack10x6_getLsbD _ _ _ _ _ _ _ _ _ _ i hi, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
    have hd : ∀ (a b k : Nat), a < 64 →
        (a + 64 * b).testBit k = if k < 6 then a.testBit k else b.testBit (k - 6) := by
      intro a b k ha
      simp only [Nat.testBit_eq_decide_div_mod_eq]
      by_cases hk : k < 6
      · simp only [hk, ↓reduceIte]
        have hpow : 64 = 2 ^ k * 2 ^ (6 - k) := by
          rw [← Nat.pow_add, show k + (6 - k) = 6 by omega]
        have hpow2 : 2 ^ (6 - k) = 2 * 2 ^ (6 - k - 1) := by
          have hs : 6 - k = (6 - k - 1) + 1 := by omega
          conv => lhs; rw [hs]
          rw [Nat.pow_succ']
        rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), hpow2, Nat.mul_assoc]
        have : (a / 2 ^ k + 2 * (2 ^ (6 - k - 1) * b)) % 2 = a / 2 ^ k % 2 := by omega
        rw [this]
      · simp only [hk, ↓reduceIte]
        have hpow : 2 ^ k = 64 * 2 ^ (k - 6) := by
          rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add, show 6 + (k - 6) = k by omega]
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
            Nat.div_eq_of_lt ha, Nat.zero_add]
    have hdGe : ∀ (a b k : Nat), a < 64 → ¬ (k < 6) → (a + 64 * b).testBit k = b.testBit (k - 6) := by
      intro a b k ha hge
      rw [hd a b k ha]; simp [hge]
    have hre : c0 + 2^6 * c1 + 2^12 * c2 + 2^18 * c3 + 2^24 * c4 +
        2^30 * c5 + 2^36 * c6 + 2^42 * c7 + 2^48 * c8 + 2^54 * c9 =
        c0 + 64 * (c1 + 64 * (c2 + 64 * (c3 + 64 * (c4 + 64 *
          (c5 + 64 * (c6 + 64 * (c7 + 64 * (c8 + 64 * c9)))))))) := by omega
    rw [hre]
    by_cases l0 : i < 6
    · rw [hd _ _ i h0]; simp [l0]
    by_cases l1 : i < 12
    · rw [hdGe _ _ i h0 l0, hd _ _ (i - 6) h1]; simp [l0, l1, show i - 6 < 6 by omega]
    by_cases l2 : i < 18
    · rw [hdGe _ _ i h0 l0, hdGe _ _ (i - 6) h1 (by omega), show i - 6 - 6 = i - 12 by omega,
          hd _ _ (i - 12) h2]; simp [l0, l1, l2, show i - 12 < 6 by omega]
    by_cases l3 : i < 24
    · rw [hdGe _ _ i h0 l0, hdGe _ _ (i - 6) h1 (by omega), show i - 6 - 6 = i - 12 by omega,
          hdGe _ _ (i - 12) h2 (by omega), show i - 12 - 6 = i - 18 by omega,
          hd _ _ (i - 18) h3]; simp [l0, l1, l2, l3, show i - 18 < 6 by omega]
    by_cases l4 : i < 30
    · rw [hdGe _ _ i h0 l0, hdGe _ _ (i - 6) h1 (by omega), show i - 6 - 6 = i - 12 by omega,
          hdGe _ _ (i - 12) h2 (by omega), show i - 12 - 6 = i - 18 by omega,
          hdGe _ _ (i - 18) h3 (by omega), show i - 18 - 6 = i - 24 by omega,
          hd _ _ (i - 24) h4]; simp [l0, l1, l2, l3, l4, show i - 24 < 6 by omega]
    by_cases l5 : i < 36
    · rw [hdGe _ _ i h0 l0, hdGe _ _ (i - 6) h1 (by omega), show i - 6 - 6 = i - 12 by omega,
          hdGe _ _ (i - 12) h2 (by omega), show i - 12 - 6 = i - 18 by omega,
          hdGe _ _ (i - 18) h3 (by omega), show i - 18 - 6 = i - 24 by omega,
          hdGe _ _ (i - 24) h4 (by omega), show i - 24 - 6 = i - 30 by omega,
          hd _ _ (i - 30) h5]; simp [l0, l1, l2, l3, l4, l5, show i - 30 < 6 by omega]
    by_cases l6 : i < 42
    · rw [hdGe _ _ i h0 l0, hdGe _ _ (i - 6) h1 (by omega), show i - 6 - 6 = i - 12 by omega,
          hdGe _ _ (i - 12) h2 (by omega), show i - 12 - 6 = i - 18 by omega,
          hdGe _ _ (i - 18) h3 (by omega), show i - 18 - 6 = i - 24 by omega,
          hdGe _ _ (i - 24) h4 (by omega), show i - 24 - 6 = i - 30 by omega,
          hdGe _ _ (i - 30) h5 (by omega), show i - 30 - 6 = i - 36 by omega,
          hd _ _ (i - 36) h6]; simp [l0, l1, l2, l3, l4, l5, l6, show i - 36 < 6 by omega]
    by_cases l7 : i < 48
    · rw [hdGe _ _ i h0 l0, hdGe _ _ (i - 6) h1 (by omega), show i - 6 - 6 = i - 12 by omega,
          hdGe _ _ (i - 12) h2 (by omega), show i - 12 - 6 = i - 18 by omega,
          hdGe _ _ (i - 18) h3 (by omega), show i - 18 - 6 = i - 24 by omega,
          hdGe _ _ (i - 24) h4 (by omega), show i - 24 - 6 = i - 30 by omega,
          hdGe _ _ (i - 30) h5 (by omega), show i - 30 - 6 = i - 36 by omega,
          hdGe _ _ (i - 36) h6 (by omega), show i - 36 - 6 = i - 42 by omega,
          hd _ _ (i - 42) h7]; simp [l0, l1, l2, l3, l4, l5, l6, l7, show i - 42 < 6 by omega]
    by_cases l8 : i < 54
    · rw [hdGe _ _ i h0 l0, hdGe _ _ (i - 6) h1 (by omega), show i - 6 - 6 = i - 12 by omega,
          hdGe _ _ (i - 12) h2 (by omega), show i - 12 - 6 = i - 18 by omega,
          hdGe _ _ (i - 18) h3 (by omega), show i - 18 - 6 = i - 24 by omega,
          hdGe _ _ (i - 24) h4 (by omega), show i - 24 - 6 = i - 30 by omega,
          hdGe _ _ (i - 30) h5 (by omega), show i - 30 - 6 = i - 36 by omega,
          hdGe _ _ (i - 36) h6 (by omega), show i - 36 - 6 = i - 42 by omega,
          hdGe _ _ (i - 42) h7 (by omega), show i - 42 - 6 = i - 48 by omega,
          hd _ _ (i - 48) h8]; simp [l0, l1, l2, l3, l4, l5, l6, l7, l8, show i - 48 < 6 by omega]
    by_cases l9 : i < 60
    · rw [hdGe _ _ i h0 l0, hdGe _ _ (i - 6) h1 (by omega), show i - 6 - 6 = i - 12 by omega,
          hdGe _ _ (i - 12) h2 (by omega), show i - 12 - 6 = i - 18 by omega,
          hdGe _ _ (i - 18) h3 (by omega), show i - 18 - 6 = i - 24 by omega,
          hdGe _ _ (i - 24) h4 (by omega), show i - 24 - 6 = i - 30 by omega,
          hdGe _ _ (i - 30) h5 (by omega), show i - 30 - 6 = i - 36 by omega,
          hdGe _ _ (i - 36) h6 (by omega), show i - 36 - 6 = i - 42 by omega,
          hdGe _ _ (i - 42) h7 (by omega), show i - 42 - 6 = i - 48 by omega,
          hdGe _ _ (i - 48) h8 (by omega), show i - 48 - 6 = i - 54 by omega]
      simp [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9]
    · rw [hdGe _ _ i h0 l0, hdGe _ _ (i - 6) h1 (by omega), show i - 6 - 6 = i - 12 by omega,
          hdGe _ _ (i - 12) h2 (by omega), show i - 12 - 6 = i - 18 by omega,
          hdGe _ _ (i - 18) h3 (by omega), show i - 18 - 6 = i - 24 by omega,
          hdGe _ _ (i - 24) h4 (by omega), show i - 24 - 6 = i - 30 by omega,
          hdGe _ _ (i - 30) h5 (by omega), show i - 30 - 6 = i - 36 by omega,
          hdGe _ _ (i - 36) h6 (by omega), show i - 36 - 6 = i - 42 by omega,
          hdGe _ _ (i - 42) h7 (by omega), show i - 42 - 6 = i - 48 by omega,
          hdGe _ _ (i - 48) h8 (by omega), show i - 48 - 6 = i - 54 by omega]
      simp only [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, ↓reduceIte]
      have hgt : c9 < 2 ^ (i - 54) :=
        Nat.lt_of_lt_of_le (show c9 < 2 ^ 6 by omega) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      exact (Nat.testBit_lt_two_pow hgt).symm
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem pack5EvenNat_eq_pack10x6 (x0 x2 x4 x6 x8 : Nat)
    (h0 : x0 < 64) (h2 : x2 < 64) (h4 : x4 < 64) (h6 : x6 < 64) (h8 : x8 < 64) :
    BitVec.ofNat 64 (pack5EvenNat x0 x2 x4 x6 x8) = pack10x6 x0 0 x2 0 x4 0 x6 0 x8 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, pack10x6_toNat _ _ _ _ _ _ _ _ _ _ h0 (by decide) h2 (by decide)
        h4 (by decide) h6 (by decide) h8 (by decide), pack5EvenNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem swarEven_extract_even (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Nat)
    (h0 : c0 < 64) (_h1 : c1 < 64) (h2 : c2 < 64) (_h3 : c3 < 64) (h4 : c4 < 64)
    (_h5 : c5 < 64) (h6 : c6 < 64) (_h7 : c7 < 64) (h8 : c8 < 64) (_h9 : c9 < 64) :
    (pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 &&& evenMask60) =
      BitVec.ofNat 64 (pack5EvenNat c0 c2 c4 c6 c8) := by
  unfold evenMask60
  rw [pack10x6_and, nat_and_63_of_lt h0, nat_and_63_of_lt h2, nat_and_63_of_lt h4,
      nat_and_63_of_lt h6, nat_and_63_of_lt h8]
  simp only [Nat.and_zero]
  exact (pack5EvenNat_eq_pack10x6 c0 c2 c4 c6 c8 h0 h2 h4 h6 h8).symm

private theorem swarEven_extract_odd (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Nat)
    (h0 : c0 < 64) (h1 : c1 < 64) (h2 : c2 < 64) (h3 : c3 < 64) (h4 : c4 < 64)
    (h5 : c5 < 64) (h6 : c6 < 64) (h7 : c7 < 64) (h8 : c8 < 64) (h9 : c9 < 64) :
    (((pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) >>> 6) &&& evenMask60) =
      BitVec.ofNat 64 (pack5EvenNat c1 c3 c5 c7 c9) := by
  have hp := pack10x6_toNat c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hshift : (pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) >>> 6 =
      pack10x6 c1 c2 c3 c4 c5 c6 c7 c8 c9 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hp,
        pack10x6_toNat c1 c2 c3 c4 c5 c6 c7 c8 c9 0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide)]
    omega
  rw [hshift]
  exact swarEven_extract_even c1 c2 c3 c4 c5 c6 c7 c8 c9 0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by decide)

private theorem borrowGuard60_toNat :
    borrowGuard60.toNat = pack5EvenNat 64 64 64 64 64 := by
  decide

private theorem swarEven_sub_val (a0 a2 a4 a6 a8 b0 b2 b4 b6 b8 : Nat)
    (ha0 : a0 < 64) (ha2 : a2 < 64) (ha4 : a4 < 64) (ha6 : a6 < 64) (ha8 : a8 < 64)
    (hb0 : b0 < 64) (hb2 : b2 < 64) (hb4 : b4 < 64) (hb6 : b6 < 64) (hb8 : b8 < 64) :
    ((BitVec.ofNat 64 (pack5EvenNat b0 b2 b4 b6 b8) ||| borrowGuard60) -
      BitVec.ofNat 64 (pack5EvenNat a0 a2 a4 a6 a8)) =
    BitVec.ofNat 64 (pack5EvenNat (64 + b0 - a0) (64 + b2 - a2) (64 + b4 - a4)
      (64 + b6 - a6) (64 + b8 - a8)) := by
  have hbg : borrowGuard60 = pack10x6 0 1 0 1 0 1 0 1 0 1 := by decide
  have hor : (BitVec.ofNat 64 (pack5EvenNat b0 b2 b4 b6 b8) ||| borrowGuard60) =
      BitVec.ofNat 64 (pack5EvenNat (64 + b0) (64 + b2) (64 + b4) (64 + b6) (64 + b8)) := by
    rw [pack5EvenNat_eq_pack10x6 b0 b2 b4 b6 b8 hb0 hb2 hb4 hb6 hb8, hbg, pack10x6_or]
    simp only [Nat.or_zero, Nat.zero_or]
    apply BitVec.eq_of_toNat_eq
    rw [pack10x6_toNat _ _ _ _ _ _ _ _ _ _ hb0 (by decide) hb2 (by decide) hb4 (by decide)
          hb6 (by decide) hb8 (by decide), BitVec.toNat_ofNat, pack5EvenNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hor]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  unfold pack5EvenNat
  have h1 : (64 + b0) + 2 ^ 12 * (64 + b2) + 2 ^ 24 * (64 + b4) + 2 ^ 36 * (64 + b6) + 2 ^ 48 * (64 + b8) < 2 ^ 64 := by omega
  have h2 : a0 + 2 ^ 12 * a2 + 2 ^ 24 * a4 + 2 ^ 36 * a6 + 2 ^ 48 * a8 < 2 ^ 64 := by omega
  have h3 : (64 + b0 - a0) + 2 ^ 12 * (64 + b2 - a2) + 2 ^ 24 * (64 + b4 - a4) +
      2 ^ 36 * (64 + b6 - a6) + 2 ^ 48 * (64 + b8 - a8) < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
  omega

private theorem swarEven_guard_and (d0 d2 d4 d6 d8 : Nat)
    (h0 : d0 < 128) (h2 : d2 < 128) (h4 : d4 < 128) (h6 : d6 < 128) (h8 : d8 < 128) :
    (BitVec.ofNat 64 (pack5EvenNat d0 d2 d4 d6 d8) &&& borrowGuard60) =
      BitVec.ofNat 64 (pack5EvenNat
        (if 64 ≤ d0 then 64 else 0) (if 64 ≤ d2 then 64 else 0)
        (if 64 ≤ d4 then 64 else 0) (if 64 ≤ d6 then 64 else 0)
        (if 64 ≤ d8 then 64 else 0)) := by
  have hsplit : BitVec.ofNat 64 (pack5EvenNat d0 d2 d4 d6 d8) =
      pack10x6 (d0 % 64) (d0 / 64) (d2 % 64) (d2 / 64) (d4 % 64) (d4 / 64)
               (d6 % 64) (d6 / 64) (d8 % 64) (d8 / 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, pack10x6_toNat _ _ _ _ _ _ _ _ _ _
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega),
        pack5EvenNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hbg : borrowGuard60 = pack10x6 0 1 0 1 0 1 0 1 0 1 := by decide
  rw [hsplit, hbg, pack10x6_and]
  simp only [Nat.and_zero]
  have hd1 : ∀ d < 128, (d / 64 &&& 1) = if 64 ≤ d then 1 else 0 := by
    intro d hd; by_cases h : 64 ≤ d
    · have : d / 64 = 1 := by omega
      simp [h, this]
    · have : d / 64 = 0 := by omega
      simp [h, this]
  rw [hd1 d0 h0, hd1 d2 h2, hd1 d4 h4, hd1 d6 h6, hd1 d8 h8]
  apply BitVec.eq_of_toNat_eq
  rw [pack10x6_toNat _ _ _ _ _ _ _ _ _ _
        (by decide) (by split <;> decide) (by decide) (by split <;> decide) (by decide)
        (by split <;> decide) (by decide) (by split <;> decide) (by decide) (by split <;> decide),
      BitVec.toNat_ofNat, pack5EvenNat, Nat.mod_eq_of_lt (by split <;> split <;> split <;> split <;> split <;> omega)]
  split <;> split <;> split <;> split <;> split <;> omega

private theorem swarEvenLeq_iff (a0 a2 a4 a6 a8 b0 b2 b4 b6 b8 : Nat)
    (ha0 : a0 < 64) (ha2 : a2 < 64) (ha4 : a4 < 64) (ha6 : a6 < 64) (ha8 : a8 < 64)
    (hb0 : b0 < 64) (hb2 : b2 < 64) (hb4 : b4 < 64) (hb6 : b6 < 64) (hb8 : b8 < 64) :
    swarEvenLeq (BitVec.ofNat 64 (pack5EvenNat a0 a2 a4 a6 a8))
                (BitVec.ofNat 64 (pack5EvenNat b0 b2 b4 b6 b8)) = true ↔
      a0 ≤ b0 ∧ a2 ≤ b2 ∧ a4 ≤ b4 ∧ a6 ≤ b6 ∧ a8 ≤ b8 := by
  unfold swarEvenLeq
  rw [swarEven_sub_val a0 a2 a4 a6 a8 b0 b2 b4 b6 b8 ha0 ha2 ha4 ha6 ha8 hb0 hb2 hb4 hb6 hb8,
      swarEven_guard_and _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
      beq_iff_eq]
  constructor
  · intro heq
    have hnat := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, borrowGuard60_toNat, pack5EvenNat, pack5EvenNat] at hnat
    have hlt : (if 64 ≤ 64 + b0 - a0 then 64 else 0) +
        2 ^ 12 * (if 64 ≤ 64 + b2 - a2 then 64 else 0) +
        2 ^ 24 * (if 64 ≤ 64 + b4 - a4 then 64 else 0) +
        2 ^ 36 * (if 64 ≤ 64 + b6 - a6 then 64 else 0) +
        2 ^ 48 * (if 64 ≤ 64 + b8 - a8 then 64 else 0) < 2 ^ 64 := by
      split <;> split <;> split <;> split <;> split <;> omega
    rw [Nat.mod_eq_of_lt hlt] at hnat
    split at hnat <;> split at hnat <;> split at hnat <;> split at hnat <;> split at hnat <;> omega
  · rintro ⟨l0, l2, l4, l6, l8⟩
    have g0 : 64 ≤ 64 + b0 - a0 := by omega
    have g2 : 64 ≤ 64 + b2 - a2 := by omega
    have g4 : 64 ≤ 64 + b4 - a4 := by omega
    have g6 : 64 ≤ 64 + b6 - a6 := by omega
    have g8 : 64 ≤ 64 + b8 - a8 := by omega
    simp only [g0, g2, g4, g6, g8, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, borrowGuard60_toNat, Nat.mod_eq_of_lt (by unfold pack5EvenNat; omega)]

/-- Exact 10-lane soundness and completeness of `swar60Leq` on `pack10x6` words. -/
theorem swar60Leq_pack10x6_iff
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat)
    (ha0 : a0 < 64) (ha1 : a1 < 64) (ha2 : a2 < 64) (ha3 : a3 < 64) (ha4 : a4 < 64)
    (ha5 : a5 < 64) (ha6 : a6 < 64) (ha7 : a7 < 64) (ha8 : a8 < 64) (ha9 : a9 < 64)
    (hb0 : b0 < 64) (hb1 : b1 < 64) (hb2 : b2 < 64) (hb3 : b3 < 64) (hb4 : b4 < 64)
    (hb5 : b5 < 64) (hb6 : b6 < 64) (hb7 : b7 < 64) (hb8 : b8 < 64) (hb9 : b9 < 64) :
    swar60Leq (pack10x6 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)
              (pack10x6 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) = true ↔
      a0 ≤ b0 ∧ a1 ≤ b1 ∧ a2 ≤ b2 ∧ a3 ≤ b3 ∧ a4 ≤ b4 ∧
      a5 ≤ b5 ∧ a6 ≤ b6 ∧ a7 ≤ b7 ∧ a8 ≤ b8 ∧ a9 ≤ b9 := by
  unfold swar60Leq
  rw [swarEven_extract_even a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9,
      swarEven_extract_even b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9,
      swarEven_extract_odd a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9,
      swarEven_extract_odd b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9,
      Bool.and_eq_true,
      swarEvenLeq_iff a0 a2 a4 a6 a8 b0 b2 b4 b6 b8 ha0 ha2 ha4 ha6 ha8 hb0 hb2 hb4 hb6 hb8,
      swarEvenLeq_iff a1 a3 a5 a7 a9 b1 b3 b5 b7 b9 ha1 ha3 ha5 ha7 ha9 hb1 hb3 hb5 hb7 hb9]
  constructor
  · rintro ⟨⟨h0, h2, h4, h6, h8⟩, ⟨h1, h3, h5, h7, h9⟩⟩
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨⟨h0, h2, h4, h6, h8⟩, ⟨h1, h3, h5, h7, h9⟩⟩

private theorem termVal_mono {x k k' : Nat} (h : k ≤ k') : termVal x k ≤ termVal x k' := by
  unfold termVal; split <;> split <;> omega

private theorem termVal_zero (k : Nat) : termVal 0 k = k := by
  unfold termVal; split <;> omega

private theorem max_mono {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : max a c ≤ max b d :=
  Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _), Nat.le_trans h2 (Nat.le_max_right _ _)⟩

/-- At an assignment putting `M` above both constants on one parameter and `0` on the others, a
well-formed tuple evaluates to its constant or that parameter's term. -/
private theorem coord_le {M ca cb ka kb ra rb : Nat} (hM : ca < M ∧ cb < M) (hra : ra ≤ ca)
    (hrb : rb ≤ cb)
    (h : max ca (max (termVal M ka) ra) ≤ max cb (max (termVal M kb) rb)) : ka ≤ kb := by
  unfold termVal at h
  split at h <;> split at h <;> omega

/-- Coordinate-wise `≤` characterization of well-formed `ZTuple` evaluation inequality. -/
theorem zTuple_eval_le_iff {m : Nat} {a b : ZTuple} (hwa : a.WF m) (hwb : b.WF m) :
    (∀ τ, a.eval τ ≤ b.eval τ) ↔ a.cHat ≤ b.cHat ∧ a.k0 ≤ b.k0 ∧ a.k1 ≤ b.k1 ∧ a.k2 ≤ b.k2 := by
  obtain ⟨ak0, ak1, ak2, _, _, _⟩ := hwa
  obtain ⟨bk0, bk1, bk2, _, _, _⟩ := hwb
  constructor
  · intro hle
    have e0 : ∀ t : ZTuple, t.k0 ≤ t.cHat → t.k1 ≤ t.cHat → t.k2 ≤ t.cHat → t.eval (fun _ => 0) = t.cHat := by
      intro t h0 h1 h2
      simp only [ZTuple.eval, termVal_zero]; omega
    have hc : a.cHat ≤ b.cHat := by
      have h0 := hle (fun _ => 0)
      rwa [e0 a ak0 ak1 ak2, e0 b bk0 bk1 bk2] at h0
    have hM : a.cHat < a.cHat + b.cHat + 1 ∧ b.cHat < a.cHat + b.cHat + 1 := by omega
    refine ⟨hc, ?_, ?_, ?_⟩
    · have h := hle (fun p => if p = 0 then a.cHat + b.cHat + 1 else 0)
      simp only [ZTuple.eval, ↓reduceIte, show ¬(1 = 0) by decide, show ¬(2 = 0) by decide,
        termVal_zero] at h
      exact coord_le hM (Nat.max_le.mpr ⟨ak1, ak2⟩) (Nat.max_le.mpr ⟨bk1, bk2⟩) h
    · have h := hle (fun p => if p = 1 then a.cHat + b.cHat + 1 else 0)
      simp only [ZTuple.eval, ↓reduceIte, show ¬(0 = 1) by decide, show ¬(2 = 1) by decide,
        termVal_zero] at h
      refine coord_le hM (Nat.max_le.mpr ⟨ak0, ak2⟩) (Nat.max_le.mpr ⟨bk0, bk2⟩) ?_
      omega
    · have h := hle (fun p => if p = 2 then a.cHat + b.cHat + 1 else 0)
      simp only [ZTuple.eval, ↓reduceIte, show ¬(0 = 2) by decide, show ¬(1 = 2) by decide,
        termVal_zero] at h
      refine coord_le hM (Nat.max_le.mpr ⟨ak0, ak1⟩) (Nat.max_le.mpr ⟨bk0, bk1⟩) ?_
      omega
  · rintro ⟨hc, h0, h1, h2⟩ τ
    exact max_mono hc (max_mono (termVal_mono h0) (max_mono (termVal_mono h1) (termVal_mono h2)))

/-- **2-Word 128-Bit SWAR Polymorphic Universe Inequality (`level_leq_iff_swar128Leq`):**
For all universe levels `l₁, l₂` over `k ≤ 3` parameters (`paramsIn [0, 1, 2]`) with offset `< 64`,
`Level.leq l₁ l₂ = true` holds **if and only if** `swar128Leq (swar128OfLevel l₁) (swar128OfLevel l₂) = true`. -/
theorem level_leq_iff_swar128Leq {l₁ l₂ : Level}
    (hp₁ : l₁.paramsIn [0, 1, 2] = true)
    (hp₂ : l₂.paramsIn [0, 1, 2] = true)
    (hb₁ : l₁.eval (fun _ => 1) < 64)
    (hb₂ : l₂.eval (fun _ => 1) < 64) :
    Level.leq l₁ l₂ = true ↔ swar128Leq (swar128OfLevel l₁) (swar128OfLevel l₂) = true := by
  rw [Level.leq_iff, swar128OfLevel_eq_pack l₁ hp₁ hb₁, swar128OfLevel_eq_pack l₂ hp₂ hb₂]
  have b1 : ∀ m, (zTuple m l₁).cHat < 64 ∧ (zTuple m l₁).k0 < 64 ∧ (zTuple m l₁).k1 < 64 ∧ (zTuple m l₁).k2 < 64 := by
    intro m
    have hc := Nat.lt_of_le_of_lt (zTuple_cHat_le_eval_one m l₁ hp₁) hb₁
    obtain ⟨k0, k1, k2, _, _, _⟩ := zTuple_wf m l₁
    exact ⟨hc, by omega, by omega, by omega⟩
  have b2 : ∀ m, (zTuple m l₂).cHat < 64 ∧ (zTuple m l₂).k0 < 64 ∧ (zTuple m l₂).k1 < 64 ∧ (zTuple m l₂).k2 < 64 := by
    intro m
    have hc := Nat.lt_of_le_of_lt (zTuple_cHat_le_eval_one m l₂ hp₂) hb₂
    obtain ⟨k0, k1, k2, _, _, _⟩ := zTuple_wf m l₂
    exact ⟨hc, by omega, by omega, by omega⟩
  unfold swar128Leq packZTuples128
  rw [Bool.and_eq_true,
      swar60Leq_pack10x6_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (b1 7).1 (b1 6).1 (b1 6).2.1 (b1 5).1 (b1 5).2.2.1 (b1 3).1 (b1 3).2.2.2 (b1 4).1 (b1 4).2.1 (b1 4).2.2.1
        (b2 7).1 (b2 6).1 (b2 6).2.1 (b2 5).1 (b2 5).2.2.1 (b2 3).1 (b2 3).2.2.2 (b2 4).1 (b2 4).2.1 (b2 4).2.2.1,
      swar60Leq_pack10x6_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (b1 2).1 (b1 2).2.1 (b1 2).2.2.2 (b1 1).1 (b1 1).2.2.1 (b1 1).2.2.2 (b1 0).1 (b1 0).2.1 (b1 0).2.2.1 (b1 0).2.2.2
        (b2 2).1 (b2 2).2.1 (b2 2).2.2.2 (b2 1).1 (b2 1).2.2.1 (b2 1).2.2.2 (b2 0).1 (b2 0).2.1 (b2 0).2.2.1 (b2 0).2.2.2]
  have hcoord : ∀ m, (∀ τ, (zTuple m l₁).eval τ ≤ (zTuple m l₂).eval τ) ↔
      (zTuple m l₁).cHat ≤ (zTuple m l₂).cHat ∧ (zTuple m l₁).k0 ≤ (zTuple m l₂).k0 ∧
      (zTuple m l₁).k1 ≤ (zTuple m l₂).k1 ∧ (zTuple m l₁).k2 ≤ (zTuple m l₂).k2 :=
    fun m => zTuple_eval_le_iff (zTuple_wf m l₁) (zTuple_wf m l₂)
  constructor
  · intro hle
    have hm : ∀ m, (zTuple m l₁).cHat ≤ (zTuple m l₂).cHat ∧ (zTuple m l₁).k0 ≤ (zTuple m l₂).k0 ∧
        (zTuple m l₁).k1 ≤ (zTuple m l₂).k1 ∧ (zTuple m l₁).k2 ≤ (zTuple m l₂).k2 := by
      intro m
      rw [← hcoord m]
      intro τ
      rw [← zTuple_eval_eq m τ l₁ hp₁, ← zTuple_eval_eq m τ l₂ hp₂]
      exact hle (sigMask m τ)
    exact ⟨⟨(hm 7).1, (hm 6).1, (hm 6).2.1, (hm 5).1, (hm 5).2.2.1,
            (hm 3).1, (hm 3).2.2.2, (hm 4).1, (hm 4).2.1, (hm 4).2.2.1⟩,
           ⟨(hm 2).1, (hm 2).2.1, (hm 2).2.2.2, (hm 1).1, (hm 1).2.2.1,
            (hm 1).2.2.2, (hm 0).1, (hm 0).2.1, (hm 0).2.2.1, (hm 0).2.2.2⟩⟩
  · rintro ⟨⟨c7, c6, k60, c5, k51, c3, k32, c4, k40, k41⟩,
            ⟨c2, k20, k22, c1, k11, k12, c0, k00, k01, k02⟩⟩ σ
    let m := maskOfAssign3 σ
    have hcongr1 : l₁.eval σ = l₁.eval (sigMask m (fun q => σ q - 1)) := by
      apply Level.eval_congr
      intro p hp
      have hp3 : p = 0 ∨ p = 1 ∨ p = 2 := by
        have hmem := List.all_eq_true.1 hp₁ p hp; simp at hmem; exact hmem
      exact (sigMask_reconstruct3 σ hp3).symm
    have hcongr2 : l₂.eval σ = l₂.eval (sigMask m (fun q => σ q - 1)) := by
      apply Level.eval_congr
      intro p hp
      have hp3 : p = 0 ∨ p = 1 ∨ p = 2 := by
        have hmem := List.all_eq_true.1 hp₂ p hp; simp at hmem; exact hmem
      exact (sigMask_reconstruct3 σ hp3).symm
    rw [hcongr1, hcongr2, zTuple_eval_eq m _ l₁ hp₁, zTuple_eval_eq m _ l₂ hp₂]
    have hmlt : m < 8 := maskOfAssign3_lt σ
    rcases hm : m with _ | _ | _ | _ | _ | _ | _ | _ | k
    · exact (hcoord 0).2 ⟨c0, k00, k01, k02⟩ _
    · have z1 := (zTuple_wf 1 l₁).2.2.2.1 (by decide)
      exact (hcoord 1).2 ⟨c1, by omega, k11, k12⟩ _
    · have z2 := (zTuple_wf 2 l₁).2.2.2.2.1 (by decide)
      exact (hcoord 2).2 ⟨c2, k20, by omega, k22⟩ _
    · have z3a := (zTuple_wf 3 l₁).2.2.2.1 (by decide)
      have z3b := (zTuple_wf 3 l₁).2.2.2.2.1 (by decide)
      exact (hcoord 3).2 ⟨c3, by omega, by omega, k32⟩ _
    · have z4 := (zTuple_wf 4 l₁).2.2.2.2.2 (by decide)
      exact (hcoord 4).2 ⟨c4, k40, k41, by omega⟩ _
    · have z5a := (zTuple_wf 5 l₁).2.2.2.1 (by decide)
      have z5b := (zTuple_wf 5 l₁).2.2.2.2.2 (by decide)
      exact (hcoord 5).2 ⟨c5, by omega, k51, by omega⟩ _
    · have z6a := (zTuple_wf 6 l₁).2.2.2.2.1 (by decide)
      have z6b := (zTuple_wf 6 l₁).2.2.2.2.2 (by decide)
      exact (hcoord 6).2 ⟨c6, k60, by omega, by omega⟩ _
    · have z7a := (zTuple_wf 7 l₁).2.2.2.1 (by decide)
      have z7b := (zTuple_wf 7 l₁).2.2.2.2.1 (by decide)
      have z7c := (zTuple_wf 7 l₁).2.2.2.2.2 (by decide)
      exact (hcoord 7).2 ⟨c7, by omega, by omega, by omega⟩ _
    · omega

/-- Exact 2-op SWAR `Level.isZero` equivalence. -/
theorem level_isZero_iff_swar128IsZero {l : Level}
    (hp : l.paramsIn [0, 1, 2] = true) (hb : l.eval (fun _ => 1) < 64) :
    Level.isZero l = true ↔ swar128IsZero (swar128OfLevel l) = true := by
  unfold Level.isZero swar128IsZero
  rw [level_equiv_iff_swar128_eq hp rfl hb (by decide)]
  change swar128OfLevel l = (0#64, 0#64) ↔ ((swar128OfLevel l).1 ||| (swar128OfLevel l).2 == 0#64) = true
  rw [beq_iff_eq]
  rcases swar128OfLevel l with ⟨lo, hi⟩
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩; rfl
  · intro h
    refine ⟨BitVec.eq_of_getLsbD_eq fun i _ => ?_, BitVec.eq_of_getLsbD_eq fun i _ => ?_⟩
    · have hi' := congrArg (·.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi'
      simpa using hi'.1
    · have hi' := congrArg (·.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi'
      simpa using hi'.2

/-- Exact 1-op SWAR `Level.isNeverZero` equivalence (`(nfLo &&& 0x3F#64) != 0#64`). -/
theorem level_isNeverZero_iff_swar128IsNeverZero {l : Level}
    (hp : l.paramsIn [0, 1, 2] = true) (hb : l.eval (fun _ => 1) < 64) :
    Level.isNeverZero l = true ↔ swar128IsNeverZero (swar128OfLevel l) = true := by
  have hev0 : l.eval (fun _ => 0) = (zTuple 7 l).cHat := by
    have hcongr : l.eval (fun _ => 0) = l.eval (sigMask 7 (fun _ => 0)) := by
      apply Level.eval_congr
      intro p hp'
      have hp3 : p = 0 ∨ p = 1 ∨ p = 2 := by
        have hmem := List.all_eq_true.1 hp p hp'; simp at hmem; exact hmem
      rcases hp3 with rfl | rfl | rfl <;> rfl
    rw [hcongr, zTuple_eval_eq 7 (fun _ => 0) l hp]
    obtain ⟨k0, k1, k2, _, _, _⟩ := zTuple_wf 7 l
    simp only [ZTuple.eval, termVal]
    split <;> split <;> split <;> omega
  have hlane0 : ((swar128OfLevel l).1 &&& 0x3F#64).toNat = (zTuple 7 l).cHat := by
    rw [swar128OfLevel_eq_pack l hp hb]
    have b := fun m =>
      let hc := Nat.lt_of_le_of_lt (zTuple_cHat_le_eval_one m l hp) hb
      let ⟨k0, k1, k2, _, _, _⟩ := zTuple_wf m l
      (⟨hc, by omega, by omega, by omega⟩ :
        (zTuple m l).cHat < 64 ∧ (zTuple m l).k0 < 64 ∧ (zTuple m l).k1 < 64 ∧ (zTuple m l).k2 < 64)
    have hex := (pack10x6_extract
      (zTuple 7 l).cHat (zTuple 6 l).cHat (zTuple 6 l).k0 (zTuple 5 l).cHat (zTuple 5 l).k1
      (zTuple 3 l).cHat (zTuple 3 l).k2 (zTuple 4 l).cHat (zTuple 4 l).k0 (zTuple 4 l).k1
      (b 7).1 (b 6).1 (b 6).2.1 (b 5).1 (b 5).2.2.1
      (b 3).1 (b 3).2.2.2 (b 4).1 (b 4).2.1 (b 4).2.2.1).1
    simpa [packZTuples128, lane6, extractField64, bitMask64] using hex
  unfold Level.isNeverZero swar128IsNeverZero
  rw [hev0, decide_eq_true_eq, bne_iff_ne]
  constructor
  · intro hge hz
    have h0 := congrArg BitVec.toNat hz
    rw [hlane0] at h0; simp at h0; omega
  · intro hne
    have h0 : ((swar128OfLevel l).1 &&& 0x3F#64).toNat ≠ 0 := by
      intro hz; exact hne (BitVec.eq_of_toNat_eq hz)
    rw [hlane0] at h0; omega

private theorem swarEvenMax_eq (a0 a2 a4 a6 a8 b0 b2 b4 b6 b8 : Nat)
    (ha0 : a0 < 64) (ha2 : a2 < 64) (ha4 : a4 < 64) (ha6 : a6 < 64) (ha8 : a8 < 64)
    (hb0 : b0 < 64) (hb2 : b2 < 64) (hb4 : b4 < 64) (hb6 : b6 < 64) (hb8 : b8 < 64) :
    swarEvenMax (BitVec.ofNat 64 (pack5EvenNat a0 a2 a4 a6 a8))
                (BitVec.ofNat 64 (pack5EvenNat b0 b2 b4 b6 b8)) =
      BitVec.ofNat 64 (pack5EvenNat (Max.max a0 b0) (Max.max a2 b2)
        (Max.max a4 b4) (Max.max a6 b6) (Max.max a8 b8)) := by
  unfold swarEvenMax
  rw [swarEven_sub_val a0 a2 a4 a6 a8 b0 b2 b4 b6 b8 ha0 ha2 ha4 ha6 ha8 hb0 hb2 hb4 hb6 hb8,
      swarEven_guard_and _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  have hm : ∀ (p0 p2 p4 p6 p8 : Bool),
      let g := BitVec.ofNat 64 (pack5EvenNat
        (if p0 then 64 else 0) (if p2 then 64 else 0) (if p4 then 64 else 0)
        (if p6 then 64 else 0) (if p8 then 64 else 0))
      g - (g >>> 6) =
        pack10x6 (if p0 then 63 else 0) 0 (if p2 then 63 else 0) 0 (if p4 then 63 else 0) 0
                 (if p6 then 63 else 0) 0 (if p8 then 63 else 0) 0 := by
    intro p0 p2 p4 p6 p8
    cases p0 <;> cases p2 <;> cases p4 <;> cases p6 <;> cases p8 <;> decide
  have hcm : ∀ (p0 p2 p4 p6 p8 : Bool),
      evenMask60 ^^^
        pack10x6 (if p0 then 63 else 0) 0 (if p2 then 63 else 0) 0 (if p4 then 63 else 0) 0
                 (if p6 then 63 else 0) 0 (if p8 then 63 else 0) 0 =
        pack10x6 (if p0 then 0 else 63) 0 (if p2 then 0 else 63) 0 (if p4 then 0 else 63) 0
                 (if p6 then 0 else 63) 0 (if p8 then 0 else 63) 0 := by
    intro p0 p2 p4 p6 p8
    cases p0 <;> cases p2 <;> cases p4 <;> cases p6 <;> cases p8 <;> decide
  have hm' := hm (decide (64 ≤ 64 + b0 - a0)) (decide (64 ≤ 64 + b2 - a2))
    (decide (64 ≤ 64 + b4 - a4)) (decide (64 ≤ 64 + b6 - a6)) (decide (64 ≤ 64 + b8 - a8))
  have hcm' := hcm (decide (64 ≤ 64 + b0 - a0)) (decide (64 ≤ 64 + b2 - a2))
    (decide (64 ≤ 64 + b4 - a4)) (decide (64 ≤ 64 + b6 - a6)) (decide (64 ≤ 64 + b8 - a8))
  dsimp only at hm' hcm' ⊢
  simp only [decide_eq_true_eq] at hm' hcm'
  rw [hm', hcm',
      pack5EvenNat_eq_pack10x6 b0 b2 b4 b6 b8 hb0 hb2 hb4 hb6 hb8,
      pack5EvenNat_eq_pack10x6 a0 a2 a4 a6 a8 ha0 ha2 ha4 ha6 ha8,
      pack10x6_and, pack10x6_and, pack10x6_or,
      pack5EvenNat_eq_pack10x6 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  have hsel : ∀ x y : Nat, x < 64 → y < 64 →
      ((y &&& (if 64 ≤ 64 + y - x then 63 else 0)) ||| (x &&& (if 64 ≤ 64 + y - x then 0 else 63))) =
        Max.max x y := by
    intro x y hx hy
    by_cases h : 64 ≤ 64 + y - x
    · simp only [h, ↓reduceIte, Nat.and_zero, Nat.or_zero, nat_and_63_of_lt hy]; omega
    · simp only [h, ↓reduceIte, Nat.and_zero, Nat.zero_or, nat_and_63_of_lt hx]; omega
  simp only [Nat.and_zero, Nat.or_zero]
  rw [hsel a0 b0 ha0 hb0, hsel a2 b2 ha2 hb2, hsel a4 b4 ha4 hb4,
      hsel a6 b6 ha6 hb6, hsel a8 b8 ha8 hb8]

/-- Bit-exactness of `swar60Max` on all 10 6-bit lanes. -/
theorem swar60Max_pack10x6
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat)
    (ha0 : a0 < 64) (ha1 : a1 < 64) (ha2 : a2 < 64) (ha3 : a3 < 64) (ha4 : a4 < 64)
    (ha5 : a5 < 64) (ha6 : a6 < 64) (ha7 : a7 < 64) (ha8 : a8 < 64) (ha9 : a9 < 64)
    (hb0 : b0 < 64) (hb1 : b1 < 64) (hb2 : b2 < 64) (hb3 : b3 < 64) (hb4 : b4 < 64)
    (hb5 : b5 < 64) (hb6 : b6 < 64) (hb7 : b7 < 64) (hb8 : b8 < 64) (hb9 : b9 < 64) :
    swar60Max (pack10x6 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)
              (pack10x6 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) =
      pack10x6 (Max.max a0 b0) (Max.max a1 b1) (Max.max a2 b2) (Max.max a3 b3) (Max.max a4 b4)
               (Max.max a5 b5) (Max.max a6 b6) (Max.max a7 b7) (Max.max a8 b8) (Max.max a9 b9) := by
  unfold swar60Max
  rw [swarEven_extract_even a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9,
      swarEven_extract_even b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9,
      swarEven_extract_odd a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9,
      swarEven_extract_odd b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9,
      swarEvenMax_eq a0 a2 a4 a6 a8 b0 b2 b4 b6 b8 ha0 ha2 ha4 ha6 ha8 hb0 hb2 hb4 hb6 hb8,
      swarEvenMax_eq a1 a3 a5 a7 a9 b1 b3 b5 b7 b9 ha1 ha3 ha5 ha7 ha9 hb1 hb3 hb5 hb7 hb9]
  have hsh : ∀ (o1 o3 o5 o7 o9 : Nat), o1 < 64 → o3 < 64 → o5 < 64 → o7 < 64 → o9 < 64 →
      (BitVec.ofNat 64 (pack5EvenNat o1 o3 o5 o7 o9) <<< 6) = pack10x6 0 o1 0 o3 0 o5 0 o7 0 o9 := by
    intro o1 o3 o5 o7 o9 ho1 ho3 ho5 ho7 ho9
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        pack10x6_toNat _ _ _ _ _ _ _ _ _ _ (by decide) ho1 (by decide) ho3 (by decide) ho5
          (by decide) ho7 (by decide) ho9, pack5EvenNat, Nat.mod_eq_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  dsimp only
  rw [pack5EvenNat_eq_pack10x6 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
      hsh _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega), pack10x6_or]
  simp only [Nat.or_zero, Nat.zero_or]

/-- **Bit-exactness of `swar128MaxBitwise` (`R_17` `Max`):**
Matches `swar128OfLevel (.max l₁ l₂)` bit-for-bit on all 20 6-bit SWAR lanes. -/
theorem swar128MaxBitwise_eq_swar128Max {l₁ l₂ : Level}
    (hp₁ : l₁.paramsIn [0, 1, 2] = true)
    (hp₂ : l₂.paramsIn [0, 1, 2] = true)
    (hb₁ : l₁.eval (fun _ => 1) < 64)
    (hb₂ : l₂.eval (fun _ => 1) < 64) :
    swar128MaxBitwise (swar128OfLevel l₁) (swar128OfLevel l₂) = swar128OfLevel (.max l₁ l₂) := by
  have hpM : (Level.max l₁ l₂).paramsIn [0, 1, 2] = true := by
    simp only [Level.paramsIn, Level.params, List.all_append, Bool.and_eq_true] at hp₁ hp₂ ⊢
    exact ⟨hp₁, hp₂⟩
  have hbM : (Level.max l₁ l₂).eval (fun _ => 1) < 64 := by
    simp only [Level.eval]; omega
  rw [swar128OfLevel_eq_pack l₁ hp₁ hb₁, swar128OfLevel_eq_pack l₂ hp₂ hb₂,
      swar128OfLevel_eq_pack (.max l₁ l₂) hpM hbM]
  have b1 : ∀ m, (zTuple m l₁).cHat < 64 ∧ (zTuple m l₁).k0 < 64 ∧ (zTuple m l₁).k1 < 64 ∧ (zTuple m l₁).k2 < 64 := by
    intro m
    have hc := Nat.lt_of_le_of_lt (zTuple_cHat_le_eval_one m l₁ hp₁) hb₁
    obtain ⟨k0, k1, k2, _, _, _⟩ := zTuple_wf m l₁
    exact ⟨hc, by omega, by omega, by omega⟩
  have b2 : ∀ m, (zTuple m l₂).cHat < 64 ∧ (zTuple m l₂).k0 < 64 ∧ (zTuple m l₂).k1 < 64 ∧ (zTuple m l₂).k2 < 64 := by
    intro m
    have hc := Nat.lt_of_le_of_lt (zTuple_cHat_le_eval_one m l₂ hp₂) hb₂
    obtain ⟨k0, k1, k2, _, _, _⟩ := zTuple_wf m l₂
    exact ⟨hc, by omega, by omega, by omega⟩
  unfold swar128MaxBitwise packZTuples128
  apply Prod.ext
  · exact swar60Max_pack10x6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (b1 7).1 (b1 6).1 (b1 6).2.1 (b1 5).1 (b1 5).2.2.1 (b1 3).1 (b1 3).2.2.2 (b1 4).1 (b1 4).2.1 (b1 4).2.2.1
      (b2 7).1 (b2 6).1 (b2 6).2.1 (b2 5).1 (b2 5).2.2.1 (b2 3).1 (b2 3).2.2.2 (b2 4).1 (b2 4).2.1 (b2 4).2.2.1
  · exact swar60Max_pack10x6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (b1 2).1 (b1 2).2.1 (b1 2).2.2.2 (b1 1).1 (b1 1).2.2.1 (b1 1).2.2.2 (b1 0).1 (b1 0).2.1 (b1 0).2.2.1 (b1 0).2.2.2
      (b2 2).1 (b2 2).2.1 (b2 2).2.2.2 (b2 1).1 (b2 1).2.2.1 (b2 1).2.2.2 (b2 0).1 (b2 0).2.1 (b2 0).2.2.1 (b2 0).2.2.2

private theorem swarEvenNzInc_eq (x0 x2 x4 x6 x8 : Nat)
    (h0 : x0 < 64) (h2 : x2 < 64) (h4 : x4 < 64) (h6 : x6 < 64) (h8 : x8 < 64) :
    swarEvenNzInc (BitVec.ofNat 64 (pack5EvenNat x0 x2 x4 x6 x8)) =
      BitVec.ofNat 64 (pack5EvenNat
        (if x0 = 0 then 0 else 1) (if x2 = 0 then 0 else 1)
        (if x4 = 0 then 0 else 1) (if x6 = 0 then 0 else 1)
        (if x8 = 0 then 0 else 1)) := by
  unfold swarEvenNzInc
  have hem : evenMask60.toNat = pack5EvenNat 63 63 63 63 63 := by decide
  have hadd : BitVec.ofNat 64 (pack5EvenNat x0 x2 x4 x6 x8) + evenMask60 =
      BitVec.ofNat 64 (pack5EvenNat (x0 + 63) (x2 + 63) (x4 + 63) (x6 + 63) (x8 + 63)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hem, BitVec.toNat_ofNat]
    unfold pack5EvenNat
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hadd, swarEven_guard_and _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  have hcond : ∀ x < 64, (if 64 ≤ x + 63 then 64 else 0) = if x = 0 then 0 else 64 := by
    intro x hx; by_cases h : x = 0 <;> simp [h] <;> omega
  rw [hcond x0 h0, hcond x2 h2, hcond x4 h4, hcond x6 h6, hcond x8 h8]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  unfold pack5EvenNat
  have h1 : (if x0 = 0 then 0 else 64) + 2 ^ 12 * (if x2 = 0 then 0 else 64) +
      2 ^ 24 * (if x4 = 0 then 0 else 64) + 2 ^ 36 * (if x6 = 0 then 0 else 64) +
      2 ^ 48 * (if x8 = 0 then 0 else 64) < 2 ^ 64 := by
    split <;> split <;> split <;> split <;> split <;> omega
  have h2 : (if x0 = 0 then 0 else 1) + 2 ^ 12 * (if x2 = 0 then 0 else 1) +
      2 ^ 24 * (if x4 = 0 then 0 else 1) + 2 ^ 36 * (if x6 = 0 then 0 else 1) +
      2 ^ 48 * (if x8 = 0 then 0 else 1) < 2 ^ 64 := by
    split <;> split <;> split <;> split <;> split <;> omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  split <;> split <;> split <;> split <;> split <;> omega

private theorem pack10x6_add (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat)
    (h0 : a0 + b0 < 64) (h1 : a1 + b1 < 64) (h2 : a2 + b2 < 64) (h3 : a3 + b3 < 64)
    (h4 : a4 + b4 < 64) (h5 : a5 + b5 < 64) (h6 : a6 + b6 < 64) (h7 : a7 + b7 < 64)
    (h8 : a8 + b8 < 64) (h9 : a9 + b9 < 64) :
    pack10x6 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 + pack10x6 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 =
      pack10x6 (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4)
               (a5 + b5) (a6 + b6) (a7 + b7) (a8 + b8) (a9 + b9) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,
      pack10x6_toNat _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega),
      pack10x6_toNat _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega),
      pack10x6_toNat _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9,
      Nat.mod_eq_of_lt (by omega)]
  omega

private theorem swar60Succ_pack10x6
    (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9
     a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat)
    (hu0 : u0 ≤ 1) (hu1 : u1 ≤ 1) (hu2 : u2 ≤ 1) (hu3 : u3 ≤ 1) (hu4 : u4 ≤ 1)
    (hu5 : u5 ≤ 1) (hu6 : u6 ≤ 1) (hu7 : u7 ≤ 1) (hu8 : u8 ≤ 1) (hu9 : u9 ≤ 1)
    (hm0 : m0 = 0 ∨ m0 = 63) (hm1 : m1 = 0 ∨ m1 = 63) (hm2 : m2 = 0 ∨ m2 = 63)
    (hm3 : m3 = 0 ∨ m3 = 63) (hm4 : m4 = 0 ∨ m4 = 63) (hm5 : m5 = 0 ∨ m5 = 63)
    (hm6 : m6 = 0 ∨ m6 = 63) (hm7 : m7 = 0 ∨ m7 = 63) (hm8 : m8 = 0 ∨ m8 = 63)
    (hm9 : m9 = 0 ∨ m9 = 63)
    (hd0 : u0 = 0 ∨ m0 = 0) (hd1 : u1 = 0 ∨ m1 = 0) (hd2 : u2 = 0 ∨ m2 = 0)
    (hd3 : u3 = 0 ∨ m3 = 0) (hd4 : u4 = 0 ∨ m4 = 0) (hd5 : u5 = 0 ∨ m5 = 0)
    (hd6 : u6 = 0 ∨ m6 = 0) (hd7 : u7 = 0 ∨ m7 = 0) (hd8 : u8 = 0 ∨ m8 = 0)
    (hd9 : u9 = 0 ∨ m9 = 0)
    (ha0 : a0 < 63) (ha1 : a1 < 63) (ha2 : a2 < 63) (ha3 : a3 < 63) (ha4 : a4 < 63)
    (ha5 : a5 < 63) (ha6 : a6 < 63) (ha7 : a7 < 63) (ha8 : a8 < 63) (ha9 : a9 < 63) :
    swar60Succ (pack10x6 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9)
               (pack10x6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9)
               (pack10x6 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) =
      pack10x6
        (a0 + u0 + if a0 &&& m0 = 0 then 0 else 1) (a1 + u1 + if a1 &&& m1 = 0 then 0 else 1)
        (a2 + u2 + if a2 &&& m2 = 0 then 0 else 1) (a3 + u3 + if a3 &&& m3 = 0 then 0 else 1)
        (a4 + u4 + if a4 &&& m4 = 0 then 0 else 1) (a5 + u5 + if a5 &&& m5 = 0 then 0 else 1)
        (a6 + u6 + if a6 &&& m6 = 0 then 0 else 1) (a7 + u7 + if a7 &&& m7 = 0 then 0 else 1)
        (a8 + u8 + if a8 &&& m8 = 0 then 0 else 1) (a9 + u9 + if a9 &&& m9 = 0 then 0 else 1) := by
  have ham : ∀ a m : Nat, a < 63 → (m = 0 ∨ m = 63) → a &&& m < 64 := by
    intro a m ha hm
    rcases hm with rfl | rfl
    · simp
    · rw [nat_and_63_of_lt (by omega)]; omega
  have hsh : ∀ (o1 o3 o5 o7 o9 : Nat), o1 < 64 → o3 < 64 → o5 < 64 → o7 < 64 → o9 < 64 →
      (BitVec.ofNat 64 (pack5EvenNat o1 o3 o5 o7 o9) <<< 6) = pack10x6 0 o1 0 o3 0 o5 0 o7 0 o9 := by
    intro o1 o3 o5 o7 o9 ho1 ho3 ho5 ho7 ho9
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        pack10x6_toNat _ _ _ _ _ _ _ _ _ _ (by decide) ho1 (by decide) ho3 (by decide) ho5
          (by decide) ho7 (by decide) ho9, pack5EvenNat, Nat.mod_eq_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  have hbound : ∀ a u m : Nat, a < 63 → u ≤ 1 → (u = 0 ∨ m = 0) →
      (a + u) + (if a &&& m = 0 then 0 else 1) < 64 := by
    intro a u m ha hu hd
    rcases hd with rfl | rfl
    · split <;> omega
    · simp only [Nat.and_zero, ↓reduceIte]; omega
  unfold swar60Succ
  dsimp only
  rw [pack10x6_and,
      swarEven_extract_even _ _ _ _ _ _ _ _ _ _ (ham _ _ ha0 hm0) (ham _ _ ha1 hm1) (ham _ _ ha2 hm2)
        (ham _ _ ha3 hm3) (ham _ _ ha4 hm4) (ham _ _ ha5 hm5) (ham _ _ ha6 hm6) (ham _ _ ha7 hm7)
        (ham _ _ ha8 hm8) (ham _ _ ha9 hm9),
      swarEven_extract_odd _ _ _ _ _ _ _ _ _ _ (ham _ _ ha0 hm0) (ham _ _ ha1 hm1) (ham _ _ ha2 hm2)
        (ham _ _ ha3 hm3) (ham _ _ ha4 hm4) (ham _ _ ha5 hm5) (ham _ _ ha6 hm6) (ham _ _ ha7 hm7)
        (ham _ _ ha8 hm8) (ham _ _ ha9 hm9),
      swarEvenNzInc_eq _ _ _ _ _ (ham _ _ ha0 hm0) (ham _ _ ha2 hm2) (ham _ _ ha4 hm4) (ham _ _ ha6 hm6) (ham _ _ ha8 hm8),
      swarEvenNzInc_eq _ _ _ _ _ (ham _ _ ha1 hm1) (ham _ _ ha3 hm3) (ham _ _ ha5 hm5) (ham _ _ ha7 hm7) (ham _ _ ha9 hm9),
      pack5EvenNat_eq_pack10x6 _ _ _ _ _ (by split <;> decide) (by split <;> decide) (by split <;> decide)
        (by split <;> decide) (by split <;> decide),
      hsh _ _ _ _ _ (by split <;> decide) (by split <;> decide) (by split <;> decide)
        (by split <;> decide) (by split <;> decide),
      pack10x6_or]
  simp only [Nat.or_zero, Nat.zero_or]
  rw [pack10x6_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega),
      pack10x6_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (hbound _ _ _ ha0 hu0 hd0) (hbound _ _ _ ha1 hu1 hd1) (hbound _ _ _ ha2 hu2 hd2)
        (hbound _ _ _ ha3 hu3 hd3) (hbound _ _ _ ha4 hu4 hd4) (hbound _ _ _ ha5 hu5 hd5)
        (hbound _ _ _ ha6 hu6 hd6) (hbound _ _ _ ha7 hu7 hd7) (hbound _ _ _ ha8 hu8 hd8)
        (hbound _ _ _ ha9 hu9 hd9)]

/-- **Bit-exactness of `swar128SuccBitwise` (`R_17` `Succ`):**
For every bounded level `l` (`paramsIn [0,1,2]`, `eval 1 < 63`), `swar128SuccBitwise (swar128OfLevel l)`
equals `swar128OfLevel (.succ l)` bit-for-bit across all 20 6-bit lanes. -/
theorem swar128SuccBitwise_eq_swar128Succ {l : Level}
    (hp : l.paramsIn [0, 1, 2] = true) (hb : l.eval (fun _ => 1) < 63) :
    swar128SuccBitwise (swar128OfLevel l) = swar128OfLevel (.succ l) := by
  have hps : (Level.succ l).paramsIn [0, 1, 2] = true := by simpa [Level.paramsIn, Level.params] using hp
  have hbs : (Level.succ l).eval (fun _ => 1) < 64 := by simp only [Level.eval]; omega
  rw [swar128OfLevel_eq_pack l hp (by omega), swar128OfLevel_eq_pack (.succ l) hps hbs]
  have b : ∀ m, (zTuple m l).cHat < 63 ∧ (zTuple m l).k0 < 63 ∧ (zTuple m l).k1 < 63 ∧ (zTuple m l).k2 < 63 := by
    intro m
    have hc := Nat.lt_of_le_of_lt (zTuple_cHat_le_eval_one m l hp) hb
    obtain ⟨k0, k1, k2, _, _, _⟩ := zTuple_wf m l
    exact ⟨hc, by omega, by omega, by omega⟩
  have hkp : ∀ x : Nat, x < 63 → (x + if x &&& 63 = 0 then 0 else 1) = if x = 0 then 0 else x + 1 := by
    intro x hx; rw [nat_and_63_of_lt (by omega)]; by_cases h : x = 0 <;> simp [h]
  unfold swar128SuccBitwise cHatOneLo cHatOneHi kMaskLo kMaskHi packZTuples128
  apply Prod.ext
  · rw [swar60Succ_pack10x6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
      (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
      (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
      (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
      (b 7).1 (b 6).1 (b 6).2.1 (b 5).1 (b 5).2.2.1 (b 3).1 (b 3).2.2.2 (b 4).1 (b 4).2.1 (b 4).2.2.1]
    simp only [Nat.and_zero, ↓reduceIte, Nat.add_zero, zTuple, ztSucc, incPos,
      hkp _ (b 6).2.1, hkp _ (b 5).2.2.1, hkp _ (b 3).2.2.2, hkp _ (b 4).2.1, hkp _ (b 4).2.2.1]
  · rw [swar60Succ_pack10x6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
      (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
      (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
      (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (b 2).1 (b 2).2.1 (b 2).2.2.2 (b 1).1 (b 1).2.2.1 (b 1).2.2.2 (b 0).1 (b 0).2.1 (b 0).2.2.1 (b 0).2.2.2]
    simp only [Nat.and_zero, ↓reduceIte, Nat.add_zero, zTuple, ztSucc, incPos,
      hkp _ (b 2).2.1, hkp _ (b 2).2.2.2, hkp _ (b 1).2.2.1, hkp _ (b 1).2.2.2,
      hkp _ (b 0).2.1, hkp _ (b 0).2.2.1, hkp _ (b 0).2.2.2]

private theorem lane6_bne_zero_iff (x : Nat) (hx : x < 64) :
    (BitVec.ofNat 64 x != 0#64) = decide (x ≠ 0) := by
  by_cases h : x = 0
  · subst h; decide
  · have hne : BitVec.ofNat 64 x ≠ 0#64 := by
      intro heq
      have hn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn
      exact h hn
    simp [h, bne_iff_ne, hne]

private theorem extract_cHat_lane_nz (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Nat)
    (h0 : c0 < 64) (h1 : c1 < 64) (h2 : c2 < 64) (h3 : c3 < 64) (h4 : c4 < 64)
    (h5 : c5 < 64) (h6 : c6 < 64) (h7 : c7 < 64) (h8 : c8 < 64) (h9 : c9 < 64) :
    let w := pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
    ((w &&& 0x3F#64) != 0#64) = decide (c0 ≠ 0) ∧
    (((w >>> 6) &&& 0x3F#64) != 0#64) = decide (c1 ≠ 0) ∧
    (((w >>> 18) &&& 0x3F#64) != 0#64) = decide (c3 ≠ 0) ∧
    (((w >>> 30) &&& 0x3F#64) != 0#64) = decide (c5 ≠ 0) ∧
    (((w >>> 36) &&& 0x3F#64) != 0#64) = decide (c6 ≠ 0) ∧
    (((w >>> 42) &&& 0x3F#64) != 0#64) = decide (c7 ≠ 0) := by
  have hex := pack10x6_extract c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have h0_eq : (pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 &&& 0x3F#64) = BitVec.ofNat 64 c0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simpa [lane6, extractField64, bitMask64] using hex.1
  have h1_eq : ((pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 >>> 6) &&& 0x3F#64) = BitVec.ofNat 64 c1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simpa [lane6, extractField64, bitMask64] using hex.2.1
  have h3_eq : ((pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 >>> 18) &&& 0x3F#64) = BitVec.ofNat 64 c3 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simpa [lane6, extractField64, bitMask64] using hex.2.2.2.1
  have h5_eq : ((pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 >>> 30) &&& 0x3F#64) = BitVec.ofNat 64 c5 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simpa [lane6, extractField64, bitMask64] using hex.2.2.2.2.2.1
  have h6_eq : ((pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 >>> 36) &&& 0x3F#64) = BitVec.ofNat 64 c6 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simpa [lane6, extractField64, bitMask64] using hex.2.2.2.2.2.2.1
  have h7_eq : ((pack10x6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 >>> 42) &&& 0x3F#64) = BitVec.ofNat 64 c7 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simpa [lane6, extractField64, bitMask64] using hex.2.2.2.2.2.2.2.1
  exact ⟨by rw [h0_eq, lane6_bne_zero_iff c0 h0],
         by rw [h1_eq, lane6_bne_zero_iff c1 h1],
         by rw [h3_eq, lane6_bne_zero_iff c3 h3],
         by rw [h5_eq, lane6_bne_zero_iff c5 h5],
         by rw [h6_eq, lane6_bne_zero_iff c6 h6],
         by rw [h7_eq, lane6_bne_zero_iff c7 h7]⟩

/-- **Bit-exactness of `swar128ImaxBitwise` (`R_17` `Imax`):**
For all bounded levels `l₁, l₂` (`paramsIn [0,1,2]`, `eval 1 < 64`),
`swar128ImaxBitwise (swar128OfLevel l₁) (swar128OfLevel l₂) = swar128OfLevel (.imax l₁ l₂)`
bit-for-bit across all 8 `imax` zero-sets (`20 × 6`-bit lanes). -/
theorem swar128ImaxBitwise_eq_swar128Imax {l₁ l₂ : Level}
    (hp₁ : l₁.paramsIn [0, 1, 2] = true)
    (hp₂ : l₂.paramsIn [0, 1, 2] = true)
    (hb₁ : l₁.eval (fun _ => 1) < 64)
    (hb₂ : l₂.eval (fun _ => 1) < 64) :
    swar128ImaxBitwise (swar128OfLevel l₁) (swar128OfLevel l₂) = swar128OfLevel (.imax l₁ l₂) := by
  have hpI : (Level.imax l₁ l₂).paramsIn [0, 1, 2] = true := by
    simp only [Level.paramsIn, Level.params, List.all_append, Bool.and_eq_true] at hp₁ hp₂ ⊢
    exact ⟨hp₁, hp₂⟩
  have hbI : (Level.imax l₁ l₂).eval (fun _ => 1) < 64 := by
    simp only [Level.eval]; split <;> omega
  have b1 : ∀ m, (zTuple m l₁).cHat < 64 ∧ (zTuple m l₁).k0 < 64 ∧ (zTuple m l₁).k1 < 64 ∧ (zTuple m l₁).k2 < 64 := by
    intro m
    have hc := Nat.lt_of_le_of_lt (zTuple_cHat_le_eval_one m l₁ hp₁) hb₁
    obtain ⟨k0, k1, k2, _, _, _⟩ := zTuple_wf m l₁
    exact ⟨hc, by omega, by omega, by omega⟩
  have b2 : ∀ m, (zTuple m l₂).cHat < 64 ∧ (zTuple m l₂).k0 < 64 ∧ (zTuple m l₂).k1 < 64 ∧ (zTuple m l₂).k2 < 64 := by
    intro m
    have hc := Nat.lt_of_le_of_lt (zTuple_cHat_le_eval_one m l₂ hp₂) hb₂
    obtain ⟨k0, k1, k2, _, _, _⟩ := zTuple_wf m l₂
    exact ⟨hc, by omega, by omega, by omega⟩
  have hMaxEq := swar128MaxBitwise_eq_swar128Max hp₁ hp₂ hb₁ hb₂
  have hpM : (Level.max l₁ l₂).paramsIn [0, 1, 2] = true := by
    simp only [Level.paramsIn, Level.params, List.all_append, Bool.and_eq_true] at hp₁ hp₂ ⊢
    exact ⟨hp₁, hp₂⟩
  have hbM : (Level.max l₁ l₂).eval (fun _ => 1) < 64 := by simp only [Level.eval]; omega
  rw [swar128OfLevel_eq_pack (.max l₁ l₂) hpM hbM] at hMaxEq
  unfold swar128ImaxBitwise
  rw [hMaxEq, swar128OfLevel_eq_pack l₂ hp₂ hb₂, swar128OfLevel_eq_pack (.imax l₁ l₂) hpI hbI]
  have hExLo := extract_cHat_lane_nz
    (zTuple 7 l₂).cHat (zTuple 6 l₂).cHat (zTuple 6 l₂).k0 (zTuple 5 l₂).cHat (zTuple 5 l₂).k1
    (zTuple 3 l₂).cHat (zTuple 3 l₂).k2 (zTuple 4 l₂).cHat (zTuple 4 l₂).k0 (zTuple 4 l₂).k1
    (b2 7).1 (b2 6).1 (b2 6).2.1 (b2 5).1 (b2 5).2.2.1 (b2 3).1 (b2 3).2.2.2 (b2 4).1 (b2 4).2.1 (b2 4).2.2.1
  have hExHi := extract_cHat_lane_nz
    (zTuple 2 l₂).cHat (zTuple 2 l₂).k0 (zTuple 2 l₂).k2 (zTuple 1 l₂).cHat (zTuple 1 l₂).k1
    (zTuple 1 l₂).k2 (zTuple 0 l₂).cHat (zTuple 0 l₂).k0 (zTuple 0 l₂).k1 (zTuple 0 l₂).k2
    (b2 2).1 (b2 2).2.1 (b2 2).2.2.2 (b2 1).1 (b2 1).2.2.1 (b2 1).2.2.2 (b2 0).1 (b2 0).2.1 (b2 0).2.2.1 (b2 0).2.2.2
  have hMaskLane : ∀ (p : Bool) (x : Nat), x < 64 →
      (x &&& if p then 63 else 0) = if p then x else 0 := by
    intro p x hx; cases p <;> simp [nat_and_63_of_lt hx]
  have hMaskLo : ∀ (p7 p6 p5 p3 p4 : Bool),
      ((if p7 then imaxMaskM7Lo else 0#64) ||| (if p6 then imaxMaskM6Lo else 0#64) |||
       (if p5 then imaxMaskM5Lo else 0#64) ||| (if p3 then imaxMaskM3Lo else 0#64) |||
       (if p4 then imaxMaskM4Lo else 0#64)) =
      pack10x6 (if p7 then 63 else 0) (if p6 then 63 else 0) (if p6 then 63 else 0)
               (if p5 then 63 else 0) (if p5 then 63 else 0) (if p3 then 63 else 0)
               (if p3 then 63 else 0) (if p4 then 63 else 0) (if p4 then 63 else 0)
               (if p4 then 63 else 0) := by
    intro p7 p6 p5 p3 p4
    cases p7 <;> cases p6 <;> cases p5 <;> cases p3 <;> cases p4 <;> decide
  have hMaskHi : ∀ (p2 p1 p0 : Bool),
      ((if p2 then imaxMaskM2Hi else 0#64) ||| (if p1 then imaxMaskM1Hi else 0#64) |||
       (if p0 then imaxMaskM0Hi else 0#64)) =
      pack10x6 (if p2 then 63 else 0) (if p2 then 63 else 0) (if p2 then 63 else 0)
               (if p1 then 63 else 0) (if p1 then 63 else 0) (if p1 then 63 else 0)
               (if p0 then 63 else 0) (if p0 then 63 else 0) (if p0 then 63 else 0)
               (if p0 then 63 else 0) := by
    intro p2 p1 p0
    cases p2 <;> cases p1 <;> cases p0 <;> decide
  have hCond : ∀ (c x : Nat), (if decide (c ≠ 0) = true then x else 0) = if c = 0 then 0 else x := by
    intro c x; by_cases h : c = 0 <;> simp [h]
  dsimp only [packZTuples128] at hExLo hExHi ⊢
  apply Prod.ext
  · dsimp only
    rw [hExLo.1, hExLo.2.1, hExLo.2.2.1, hExLo.2.2.2.1, hExLo.2.2.2.2.2, hMaskLo, pack10x6_and,
      hMaskLane _ _ (by simp [zTuple, ztMax]; exact Nat.max_lt.2 ⟨(b1 7).1, (b2 7).1⟩),
      hMaskLane _ _ (by simp [zTuple, ztMax]; exact Nat.max_lt.2 ⟨(b1 6).1, (b2 6).1⟩),
      hMaskLane _ _ (by simp [zTuple, ztMax]; exact Nat.max_lt.2 ⟨(b1 6).2.1, (b2 6).2.1⟩),
      hMaskLane _ _ (by simp [zTuple, ztMax]; exact Nat.max_lt.2 ⟨(b1 5).1, (b2 5).1⟩),
      hMaskLane _ _ (by simp [zTuple, ztMax]; exact Nat.max_lt.2 ⟨(b1 5).2.2.1, (b2 5).2.2.1⟩),
      hMaskLane _ _ (by simp [zTuple, ztMax]; exact Nat.max_lt.2 ⟨(b1 3).1, (b2 3).1⟩),
      hMaskLane _ _ (by simp [zTuple, ztMax]; exact Nat.max_lt.2 ⟨(b1 3).2.2.2, (b2 3).2.2.2⟩),
      hMaskLane _ _ (by simp [zTuple, ztMax]; exact Nat.max_lt.2 ⟨(b1 4).1, (b2 4).1⟩),
      hMaskLane _ _ (by simp [zTuple, ztMax]; exact Nat.max_lt.2 ⟨(b1 4).2.1, (b2 4).2.1⟩),
      hMaskLane _ _ (by simp [zTuple, ztMax]; exact Nat.max_lt.2 ⟨(b1 4).2.2.1, (b2 4).2.2.1⟩)]
    simp only [hCond, zTuple, ztImax, ztZero, ztMax]
    by_cases hc7 : (zTuple 7 l₂).cHat = 0 <;> by_cases hc6 : (zTuple 6 l₂).cHat = 0 <;>
    by_cases hc5 : (zTuple 5 l₂).cHat = 0 <;> by_cases hc3 : (zTuple 3 l₂).cHat = 0 <;>
    by_cases hc4 : (zTuple 4 l₂).cHat = 0 <;> simp [hc7, hc6, hc5, hc3, hc4]
  · dsimp only
    rw [hExHi.1, hExHi.2.2.1, hExHi.2.2.2.2.1, hMaskHi, pack10x6_and,
      hMaskLane _ _ (by simp [zTuple, ztMax]; exact Nat.max_lt.2 ⟨(b1 2).1, (b2 2).1⟩),
      hMaskLane _ _ (by simp [zTuple, ztMax]; exact Nat.max_lt.2 ⟨(b1 2).2.1, (b2 2).2.1⟩),
      hMaskLane _ _ (by simp [zTuple, ztMax]; exact Nat.max_lt.2 ⟨(b1 2).2.2.2, (b2 2).2.2.2⟩),
      hMaskLane _ _ (by simp [zTuple, ztMax]; exact Nat.max_lt.2 ⟨(b1 1).1, (b2 1).1⟩),
      hMaskLane _ _ (by simp [zTuple, ztMax]; exact Nat.max_lt.2 ⟨(b1 1).2.2.1, (b2 1).2.2.1⟩),
      hMaskLane _ _ (by simp [zTuple, ztMax]; exact Nat.max_lt.2 ⟨(b1 1).2.2.2, (b2 1).2.2.2⟩),
      hMaskLane _ _ (by simp [zTuple, ztMax]; exact Nat.max_lt.2 ⟨(b1 0).1, (b2 0).1⟩),
      hMaskLane _ _ (by simp [zTuple, ztMax]; exact Nat.max_lt.2 ⟨(b1 0).2.1, (b2 0).2.1⟩),
      hMaskLane _ _ (by simp [zTuple, ztMax]; exact Nat.max_lt.2 ⟨(b1 0).2.2.1, (b2 0).2.2.1⟩),
      hMaskLane _ _ (by simp [zTuple, ztMax]; exact Nat.max_lt.2 ⟨(b1 0).2.2.2, (b2 0).2.2.2⟩)]
    simp only [hCond, zTuple, ztImax, ztZero, ztMax]
    by_cases hc2 : (zTuple 2 l₂).cHat = 0 <;> by_cases hc1 : (zTuple 1 l₂).cHat = 0 <;>
    by_cases hc0 : (zTuple 0 l₂).cHat = 0 <;> simp [hc2, hc1, hc0]

/-! ## 2. Linear-Pass Custom User Inductive Checker & Soundness Proofs -/

/-- Bounded universe-level predicate for `Swar128` (`k ≤ 3` params in `[0, 1, 2]`, offset `< 64`). -/
def swarLevelOk (l : Level) : Bool :=
  l.paramsIn [0, 1, 2] && decide (l.eval (fun _ => 1) < 64)

theorem swarLevelOk_iff (l : Level) :
    swarLevelOk l = true ↔ l.paramsIn [0, 1, 2] = true ∧ l.eval (fun _ => 1) < 64 := by
  simp [swarLevelOk]

/-- Single-pass `O(|τ|)` linear strict-positivity walk over a constructor field type `τ`
using an `O(1)` reverse-order telescope accumulator `ysRev` (reversed once at the recursive target)
and zero repeated suffix rescanning (`0` AST re-hashing, mirrors `R_18: ind_expr_pos`).
Rejects any occurrence of `indId` left of an arrow and any unapproved type family / alias (`Hide Bad`,
`ConstBad`). Returns `(fieldKind, nextFresh, arrowDepth)`. -/
def checkStrictPosFuel (indId ni : Nat) (lvls : List Level) (ps : List Expr) :
    Nat → Nat → List (Nat × Expr) → Expr → Option (FieldKind × Nat × Nat)
  | 0, fresh, ysRev, τ =>
    if !mentionsAny [indId] τ then some (.plain, fresh, 0)
    else (validIndApp [indId] [ni] lvls ps ysRev.reverse τ).map (fun fk => (fk, fresh, 0))
  | fuel + 1, fresh, ysRev, τ =>
    match τ with
    | .forallE dom body =>
      if mentionsAny [indId] dom then none
      else
        match checkStrictPosFuel indId ni lvls ps fuel (fresh + 1) ((fresh, dom) :: ysRev)
            (Expr.inst1 body (.fvar fresh)) with
        | some (.plain, _, _) => some (.plain, fresh, 0)
        | some (fk@(.recur _ _ _), fr', depth) => some (fk, fr', depth + 1)
        | none => none
    | _ =>
      if !mentionsAny [indId] τ then some (.plain, fresh, 0)
      else (validIndApp [indId] [ni] lvls ps ysRev.reverse τ).map (fun fk => (fk, fresh, 0))

/-- Linear strict-positivity checker initialized with `fuel := τ.piArity`. -/
def checkStrictPosLinear (indId ni : Nat) (lvls : List Level) (ps : List Expr)
    (fresh : Nat) (τ : Expr) : Option (FieldKind × Nat × Nat) :=
  checkStrictPosFuel indId ni lvls ps τ.piArity fresh [] τ

private theorem expr_consts_liftLoose_fvar (c d x : Nat) :
    (Expr.liftLoose c d (.fvar x)).consts = [] := rfl

private theorem expr_consts_instAt_fvar (e : Expr) :
    ∀ (c x : Nat), (Expr.instAt c (.fvar x) e).consts = e.consts := by
  induction e with
  | bvar i =>
    intro c x
    simp only [Expr.instAt]
    split
    · rfl
    · split
      · exact expr_consts_liftLoose_fvar 0 c x
      · rfl
  | fvar _ | sort _ | const _ _ | lit _ => intro _ _; rfl
  | app f a ihf iha | lam f a ihf iha | forallE f a ihf iha =>
    intro c x; simp [Expr.instAt, Expr.consts, ihf, iha]
  | letE t v b iht ihv ihb =>
    intro c x; simp [Expr.instAt, Expr.consts, iht, ihv, ihb]
  | proj s i e ihe =>
    intro c x; simp [Expr.instAt, Expr.consts, ihe]

private theorem mentionsAny_inst1_fvar (names : List Nat) (body : Expr) (x : Nat) :
    mentionsAny names (Expr.inst1 body (.fvar x)) = mentionsAny names body := by
  simp only [mentionsAny, Expr.inst1, expr_consts_instAt_fvar]

private theorem validIndApp_ne_plain (names nidx : List Nat) (lvls : List Level)
    (ps : List Expr) (ys : List (Nat × Expr)) (τ : Expr) :
    validIndApp names nidx lvls ps ys τ ≠ some .plain := by
  unfold validIndApp
  cases Expr.getAppFnArgs τ with
  | mk fn args =>
    cases fn with
    | const c us =>
      cases hm : indexOf? names c with
      | none => simp [hm]
      | some m =>
        simp only [hm, Option.getD_some]
        cases nidx[m]? <;> simp
    | _ => simp

private theorem checkStrictPosFuel_mentions (indId ni : Nat) (lvls : List Level) (ps : List Expr) :
    ∀ (fuel fresh : Nat) (ysRev : List (Nat × Expr)) (τ : Expr) (fk : FieldKind) (fr' depth : Nat),
      checkStrictPosFuel indId ni lvls ps fuel fresh ysRev τ = some (fk, fr', depth) →
      (fk = .plain → mentionsAny [indId] τ = false ∧ fr' = fresh ∧ depth = 0) ∧
      (fk ≠ .plain → mentionsAny [indId] τ = true)
  | 0, fresh, ysRev, τ, fk, fr', depth, h => by
    unfold checkStrictPosFuel at h
    split at h
    · rename_i hment
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨fun _ => ⟨by simpa using hment, rfl, rfl⟩, fun hne => absurd rfl hne⟩
    · rename_i hment
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨fk0, hv, rfl, rfl, rfl⟩ := h
      have hne : fk0 ≠ .plain := fun heq => validIndApp_ne_plain _ _ _ _ _ _ (heq ▸ hv)
      exact ⟨fun heq => absurd heq hne, fun _ => by simpa using hment⟩
  | fuel + 1, fresh, ysRev, τ, fk, fr', depth, h => by
    unfold checkStrictPosFuel at h
    cases τ with
    | forallE dom body =>
      dsimp only at h
      split at h
      · contradiction
      · rename_i hdom
        have hdomF : mentionsAny [indId] dom = false := Bool.eq_false_iff.2 hdom
        cases hrec : checkStrictPosFuel indId ni lvls ps fuel (fresh + 1) ((fresh, dom) :: ysRev)
            (Expr.inst1 body (.fvar fresh)) with
        | none => simp [hrec] at h
        | some r =>
          rcases r with ⟨fk0, fr0, d0⟩
          have hih := checkStrictPosFuel_mentions indId ni lvls ps fuel (fresh + 1)
            ((fresh, dom) :: ysRev) (Expr.inst1 body (.fvar fresh)) fk0 fr0 d0 hrec
          cases fk0 with
          | plain =>
            simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hbm : mentionsAny [indId] body = false := by
              rw [← mentionsAny_inst1_fvar [indId] body fresh]
              exact (hih.1 rfl).1
            exact ⟨fun _ => ⟨by simp [mentionsAny, Expr.consts, List.any_append] at hdomF hbm ⊢; exact ⟨hdomF, hbm⟩, rfl, rfl⟩,
                   fun hne => absurd rfl hne⟩
          | recur m ys idx =>
            simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hbm : mentionsAny [indId] body = true := by
              rw [← mentionsAny_inst1_fvar [indId] body fresh]
              exact hih.2 (by simp)
            exact ⟨fun heq => FieldKind.noConfusion heq,
                   fun _ => by simp only [mentionsAny, Expr.consts, List.any_append, Bool.or_eq_true] at hbm ⊢; exact Or.inr hbm⟩
    | bvar _ | fvar _ | sort _ | const _ _ | app _ _ | lam _ _ | letE _ _ _ | lit _ | proj _ _ _ =>
      dsimp only at h
      split at h
      · rename_i hment
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨fun _ => ⟨by simpa using hment, rfl, rfl⟩, fun hne => absurd rfl hne⟩
      · rename_i hment
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨fk0, hv, rfl, rfl, rfl⟩ := h
        have hne : fk0 ≠ .plain := fun heq => validIndApp_ne_plain _ _ _ _ _ _ (heq ▸ hv)
        exact ⟨fun heq => absurd heq hne, fun _ => by simpa using hment⟩

/-- **Strict Positivity Refinement Lemma (`checkStrictPosFuel_sound_posField`):**
Every field accepted by the single-pass linear `checkStrictPosFuel` passes `PanZk.ZkLean.posField`
with zero head-unfolding steps `List.replicate depth 0`, and never contains `indId` in any negative
arrow domain or under any unapproved type-family head. -/
theorem checkStrictPosFuel_sound_posField (env : Env) (indId ni : Nat) (lvls : List Level)
    (ps : List Expr) :
    ∀ (fuel fresh : Nat) (ysRev : List (Nat × Expr)) (τ : Expr) (fk : FieldKind) (fr' depth : Nat),
      checkStrictPosFuel indId ni lvls ps fuel fresh ysRev τ = some (fk, fr', depth) →
      posField env [indId] [ni] lvls ps (List.replicate depth 0) fresh ysRev.reverse τ = some (fk, fr')
  | 0, fresh, ysRev, τ, fk, fr', depth, h => by
    unfold checkStrictPosFuel at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [posField, *]
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨fk0, hv, rfl, rfl, rfl⟩ := h
      simp [posField, *]
  | fuel + 1, fresh, ysRev, τ, fk, fr', depth, h => by
    unfold checkStrictPosFuel at h
    cases τ with
    | forallE dom body =>
      dsimp only at h
      split at h
      · contradiction
      · rename_i hdom
        cases hrec : checkStrictPosFuel indId ni lvls ps fuel (fresh + 1) ((fresh, dom) :: ysRev)
            (Expr.inst1 body (.fvar fresh)) with
        | none => simp [hrec] at h
        | some r =>
          rcases r with ⟨fk0, fr0, d0⟩
          have hment := checkStrictPosFuel_mentions indId ni lvls ps fuel (fresh + 1)
            ((fresh, dom) :: ysRev) (Expr.inst1 body (.fvar fresh)) fk0 fr0 d0 hrec
          cases fk0 with
          | plain =>
            simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hdomF : mentionsAny [indId] dom = false := Bool.eq_false_iff.2 hdom
            have hbm : mentionsAny [indId] body = false := by
              rw [← mentionsAny_inst1_fvar [indId] body fresh]
              exact (hment.1 rfl).1
            have hAllF : mentionsAny [indId] (.forallE dom body) = false := by
              simp [mentionsAny, Expr.consts, List.any_append] at hdomF hbm ⊢
              exact ⟨hdomF, hbm⟩
            simp [posField, hAllF]
          | recur m ys idx =>
            simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hbm : mentionsAny [indId] body = true := by
              rw [← mentionsAny_inst1_fvar [indId] body fresh]
              exact hment.2 (by simp)
            have hAllT : mentionsAny [indId] (.forallE dom body) = true := by
              simp [mentionsAny, Expr.consts, List.any_append] at hbm ⊢
              exact Or.inr hbm
            have ih := checkStrictPosFuel_sound_posField env indId ni lvls ps fuel (fresh + 1)
              ((fresh, dom) :: ysRev) (Expr.inst1 body (.fvar fresh)) (.recur m ys idx) fr0 d0 hrec
            rw [List.reverse_cons] at ih
            simp [posField, List.replicate_succ, whnfN, hAllT, hdom, ih]
    | bvar _ | fvar _ | sort _ | const _ _ | app _ _ | lam _ _ | letE _ _ _ | lit _ | proj _ _ _ =>
      dsimp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp [posField, *]
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨fk0, hv, rfl, rfl, rfl⟩ := h
        simp [posField, *]

/-- Check every field of a constructor with `checkStrictPosLinear`, returning `(kinds, nextFresh, stepLists)`. -/
def checkCtorFieldsLinear (indId ni : Nat) (lvls : List Level) (ps : List Expr) :
    List (Nat × Expr) → Nat → Option (List FieldKind × Nat × List (List Nat))
  | [], fresh => some ([], fresh, [])
  | (_, τ) :: fs, fresh => do
    let (fk, fresh1, depth) ← checkStrictPosLinear indId ni lvls ps fresh τ
    let (fks, fresh2, sts) ← checkCtorFieldsLinear indId ni lvls ps fs fresh1
    pure (fk :: fks, fresh2, List.replicate depth 0 :: sts)

theorem checkCtorFieldsLinear_sound_kindsOf (env : Env) (indId ni : Nat) (lvls : List Level)
    (ps : List Expr) :
    ∀ (fields : List (Nat × Expr)) (fresh : Nat) (fks : List FieldKind) (fr' : Nat)
      (sts : List (List Nat)),
      checkCtorFieldsLinear indId ni lvls ps fields fresh = some (fks, fr', sts) →
      kindsOf env [indId] [ni] lvls ps fields sts fresh = some (fks, fr')
  | [], fresh, fks, fr', sts, h => by
    simp only [checkCtorFieldsLinear, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | (fid, τ) :: fs, fresh, fks, fr', sts, h => by
    simp only [checkCtorFieldsLinear, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨fk, fr1, depth⟩, h1, ⟨fks', fr2, sts'⟩, h2, h3⟩ := h
    cases h3
    have hp := checkStrictPosFuel_sound_posField env indId ni lvls ps τ.piArity fresh [] τ fk fr1 depth h1
    rw [List.reverse_nil] at hp
    have hk := checkCtorFieldsLinear_sound_kindsOf env indId ni lvls ps fs fr1 fks' fr2 sts' h2
    simp [kindsOf, hp, hk]

/-- Linear constructor analyzer using `checkCtorFieldsLinear`. -/
def analyzeCtorLinear (indId ni : Nat) (lvls : List Level) (ps : List (Nat × Expr))
    (fresh : Nat) (nc : Nat × Expr) : Option (CtorAn × Nat × List (List Nat)) := do
  let (name, ct) := nc
  let (cps, rest) ← Expr.openPis ps.length 0 ct
  guard (cps = ps)
  let (fields, result) ← Expr.openPis (Expr.piArity rest) fresh rest
  let fresh := fresh + fields.length
  let (ks, fresh, sts) ← checkCtorFieldsLinear indId ni lvls (fvars ps) fields fresh
  match Expr.getAppFnArgs result with
  | (.const c us, args) =>
    guard (c = indId ∧ us = lvls ∧ args.length = ps.length + ni ∧ args.take ps.length = fvars ps)
    let idx := args.drop ps.length
    guard (idx.all (fun a => !mentionsAny [indId] a))
    pure (⟨name, ct, fields, ks, idx⟩, fresh, sts)
  | _ => none

theorem analyzeCtorLinear_sound_analyzeCtor (env : Env) (indId ni : Nat) (lvls : List Level)
    (ps : List (Nat × Expr)) (fresh : Nat) (nc : Nat × Expr)
    (ca : CtorAn) (fr' : Nat) (sts : List (List Nat))
    (h : analyzeCtorLinear indId ni lvls ps fresh nc = some (ca, fr', sts)) :
    analyzeCtor env [indId] [ni] lvls ps 0 sts fresh nc = some (ca, fr') := by
  rcases nc with ⟨name, ct⟩
  unfold analyzeCtorLinear at h
  unfold analyzeCtor
  cases hopen1 : Expr.openPis ps.length 0 ct with
  | none => simp [hopen1] at h
  | some p1 =>
    rcases p1 with ⟨cps, rest⟩
    simp only [hopen1, Option.bind_eq_bind, Option.bind_some, guard, Option.pure_def] at h ⊢
    by_cases hcps : cps = ps
    · simp only [hcps, ↓reduceIte, Option.bind_some] at h ⊢
      cases hopen2 : Expr.openPis rest.piArity fresh rest with
      | none => simp [hopen2] at h
      | some p2 =>
        rcases p2 with ⟨fields, result⟩
        simp only [hopen2, Option.bind_some] at h ⊢
        cases hks : checkCtorFieldsLinear indId ni lvls (fvars ps) fields (fresh + fields.length) with
        | none => simp [hks] at h
        | some p3 =>
          rcases p3 with ⟨ks, fr1, sts1⟩
          simp only [hks, Option.bind_some] at h ⊢
          have hkS := checkCtorFieldsLinear_sound_kindsOf env indId ni lvls (fvars ps) fields
            (fresh + fields.length) ks fr1 sts1 hks
          cases hga : Expr.getAppFnArgs result with
          | mk fn args =>
            rw [hga] at h
            cases fn with
            | const c us =>
              by_cases hcond : c = indId ∧ us = lvls ∧ args.length = ps.length + ni ∧ args.take ps.length = fvars ps
              · simp only [hcond] at h
                by_cases hidx : (args.drop ps.length).all (fun a => !mentionsAny [indId] a) = true
                · simp only [hidx, ↓reduceIte, Option.bind_some] at h
                  cases h
                  simp [hkS, hcond, hidx]
                · simp only [hidx] at h; cases h
              · simp only [hcond, ↓reduceIte] at h; cases h
            | _ => simp at h
    · simp only [hcps, ↓reduceIte] at h; cases h

def analyzeCtorsLinear (indId ni : Nat) (lvls : List Level) (ps : List (Nat × Expr)) :
    List (Nat × Expr) → Nat → Option (List CtorAn × Nat × List (List (List Nat)))
  | [], fresh => some ([], fresh, [])
  | c :: cs, fresh => do
    let (a, fresh1, st) ← analyzeCtorLinear indId ni lvls ps fresh c
    let (as, fresh2, sts) ← analyzeCtorsLinear indId ni lvls ps cs fresh1
    pure (a :: as, fresh2, st :: sts)

theorem analyzeCtorsLinear_sound_analyzeCtors (env : Env) (indId ni : Nat) (lvls : List Level)
    (ps : List (Nat × Expr)) :
    ∀ (cs : List (Nat × Expr)) (fresh : Nat) (cas : List CtorAn) (fr' : Nat)
      (stss : List (List (List Nat))),
      analyzeCtorsLinear indId ni lvls ps cs fresh = some (cas, fr', stss) →
      analyzeCtors env [indId] [ni] lvls ps 0 cs stss fresh = some (cas, fr')
  | [], fresh, cas, fr', stss, h => by
    simp only [analyzeCtorsLinear, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | c :: cs, fresh, cas, fr', stss, h => by
    simp only [analyzeCtorsLinear, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, fr1, st⟩, h1, ⟨as, fr2, sts⟩, h2, h3⟩ := h
    cases h3
    have hc := analyzeCtorLinear_sound_analyzeCtor env indId ni lvls ps fresh c a fr1 st h1
    have hcs := analyzeCtorsLinear_sound_analyzeCtors env indId ni lvls ps cs fr1 as fr2 sts h2
    simp [analyzeCtors, hc, hcs]

/-- 2-word SWAR universe-fit check: every field sort `u_j` satisfies `u_j ≤ u_res` (unless `u_res ≡ 0`). -/
def swarFieldsFit (res : Level) (ls : List Level) : Bool :=
  let swRes := swar128OfLevel res
  swar128IsZero swRes || ls.all (fun l => swar128Leq (swar128OfLevel l) swRes)

theorem swarFieldsFit_eq_fieldsFit (res : Level) (ls : List Level)
    (hRes : swarLevelOk res = true) (hLs : ls.all swarLevelOk = true) :
    swarFieldsFit res ls = fieldsFit res ls := by
  rw [swarLevelOk_iff] at hRes
  unfold swarFieldsFit fieldsFit
  dsimp only
  have hz : swar128IsZero (swar128OfLevel res) = Level.isZero res :=
    Bool.eq_iff_iff.2 (level_isZero_iff_swar128IsZero hRes.1 hRes.2).symm
  rw [hz]
  congr 1
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true] at hLs ⊢
  constructor
  · intro h l hl
    have hlo := (swarLevelOk_iff l).1 (hLs l hl)
    exact (level_leq_iff_swar128Leq hlo.1 hRes.1 hlo.2 hRes.2).2 (h l hl)
  · intro h l hl
    have hlo := (swarLevelOk_iff l).1 (hLs l hl)
    exact (level_leq_iff_swar128Leq hlo.1 hRes.1 hlo.2 hRes.2).1 (h l hl)

/-- 2-word SWAR single-constructor `Prop` large-elimination check (`singleCtorLarge`). -/
def swarSingleCtorLarge (nparams : Nat) (ct : Expr) (ls : List Level) : Bool :=
  match Expr.openPis nparams 0 ct with
  | some (_, rest) =>
    match Expr.openPis (Expr.piArity rest) nparams rest with
    | some (fields, result) =>
      let idx := (Expr.getAppFnArgs result).2.drop nparams
      fields.length == ls.length &&
        (fields.zip ls).all (fun fl => swar128IsZero (swar128OfLevel fl.2) || idx.contains (.fvar fl.1.1))
    | none => false
  | none => false

theorem swarSingleCtorLarge_eq (nparams : Nat) (ct : Expr) (ls : List Level)
    (hLs : ls.all swarLevelOk = true) :
    swarSingleCtorLarge nparams ct ls = singleCtorLarge nparams ct ls := by
  unfold swarSingleCtorLarge singleCtorLarge
  cases h1 : Expr.openPis nparams 0 ct with
  | none => rfl
  | some p =>
    dsimp only
    cases h2 : Expr.openPis (Expr.piArity p.2) nparams p.2 with
    | none => rfl
    | some fr =>
      dsimp only
      congr 1
      apply Bool.eq_iff_iff.2
      simp only [List.all_eq_true, Bool.or_eq_true] at hLs ⊢
      constructor
      · intro h fl hfl
        have hlMem : fl.2 ∈ ls := (List.of_mem_zip hfl).2
        have hlo := (swarLevelOk_iff fl.2).1 (hLs fl.2 hlMem)
        rcases h fl hfl with hz | hi
        · exact Or.inl ((level_isZero_iff_swar128IsZero hlo.1 hlo.2).2 hz)
        · exact Or.inr hi
      · intro h fl hfl
        have hlMem : fl.2 ∈ ls := (List.of_mem_zip hfl).2
        have hlo := (swarLevelOk_iff fl.2).1 (hLs fl.2 hlMem)
        rcases h fl hfl with hz | hi
        · exact Or.inl ((level_isZero_iff_swar128IsZero hlo.1 hlo.2).1 hz)
        · exact Or.inr hi

/-- 2-word SWAR `Prop` large-elimination guard (`smallOnlyOf` using `swar128IsNeverZero` and
`swar128IsZero`, `0` exponential `2^k` subsets). -/
def swarSmallOnlyOf (blk : IndBlock) (cert : IndCert) : Bool :=
  match blockLevel blk with
  | none => true
  | some level =>
    if swar128IsNeverZero (swar128OfLevel level) then false
    else if blk.types.length > 1 then true
    else
      match (blk.types.head?.map (·.ctors)).getD [], cert.fieldLvls.head?.getD [] with
      | [], _ => false
      | [(_, ct)], [ls] => !swarSingleCtorLarge blk.nparams ct ls
      | _, _ => true

/-- Strictly increasing custom constant IDs `≥ customIndConstIdBase` (guaranteeing `O(k)` freshness
and zero base-environment shadowing). -/
def strictlyIncreasingIds (prev : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (prev < x) && strictlyIncreasingIds x xs

def customIdsValid (t : IndTypeDecl) : Bool :=
  decide (customIndConstIdBase ≤ t.name) &&
  strictlyIncreasingIds t.name (t.recName :: t.ctors.map (·.1))

/-- **Linear-Pass Custom User Inductive Kernel Checker (`checkCustomInductive`):**
Checks a single custom user inductive block `blk` in `O(#fields)` using:
1. Custom constant ID namespace & strict monotonicity (`customIdsValid`),
2. Bounded 3-parameter `Swar128` universe levels (`swarLevelOk`),
3. Linear strict positivity (`analyzeCtorsLinear`, rejecting `(Bad -> False) -> Bad` & `Hide Bad`),
4. 2-word SWAR universe bounds (`swarFieldsFit`, rejecting `Type 1` inside `Type 0`),
5. 2-word SWAR `Prop` large-elimination guard (`swarSmallOnlyOf`),
6. Canonical recursor & `ι`-rule synthesis (`emitBlock`), returning `[indEntry] ++ ctorEntries ++ [recEntry]`. -/
def checkCustomInductive (blk : IndBlock) (cert : IndCert) :
    Option (List ConstInfo × List (List (List (List Nat)))) := do
  match blk.types, cert.fieldLvls with
  | [t], [fls] =>
    guard (customIdsValid t)
    guard (blk.lparams.all (fun p => p == 0 || p == 1 || p == 2))
    let lvls := blk.lparams.map Level.param
    let (ps, rest0) ← Expr.openPis blk.nparams 0 t.type
    let (idx, s) ← Expr.openPis (Expr.piArity rest0) blk.nparams rest0
    let level ← match s with
      | .sort l => some l
      | _ => none
    guard (swarLevelOk level)
    let (cas, fresh, stss) ← analyzeCtorsLinear t.name idx.length lvls ps t.ctors (blk.nparams + idx.length)
    guard (cas.length = fls.length)
    guard ((cas.zip fls).all (fun cl =>
      cl.1.fields.length == cl.2.length &&
      cl.2.all swarLevelOk &&
      swarFieldsFit level cl.2))
    let a : BlockAn := ⟨ps, level, [⟨t, idx, level, cas⟩], fresh⟩
    let steps : List (List (List (List Nat))) := [stss]
    -- Re-use `emitBlock` with `cert' := ⟨steps, [fls]⟩` (identical `fieldLvls` -> identical `smallOnlyOf`):
    pure (emitBlock blk ⟨steps, [fls]⟩ a, steps)
  | _, _ => none

private theorem openPis_length : ∀ (n fresh : Nat) (e : Expr) (xs : List (Nat × Expr)) (r : Expr),
    Expr.openPis n fresh e = some (xs, r) → xs.length = n
  | 0, _, _, xs, _, h => by
    simp only [Expr.openPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; rfl
  | n + 1, fresh, .forallE dom body, xs, r, h => by
    unfold Expr.openPis at h
    cases hrec : Expr.openPis n (fresh + 1) (Expr.inst1 body (.fvar fresh)) with
    | none => simp [hrec] at h
    | some p =>
      simp only [hrec, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      simp [openPis_length n (fresh + 1) _ p.1 p.2 hrec]
  | _ + 1, _, .bvar _, _, _, h | _ + 1, _, .fvar _, _, _, h | _ + 1, _, .sort _, _, _, h
  | _ + 1, _, .const _ _, _, _, h | _ + 1, _, .app _ _, _, _, h | _ + 1, _, .lam _ _, _, _, h
  | _ + 1, _, .letE _ _ _, _, _, h | _ + 1, _, .lit _, _, _, h | _ + 1, _, .proj _ _ _, _, _, h => by
    simp [Expr.openPis] at h

/-- **Soundness Theorem #1 (`inductiveCheck_strict_positivity_sound`):**
Whenever `checkCustomInductive blk cert = some (entries, steps)`, the inductive block satisfies
`PanZk.ZkLean.synthBlock env blk ⟨steps, cert.fieldLvls⟩ = some entries` for every ambient
environment `env` — in particular every constructor field satisfies `PanZk.ZkLean.posField`
(strict positivity with zero occurrences of `I` in negative domains or unapproved type families). -/
theorem inductiveCheck_strict_positivity_sound (env : Env) (blk : IndBlock) (cert : IndCert)
    (entries : List ConstInfo) (steps : List (List (List (List Nat))))
    (h : checkCustomInductive blk cert = some (entries, steps)) :
    synthBlock env blk ⟨steps, cert.fieldLvls⟩ = some entries := by
  unfold checkCustomInductive at h
  cases hTys : blk.types with
  | nil => simp [hTys] at h
  | cons t ts =>
    cases ts with
    | cons _ _ => simp [hTys] at h
    | nil =>
      cases hFls : cert.fieldLvls with
      | nil => simp [hTys, hFls] at h
      | cons fls restFls =>
        cases restFls with
        | cons _ _ => simp [hTys, hFls] at h
        | nil =>
          simp only [hTys, hFls, Option.bind_eq_bind, guard, Option.pure_def] at h
          by_cases hIds : customIdsValid t = true
          · simp only [hIds, ↓reduceIte, Option.bind_some] at h
            by_cases hLps : blk.lparams.all (fun p => p == 0 || p == 1 || p == 2) = true
            · simp only [hLps, ↓reduceIte, Option.bind_some] at h
              cases hOpen0 : Expr.openPis blk.nparams 0 t.type with
              | none => simp [hOpen0] at h
              | some p0 =>
                rcases p0 with ⟨ps, rest0⟩
                have hPsLen : ps.length = blk.nparams := openPis_length blk.nparams 0 t.type ps rest0 hOpen0
                simp only [hOpen0, Option.bind_some] at h
                cases hOpenIdx : Expr.openPis rest0.piArity blk.nparams rest0 with
                | none => simp [hOpenIdx] at h
                | some p1 =>
                  rcases p1 with ⟨idx, s⟩
                  simp only [hOpenIdx, Option.bind_some] at h
                  cases s with
                  | sort level =>
                    by_cases hLvlOk : swarLevelOk level = true
                    · simp only [hLvlOk, ↓reduceIte, Option.bind_some] at h
                      cases hCtors : analyzeCtorsLinear t.name idx.length (blk.lparams.map Level.param)
                          ps t.ctors (blk.nparams + idx.length) with
                      | none => simp [hCtors] at h
                      | some p2 =>
                        rcases p2 with ⟨cas, fresh, stss⟩
                        simp only [hCtors, Option.bind_some] at h
                        by_cases hLenEq : cas.length = fls.length
                        · simp only [hLenEq, ↓reduceIte, Option.bind_some] at h
                          by_cases hFitAll : (cas.zip fls).all (fun cl =>
                              cl.1.fields.length == cl.2.length &&
                              cl.2.all swarLevelOk &&
                              swarFieldsFit level cl.2) = true
                          · simp only [hFitAll, ↓reduceIte, Option.bind_some, Option.some.injEq,
                              Prod.mk.injEq] at h
                            obtain ⟨rfl, rfl⟩ := h
                            have hOpenTypes : openTypes ps [t] blk.nparams =
                                some ([(idx, level)], blk.nparams + idx.length) := by
                              simp [openTypes, guard, hPsLen, hOpen0, hOpenIdx]
                            have hCtorSnd := analyzeCtorsLinear_sound_analyzeCtors env t.name idx.length
                              (blk.lparams.map Level.param) ps t.ctors (blk.nparams + idx.length)
                              cas fresh stss hCtors
                            have hFitKernel : (cas.zip fls).all (fun cl =>
                                decide (cl.1.fields.length = cl.2.length) && fieldsFit level cl.2) = true := by
                              simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hFitAll ⊢
                              intro cl hcl
                              obtain ⟨⟨hlen, hlsOk⟩, hswFit⟩ := hFitAll cl hcl
                              exact ⟨hlen, (swarFieldsFit_eq_fieldsFit level cl.2 hLvlOk
                                (List.all_eq_true.2 hlsOk)).symm.trans hswFit⟩
                            unfold synthBlock analyzeBlock
                            simp [hTys, guard, hOpen0, hOpenTypes, Level.equiv_refl, analyzeTypes, hCtorSnd,
                              hLenEq, hFitKernel]
                          · simp only [hFitAll] at h; cases h
                        · simp only [hLenEq] at h; cases h
                    · simp only [hLvlOk] at h; cases h
                  | _ => simp at h
            · simp only [hLps] at h; cases h
          · simp only [hIds] at h; cases h

/-- **Soundness Theorem #2 (`inductiveCheck_prop_large_elim_guard_sound`):**
Whenever `checkCustomInductive blk cert = some (entries, steps)`:
1. The 2-word SWAR guard `swarSmallOnlyOf blk cert` equals `PanZk.ZkLean.smallOnlyOf blk cert`
   identically (zero divergence from Lean 4's `elim_only_at_universe_zero`);
2. Every recursor `ci ∈ entries` with `ci.kind = .recursor ri` satisfies
   `ri.largeElim = !smallOnlyOf blk cert ∧ (smallOnlyOf blk cert = true → ci.lparams = blk.lparams)`;
3. If the inductive's result sort is `Prop` (`Level.isZero level = true`), then large elimination
   (`ri.largeElim = true`) is permitted **if and only if** the inductive has `0` constructors or
   `1` constructor whose every field is in `Prop` or occurs as a result index. -/
theorem inductiveCheck_prop_large_elim_guard_sound (env : Env) (blk : IndBlock) (cert : IndCert)
    (entries : List ConstInfo) (steps : List (List (List (List Nat))))
    (h : checkCustomInductive blk cert = some (entries, steps)) :
    swarSmallOnlyOf blk cert = smallOnlyOf blk cert ∧
    (∀ ci ∈ entries, ∀ ri : RecInfo, ci.kind = .recursor ri →
      ri.largeElim = !smallOnlyOf blk cert ∧
      (smallOnlyOf blk cert = true → ci.lparams = blk.lparams) ∧
      (∀ level, blockLevel blk = some level → Level.isZero level = true →
        (ri.largeElim = true ↔
          (blk.types.head?.map (·.ctors)).getD [] = [] ∨
          ∃ k ct ls, (blk.types.head?.map (·.ctors)).getD [] = [(k, ct)] ∧
            cert.fieldLvls.head?.getD [] = [ls] ∧
            singleCtorLarge blk.nparams ct ls = true))) := by
  have hSynth := inductiveCheck_strict_positivity_sound env blk cert entries steps h
  have hGuard := synthBlock_recursor_guard env blk ⟨steps, cert.fieldLvls⟩ entries hSynth
  have hSmallEqCert : smallOnlyOf blk ⟨steps, cert.fieldLvls⟩ = smallOnlyOf blk cert := by
    unfold smallOnlyOf; rfl
  -- Extract `level` and `swarLevelOk` bounds from `h`:
  have hBounds : ∃ t fls level, blk.types = [t] ∧ cert.fieldLvls = [fls] ∧
      blockLevel blk = some level ∧ swarLevelOk level = true ∧
      (∀ ls ∈ fls, ls.all swarLevelOk = true) := by
    unfold checkCustomInductive at h
    cases hTys : blk.types with
    | nil => simp [hTys] at h
    | cons t ts =>
      cases ts with
      | cons _ _ => simp [hTys] at h
      | nil =>
        cases hFls : cert.fieldLvls with
        | nil => simp [hTys, hFls] at h
        | cons fls restFls =>
          cases restFls with
          | cons _ _ => simp [hTys, hFls] at h
          | nil =>
            simp only [hTys, hFls, Option.bind_eq_bind, guard, Option.pure_def] at h
            by_cases hIds : customIdsValid t = true
            · simp only [hIds, ↓reduceIte, Option.bind_some] at h
              by_cases hLps : blk.lparams.all (fun p => p == 0 || p == 1 || p == 2) = true
              · simp only [hLps, ↓reduceIte, Option.bind_some] at h
                cases hOpen0 : Expr.openPis blk.nparams 0 t.type with
                | none => simp [hOpen0] at h
                | some p0 =>
                  rcases p0 with ⟨ps, rest0⟩
                  have hPsLen : ps.length = blk.nparams := openPis_length blk.nparams 0 t.type ps rest0 hOpen0
                  simp only [hOpen0, Option.bind_some] at h
                  cases hOpenIdx : Expr.openPis rest0.piArity blk.nparams rest0 with
                  | none => simp [hOpenIdx] at h
                  | some p1 =>
                    rcases p1 with ⟨idx, s⟩
                    simp only [hOpenIdx, Option.bind_some] at h
                    cases s with
                    | sort level =>
                      by_cases hLvlOk : swarLevelOk level = true
                      · simp only [hLvlOk, ↓reduceIte, Option.bind_some] at h
                        cases hCtors : analyzeCtorsLinear t.name idx.length (blk.lparams.map Level.param)
                            ps t.ctors (blk.nparams + idx.length) with
                        | none => simp [hCtors] at h
                        | some p2 =>
                          rcases p2 with ⟨cas, fresh, stss⟩
                          simp only [hCtors, Option.bind_some] at h
                          by_cases hLenEq : cas.length = fls.length
                          · simp only [hLenEq, ↓reduceIte, Option.bind_some] at h
                            by_cases hFitAll : (cas.zip fls).all (fun cl =>
                                cl.1.fields.length == cl.2.length &&
                                cl.2.all swarLevelOk &&
                                swarFieldsFit level cl.2) = true
                            · refine ⟨t, fls, level, rfl, rfl, ?_, hLvlOk, ?_⟩
                              · simp [blockLevel, guard, hTys, hPsLen, hOpen0, openTypes, hOpenIdx]
                              · intro ls hls
                                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hls
                                have hZipMem : (cas[i]'(by omega), fls[i]'hi) ∈ cas.zip fls := by
                                  rw [List.mem_iff_getElem]
                                  exact ⟨i, by rw [List.length_zip]; omega, by simp⟩
                                have hOne := (List.all_eq_true.1 hFitAll) _ hZipMem
                                simp only [Bool.and_eq_true] at hOne
                                exact hOne.1.2
                            · simp only [hFitAll] at h; cases h
                          · simp only [hLenEq] at h; cases h
                      · simp only [hLvlOk] at h; cases h
                    | _ => simp at h
              · simp only [hLps] at h; cases h
            · simp only [hIds] at h; cases h
  obtain ⟨t, fls, level, hTys, hFls, hBlkLvl, hLvlOk, hFlsOk⟩ := hBounds
  have hSwarEq : swarSmallOnlyOf blk cert = smallOnlyOf blk cert := by
    unfold swarSmallOnlyOf smallOnlyOf
    rw [hBlkLvl]
    dsimp only
    have hlo := (swarLevelOk_iff level).1 hLvlOk
    have hnz : swar128IsNeverZero (swar128OfLevel level) = Level.isNeverZero level :=
      Bool.eq_iff_iff.2 (level_isNeverZero_iff_swar128IsNeverZero hlo.1 hlo.2).symm
    rw [hnz]
    split
    · rfl
    · split
      · rfl
      · rw [hTys, hFls]
        dsimp only [List.head?, Option.map_some, Option.getD_some]
        cases t.ctors with
        | nil => rfl
        | cons c0 cs =>
          cases cs with
          | cons _ _ => rfl
          | nil =>
            cases fls with
            | nil => rfl
            | cons ls rest =>
              cases rest with
              | cons _ _ => rfl
              | nil =>
                dsimp only
                rw [swarSingleCtorLarge_eq blk.nparams c0.2 ls (hFlsOk ls List.mem_cons_self)]
  refine ⟨hSwarEq, fun ci hci ri hk => ?_⟩
  obtain ⟨hLE, hLP⟩ := hGuard ci hci ri hk
  rw [hSmallEqCert] at hLE hLP
  refine ⟨hLE, hLP, fun lvl hLvlEq hZero => ?_⟩
  have hNzFalse : Level.isNeverZero lvl = false := by
    by_cases hnz : Level.isNeverZero lvl = true
    · have h1 := (Level.isNeverZero_iff lvl).1 hnz (fun _ => 0)
      have h0 := (Level.equiv_iff lvl .zero).1 hZero (fun _ => 0)
      simp [Level.eval] at h0; omega
    · exact Bool.eq_false_iff.2 hnz
  rw [hLE]
  unfold smallOnlyOf
  rw [hLvlEq]
  dsimp only
  rw [hNzFalse, hTys, hFls]
  dsimp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
    Nat.not_lt_of_ge (Nat.le_refl 1), List.head?, Option.map_some, Option.getD_some]
  cases hcs : t.ctors with
  | nil => simp
  | cons c0 cs =>
    cases cs with
    | cons _ _ => simp
    | nil =>
      rcases c0 with ⟨k0, ct0⟩
      cases hfl : fls with
      | nil => simp
      | cons ls rest =>
        cases rest with
        | cons _ _ => simp
        | nil =>
          simp [show ¬(0 + 1 > 1) by decide]
          exact ⟨fun h1 => ⟨k0, ct0, ⟨rfl, rfl⟩, h1⟩, fun ⟨_, _, ⟨_, rfl⟩, h1⟩ => h1⟩

/-- One `β`-step under a spine of further arguments, as untyped computation. -/
theorem rawConv_mkApps_lam_beta {T : TCtx} {Γ : LCtx} {ty b a : Expr} (rest : List Expr) :
    RawConv T Γ (Expr.mkApps (.lam ty b) (a :: rest)) (Expr.mkApps (Expr.inst1 b a) rest) := by
  have hcongr : ∀ (xs : List Expr) (f₁ f₂ : Expr),
      RawConv T Γ f₁ f₂ → RawConv T Γ (Expr.mkApps f₁ xs) (Expr.mkApps f₂ xs) := by
    intro xs
    induction xs with
    | nil => exact fun _ _ hf => hf
    | cons x xs ih => exact fun f₁ f₂ hf => ih (.app f₁ x) (.app f₂ x) (.congApp hf .refl)
  exact hcongr rest _ _ .beta

private theorem strictlyIncreasingIds_gt :
    ∀ (prev : Nat) (xs : List Nat), strictlyIncreasingIds prev xs = true → ∀ x ∈ xs, prev < x
  | _, [], _, _, h => nomatch h
  | prev, y :: ys, h, x, hx => by
    simp only [strictlyIncreasingIds, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact Nat.lt_trans h.1 (strictlyIncreasingIds_gt y ys h.2 x hmem)

private theorem strictlyIncreasingIds_nodup :
    ∀ (prev : Nat) (xs : List Nat), strictlyIncreasingIds prev xs = true → xs.Nodup
  | _, [], _ => List.nodup_nil
  | prev, y :: ys, h => by
    simp only [strictlyIncreasingIds, Bool.and_eq_true, decide_eq_true_eq] at h
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, strictlyIncreasingIds_nodup y ys h.2⟩
    have hlt := strictlyIncreasingIds_gt y ys h.2 y hmem
    omega

private theorem analyzeCtorsLinear_names (indId ni : Nat) (lvls : List Level) (ps : List (Nat × Expr)) :
    ∀ (cs : List (Nat × Expr)) (fresh : Nat) (cas : List CtorAn) (fr' : Nat) (stss : List (List (List Nat))),
      analyzeCtorsLinear indId ni lvls ps cs fresh = some (cas, fr', stss) →
      cas.map (·.name) = cs.map (·.1)
  | [], fresh, cas, fr', stss, h => by
    simp only [analyzeCtorsLinear, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | (cname, cty) :: cs, fresh, cas, fr', stss, h => by
    simp only [analyzeCtorsLinear, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, fr1, st⟩, h1, ⟨as, fr2, sts⟩, h2, h3⟩ := h
    cases h3
    have hnm : a.name = cname := by
      unfold analyzeCtorLinear at h1
      cases hopen1 : Expr.openPis ps.length 0 cty with
      | none => simp [hopen1] at h1
      | some p1 =>
        simp only [hopen1, Option.bind_eq_bind, Option.bind_some, guard, Option.pure_def] at h1
        split at h1
        · cases hopen2 : Expr.openPis p1.2.piArity fresh p1.2 with
          | none => simp [hopen2] at h1
          | some p2 =>
            simp only [hopen2, Option.bind_some] at h1
            cases hks : checkCtorFieldsLinear indId ni lvls (fvars ps) p2.1 (fresh + p2.1.length) with
            | none => simp [hks] at h1
            | some p3 =>
              simp only [hks, Option.bind_some] at h1
              cases hga : Expr.getAppFnArgs p2.2 with
              | mk fn args =>
                rw [hga] at h1
                cases fn with
                | const c us =>
                  simp only at h1
                  split at h1
                  · split at h1
                    · simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h1
                      obtain ⟨rfl, _, _⟩ := h1; rfl
                    · simp [failure, Alternative.failure] at h1
                  · simp [failure, Alternative.failure] at h1
                | _ => simp at h1
        · simp [failure, Alternative.failure] at h1
    simp [hnm, analyzeCtorsLinear_names indId ni lvls ps cs fr1 as fr2 sts h2]

private theorem allocate_map_snd {α : Type} :
    ∀ (xs : List α) (fresh : Nat), (allocate xs fresh).1.map (·.2) = xs
  | [], _ => rfl
  | x :: xs, fresh => by simp [allocate, allocate_map_snd xs (fresh + 1)]

private theorem allocate_length {α : Type} (xs : List α) (fresh : Nat) :
    (allocate xs fresh).1.length = xs.length := by
  have h := congrArg List.length (allocate_map_snd xs fresh)
  simpa using h

private theorem mem_of_mem_zipIdx {α : Type} :
    ∀ (xs : List α) (i : Nat) {x : α} {k : Nat}, (x, k) ∈ xs.zipIdx i → x ∈ xs
  | [], _, _, _, h => by simp [List.zipIdx] at h
  | y :: ys, i, x, k, h => by
    simp only [List.zipIdx, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | htl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (mem_of_mem_zipIdx ys (i + 1) htl)

private theorem list_find?_of_map_nodup {α β : Type} [BEq β] [LawfulBEq β]
    (f : α → β) : ∀ (xs : List α) (r : Nat) (hr : r < xs.length),
      (xs.map f).Nodup →
      xs.find? (fun x => f x == f (xs[r]'hr)) = some (xs[r]'hr)
  | [], _, hr, _ => absurd hr (Nat.not_lt_zero _)
  | x :: xs, 0, _, _ => by simp [List.find?]
  | x :: xs, r + 1, hr, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hne : f x ≠ f (xs[r]'(Nat.lt_of_succ_lt_succ hr)) := by
      intro heq
      exact hnd.1 (heq ▸ List.mem_map_of_mem (List.getElem_mem (Nat.lt_of_succ_lt_succ hr)))
    have hbeq : (f x == f (xs[r]'(Nat.lt_of_succ_lt_succ hr))) = false := by
      rw [beq_eq_false_iff_ne]; exact hne
    simp only [List.find?, List.getElem_cons_succ, hbeq]
    exact list_find?_of_map_nodup f xs r (Nat.lt_of_succ_lt_succ hr) hnd.2

private theorem list_find?_append_tail {α : Type} (p : α → Bool) :
    ∀ (xs ys : List α), (∀ x ∈ xs, p x = false) → (xs ++ ys).find? p = ys.find? p
  | [], ys, _ => rfl
  | x :: xs, ys, hall => by
    simp only [List.cons_append, List.find?, hall x List.mem_cons_self]
    exact list_find?_append_tail p xs ys (fun y hy => hall y (List.mem_cons_of_mem _ hy))

/-- **Soundness Theorem #3 (`recursorSynth_iota_sound` — Full Emitted-Environment Synthesis):**
From `checkCustomInductive blk cert = some (entries, steps)` alone (with zero assumed `hRecFind`,
`hRecKind`, or `hRule` hypotheses), proves:
1. `entries = emitBlock blk ⟨steps, cert.fieldLvls⟩ a` contains the actual synthesized recursor
   `recEntry` (`recEntry.name = t.recName`, `recEntry.kind = .recursor ri`) and
   `env' = { env with consts := entries ++ env.consts }` resolves `env'.find? t.recName = some recEntry`;
2. `ri.rules` has length `t.ctors.length`, and every rule `rr = ri.rules[r]` matches the `r`-th
   analyzed constructor `ca` (`rr.ctor = ca.name`, `rr.nfields = ca.fields.length`), carries the
   EXACT canonical `Expr.mkLams (head ++ ca.fields) (Expr.mkApps (.fvar minorId) (fvars ca.fields ++ ihVals))`
   RHS synthesized by `emitBlock`, and is uniquely retrieved by `ri.rules.find? (·.ctor == rr.ctor)`;
3. with that emitted recursor and rule, the redex computes to the canonical reduct (`RawConv.iota`,
   whether or not it is typed), and at every type `A` of the redex the kernel equates the two
   (`DefEq.iota`). -/
theorem recursorSynth_iota_sound (env : Env) (blk : IndBlock) (cert : IndCert)
    (entries : List ConstInfo) (steps : List (List (List (List Nat))))
    (h : checkCustomInductive blk cert = some (entries, steps)) :
    ∃ (t : IndTypeDecl) (a : BlockAn) (recEntry : ConstInfo) (ri : RecInfo),
      blk.types = [t] ∧
      analyzeBlock env blk ⟨steps, cert.fieldLvls⟩ = some a ∧
      entries = emitBlock blk ⟨steps, cert.fieldLvls⟩ a ∧
      recEntry ∈ entries ∧
      recEntry.name = t.recName ∧
      recEntry.kind = .recursor ri ∧
      ri.ind = t.name ∧
      ri.nparams = blk.nparams ∧
      ri.nmotives = 1 ∧
      ri.nminors = t.ctors.length ∧
      ri.rules.length = t.ctors.length ∧
      (let env' : Env := { env with consts := entries ++ env.consts }
       env'.find? t.recName = some recEntry ∧
       ∀ (r : Nat) (hr : r < ri.rules.length),
         let rr := ri.rules[r]
         ∃ (ca : CtorAn) (minorId : Nat) (head : List (Nat × Expr)) (ihVals : List Expr),
           rr.ctor = ca.name ∧
           rr.nfields = ca.fields.length ∧
           rr.rhs = Expr.mkLams (head ++ ca.fields)
             (Expr.mkApps (.fvar minorId) (fvars ca.fields ++ ihVals)) ∧
           ri.rules.find? (fun rule => rule.ctor == rr.ctor) = some rr ∧
           ∀ (lps : List Nat) (Γ : LCtx) (us cus : List Level) (pre cargs extra : List Expr),
             us.length = recEntry.lparams.length →
             pre.length = ri.nparams + ri.nmotives + ri.nminors + ri.nindices →
             cargs.length = ri.nparams + rr.nfields →
             let redex := Expr.mkApps (.const t.recName us)
               (pre ++ [Expr.mkApps (.const rr.ctor cus) cargs] ++ extra)
             let reduct := Expr.mkApps (rr.rhs.instLevels recEntry.lparams us)
               (pre.take (ri.nparams + ri.nmotives + ri.nminors) ++
                 cargs.drop ri.nparams ++ extra)
             RawConv ⟨env', lps⟩ Γ redex reduct ∧
               ∀ A, HasType ⟨env', lps⟩ Γ redex A → DefEq ⟨env', lps⟩ Γ redex reduct A) := by
  have hSynth := inductiveCheck_strict_positivity_sound env blk cert entries steps h
  -- Extract the exact analyzed block `a` and `customIdsValid t` from `checkCustomInductive`:
  have hExtract : ∃ (t : IndTypeDecl) (fls : List (List Level)) (ps idx : List (Nat × Expr))
      (level : Level) (cas : List CtorAn) (fresh : Nat) (stss : List (List (List Nat))),
      blk.types = [t] ∧ cert.fieldLvls = [fls] ∧ steps = [stss] ∧
      customIdsValid t = true ∧
      cas.map (·.name) = t.ctors.map (·.1) ∧
      analyzeBlock env blk ⟨steps, cert.fieldLvls⟩ = some ⟨ps, level, [⟨t, idx, level, cas⟩], fresh⟩ ∧
      entries = emitBlock blk ⟨steps, cert.fieldLvls⟩ ⟨ps, level, [⟨t, idx, level, cas⟩], fresh⟩ := by
    unfold checkCustomInductive at h
    cases hTys : blk.types with
    | nil => simp [hTys] at h
    | cons t ts =>
      cases ts with
      | cons _ _ => simp [hTys] at h
      | nil =>
        cases hFls : cert.fieldLvls with
        | nil => simp [hTys, hFls] at h
        | cons fls restFls =>
          cases restFls with
          | cons _ _ => simp [hTys, hFls] at h
          | nil =>
            simp only [hTys, hFls, Option.bind_eq_bind, guard, Option.pure_def] at h
            by_cases hIds : customIdsValid t = true
            · simp only [hIds, ↓reduceIte, Option.bind_some] at h
              by_cases hLps : blk.lparams.all (fun p => p == 0 || p == 1 || p == 2) = true
              · simp only [hLps, ↓reduceIte, Option.bind_some] at h
                cases hOpen0 : Expr.openPis blk.nparams 0 t.type with
                | none => simp [hOpen0] at h
                | some p0 =>
                  rcases p0 with ⟨ps, rest0⟩
                  have hPsLen : ps.length = blk.nparams := openPis_length blk.nparams 0 t.type ps rest0 hOpen0
                  simp only [hOpen0, Option.bind_some] at h
                  cases hOpenIdx : Expr.openPis rest0.piArity blk.nparams rest0 with
                  | none => simp [hOpenIdx] at h
                  | some p1 =>
                    rcases p1 with ⟨idx, s⟩
                    simp only [hOpenIdx, Option.bind_some] at h
                    cases s with
                    | sort level =>
                      by_cases hLvlOk : swarLevelOk level = true
                      · simp only [hLvlOk, ↓reduceIte, Option.bind_some] at h
                        cases hCtors : analyzeCtorsLinear t.name idx.length (blk.lparams.map Level.param)
                            ps t.ctors (blk.nparams + idx.length) with
                        | none => simp [hCtors] at h
                        | some p2 =>
                          rcases p2 with ⟨cas, fresh, stss⟩
                          simp only [hCtors, Option.bind_some] at h
                          by_cases hLenEq : cas.length = fls.length
                          · simp only [hLenEq, ↓reduceIte, Option.bind_some] at h
                            by_cases hFitAll : (cas.zip fls).all (fun cl =>
                                cl.1.fields.length == cl.2.length &&
                                cl.2.all swarLevelOk &&
                                swarFieldsFit level cl.2) = true
                            · simp only [hFitAll, ↓reduceIte, Option.bind_some, Option.some.injEq,
                                Prod.mk.injEq] at h
                              obtain ⟨rfl, rfl⟩ := h
                              have hNames := analyzeCtorsLinear_names t.name idx.length
                                (blk.lparams.map Level.param) ps t.ctors (blk.nparams + idx.length)
                                cas fresh stss hCtors
                              have hAn : analyzeBlock env blk ⟨[stss], [fls]⟩ =
                                  some ⟨ps, level, [⟨t, idx, level, cas⟩], fresh⟩ := by
                                have hOpenTypes : openTypes ps [t] blk.nparams =
                                    some ([(idx, level)], blk.nparams + idx.length) := by
                                  simp [openTypes, guard, hPsLen, hOpen0, hOpenIdx]
                                have hCtorSnd := analyzeCtorsLinear_sound_analyzeCtors env t.name idx.length
                                  (blk.lparams.map Level.param) ps t.ctors (blk.nparams + idx.length)
                                  cas fresh stss hCtors
                                have hFitKernel : (cas.zip fls).all (fun cl =>
                                    decide (cl.1.fields.length = cl.2.length) && fieldsFit level cl.2) = true := by
                                  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hFitAll ⊢
                                  intro cl hcl
                                  obtain ⟨⟨hlen, hlsOk⟩, hswFit⟩ := hFitAll cl hcl
                                  exact ⟨hlen, (swarFieldsFit_eq_fieldsFit level cl.2 hLvlOk
                                    (List.all_eq_true.2 hlsOk)).symm.trans hswFit⟩
                                unfold analyzeBlock
                                simp [hTys, guard, hOpen0, hOpenTypes, Level.equiv_refl, analyzeTypes, hCtorSnd,
                                  hLenEq, hFitKernel]
                              exact ⟨t, fls, ps, idx, level, cas, fresh, stss, rfl, rfl, rfl,
                                hIds, hNames, hAn, rfl⟩
                            · simp only [hFitAll] at h; cases h
                          · simp only [hLenEq] at h; cases h
                      · simp only [hLvlOk] at h; cases h
                    | _ => simp at h
              · simp only [hLps] at h; cases h
            · simp only [hIds] at h; cases h
  obtain ⟨t, fls, ps, idx, level, cas, fresh, stss, hTys, hFls, hSt, hIds, hCasNames, hAn, hEnt⟩ := hExtract
  let a : BlockAn := ⟨ps, level, [⟨t, idx, level, cas⟩], fresh⟩
  let cert' : IndCert := ⟨steps, cert.fieldLvls⟩
  -- Unfold `emitBlock` on the single-type block `a`:
  let lvls := blk.lparams.map Level.param
  let ctorsAll := cas
  let smallOnly := smallOnlyOf blk cert'
  let u := blk.lparams.foldl (· + ·) 0 + 1
  let recLps := if smallOnly then blk.lparams else u :: blk.lparams
  let recLvls := recLps.map Level.param
  let elimSort : Expr := .sort (if smallOnly then .zero else .param u)
  let majorsP := allocate ([⟨t, idx, level, cas⟩] : List TypeAn) fresh
  let majors := majorsP.1
  let fresh1 := majorsP.2
  let motivesP := allocate ([⟨t, idx, level, cas⟩] : List TypeAn) fresh1
  let motives := motivesP.1
  let fresh2 := motivesP.2
  let motiveOf : Nat → Expr := fun m => (motives[m]?.map (fun p => Expr.fvar p.1)).getD (.bvar 0)
  let majorTy : TypeAn → Expr := fun ta =>
    Expr.mkApps (.const ta.decl.name lvls) (fvars ps ++ fvars ta.idx)
  let motiveTel := (motives.zip majors).map (fun mm =>
    let ta := mm.1.2
    (mm.1.1, Expr.mkPis (ta.idx ++ [(mm.2.1, majorTy ta)]) elimSort))
  let numRec := ctorsAll.foldl (fun n c => n + (c.kinds.filter (· != .plain)).length) 0
  let ihP := allocate (List.replicate numRec ()) fresh2
  let ihIdsFlat := ihP.1
  let fresh3 := ihP.2
  let minorP := allocate ctorsAll fresh3
  let minorIds := minorP.1
  let tyOfCtor : Nat → Nat := fun k =>
    ((([⟨t, idx, level, cas⟩] : List TypeAn).zipIdx.find? (fun ti => ti.1.ctors.any (·.name == k))).map (·.2)).getD 0
  let ihIdsPer := emitBlock.splitIhs ctorsAll (ihIdsFlat.map (·.1))
  let minorData := (minorIds.zip ihIdsPer).map (fun mi =>
    let c := mi.1.2
    let (ty, ihs) := minorOf lvls ps motiveOf (motiveOf (tyOfCtor c.name)) c mi.2
    (mi.1.1, c, ty, ihs))
  let minorTel := minorData.map (fun d => (d.1, d.2.2.1))
  let head := ps ++ motiveTel ++ minorTel
  let recOf : Nat → Nat := fun m => ((([⟨t, idx, level, cas⟩] : List TypeAn)[m]?).map (·.decl.recName)).getD 0
  let mkRule (d : Nat × CtorAn × Expr × List (Nat × Expr)) : RecRule :=
    let (minorId, c, _, ihs) := d
    let recs := (c.fields.zip c.kinds).filterMap (fun fk =>
      match fk.2 with
      | .recur m ys idx' => some (fk.1.1, m, ys, idx')
      | .plain => none)
    let ihVals := (ihs.zip recs).map (fun ir =>
      let (_, f, m, ys, idx') := ir
      Expr.mkLams ys (Expr.mkApps (.const (recOf m) recLvls)
        (fvars head ++ idx' ++ [Expr.mkApps (.fvar f) (fvars ys)])))
    ⟨c.name, c.fields.length,
      Expr.mkLams (head ++ c.fields) (Expr.mkApps (.fvar minorId) (fvars c.fields ++ ihVals))⟩
  have hSplitLen : ∀ cs ids, (emitBlock.splitIhs cs ids).length = cs.length := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons _ cs' ihc => intro ids; simp [emitBlock.splitIhs, ihc]
  have hMinorIdsLen : minorIds.length = cas.length := allocate_length cas fresh3
  have hIhPerLen : ihIdsPer.length = cas.length := hSplitLen cas (ihIdsFlat.map (·.1))
  have hMinorDataLen : minorData.length = cas.length := by
    simp [minorData, List.length_zip, hMinorIdsLen, hIhPerLen]
  have hCasLen : cas.length = t.ctors.length := by
    have := congrArg List.length hCasNames; simpa using this
  have hTyOfCtor0 : ∀ d ∈ minorData, (tyOfCtor d.2.1.name == 0) = true := by
    intro d _
    dsimp only [tyOfCtor, List.zipIdx, List.find?]
    cases hAny : cas.any (fun x => x.name == d.2.1.name) <;> simp
  have hRulesEq : (minorData.filter (fun d => tyOfCtor d.2.1.name == 0)).map mkRule = minorData.map mkRule := by
    have hFilt : minorData.filter (fun d => tyOfCtor d.2.1.name == 0) = minorData :=
      List.filter_eq_self.mpr hTyOfCtor0
    rw [hFilt]
  let rules := minorData.map mkRule
  let ri : RecInfo := ⟨t.name, blk.nparams, 1, cas.length, idx.length, rules, !smallOnly⟩
  let major := majors[0]?.map (·.1) |>.getD 0
  let recTy := Expr.mkPis (head ++ idx ++ [(major, majorTy ⟨t, idx, level, cas⟩)])
    (Expr.mkApps (motiveOf 0) (fvars idx ++ [.fvar major]))
  let recEntry : ConstInfo := ⟨t.recName, recLps, recTy, .recursor ri⟩
  let indInfo : IndInfo :=
    ⟨blk.nparams, idx.length, cas.map (·.name), blk.types.map (·.name),
      ctorsAll.any (fun c => c.kinds.any (· != .plain)), level,
      match (generalizing := false) cas, (cert'.fieldLvls[0]?).getD [] with
      | [_], [ls] => ls.map Level.isZero
      | _, _ => []⟩
  let indEntry : ConstInfo := ⟨t.name, blk.lparams, t.type, .induct indInfo⟩
  let ctorEntries : List ConstInfo := cas.zipIdx.map (fun ci =>
    ⟨ci.1.name, blk.lparams, ci.1.type, .ctor t.name ci.2 blk.nparams ci.1.fields.length⟩)
  have hEntriesShape : entries = (indEntry :: ctorEntries) ++ [recEntry] := by
    rw [hEnt]
    unfold emitBlock
    simp only [List.zipIdx, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change indEntry :: ctorEntries ++ [⟨t.recName, recLps, recTy,
      .recursor ⟨t.name, blk.nparams, 1, cas.length, idx.length,
        (minorData.filter (fun d => tyOfCtor d.2.1.name == 0)).map mkRule, !smallOnly⟩⟩] =
      indEntry :: ctorEntries ++ [recEntry]
    rw [hRulesEq]
  -- Extract strict monotonicity from `customIdsValid t = true`:
  simp only [customIdsValid, Bool.and_eq_true, decide_eq_true_eq, strictlyIncreasingIds] at hIds
  obtain ⟨_, hNameLtRec, hRecLtCtors⟩ := hIds
  have hCtorGtRec : ∀ nm ∈ t.ctors.map (·.1), t.recName < nm :=
    strictlyIncreasingIds_gt t.recName (t.ctors.map (·.1)) hRecLtCtors
  have hCtorsNodup : (t.ctors.map (·.1)).Nodup :=
    strictlyIncreasingIds_nodup t.recName (t.ctors.map (·.1)) hRecLtCtors
  -- Prove `env'.find? t.recName = some recEntry`:
  let env' : Env := { env with consts := entries ++ env.consts }
  have hRecFind : env'.find? t.recName = some recEntry := by
    dsimp only [env', Env.find?]
    rw [hEntriesShape, List.append_assoc, List.cons_append]
    have hPreFalse : ∀ ci ∈ (indEntry :: ctorEntries), (ci.name == t.recName) = false := by
      intro ci hci
      rw [beq_eq_false_iff_ne]
      rcases List.mem_cons.mp hci with rfl | hcm
      · dsimp only [indEntry]; omega
      · obtain ⟨⟨c, k⟩, hmem, rfl⟩ := List.mem_map.mp hcm
        have hcmem : c ∈ cas := mem_of_mem_zipIdx cas 0 hmem
        have hnmMem : c.name ∈ t.ctors.map (·.1) := hCasNames ▸ List.mem_map_of_mem hcmem
        have hlt := hCtorGtRec c.name hnmMem
        dsimp only; omega
    have hSkip := list_find?_append_tail (fun ci : ConstInfo => ci.name == t.recName)
      (indEntry :: ctorEntries) (recEntry :: env.consts) hPreFalse
    simp only [List.cons_append] at hSkip
    simp only [List.singleton_append]
    rw [hSkip]
    simp [List.find?, recEntry]
  -- Prove `ri.rules.map (·.ctor) = t.ctors.map (·.1)` (hence `Nodup`):
  have hRuleCtors : rules.map (·.ctor) = cas.map (·.name) := by
    have hZipFst : (minorIds.zip ihIdsPer).map Prod.fst = minorIds :=
      List.map_fst_zip (by omega)
    have hZipSnd : (minorIds.zip ihIdsPer).map (fun mi => mi.1.2) = cas := by
      have h1 : (minorIds.zip ihIdsPer).map (fun mi => mi.1.2) =
          ((minorIds.zip ihIdsPer).map Prod.fst).map Prod.snd := by
        rw [List.map_map]; rfl
      rw [h1, hZipFst]
      exact allocate_map_snd cas fresh3
    have hMapName := congrArg (List.map CtorAn.name) hZipSnd
    rw [List.map_map] at hMapName
    dsimp only [rules, minorData, mkRule]
    rw [List.map_map, List.map_map]
    exact hMapName
  have hRulesNodup : (rules.map (·.ctor)).Nodup := by
    rw [hRuleCtors, hCasNames]; exact hCtorsNodup
  refine ⟨t, a, recEntry, ri, hTys, hAn, hEnt,
    by rw [hEntriesShape]; simp, rfl, rfl, rfl, rfl, rfl, hCasLen,
    by simp [ri, rules, hMinorDataLen, hCasLen], hRecFind, ?_⟩
  intro r hr
  have hrM : r < minorData.length := by simpa [ri, rules] using hr
  let d := minorData[r]'hrM
  have hrrEq : ri.rules[r]'hr = mkRule d := by
    simp [ri, rules, d]
  have hRuleFind : ri.rules.find? (fun rule => rule.ctor == (ri.rules[r]'hr).ctor) = some (ri.rules[r]'hr) :=
    list_find?_of_map_nodup RecRule.ctor rules r hr hRulesNodup
  let recs := (d.2.1.fields.zip d.2.1.kinds).filterMap (fun fk =>
    match fk.2 with
    | .recur m ys idx' => some (fk.1.1, m, ys, idx')
    | .plain => none)
  let ihVals := (d.2.2.2.zip recs).map (fun ir =>
    let (_, f, m, ys, idx') := ir
    Expr.mkLams ys (Expr.mkApps (.const (recOf m) recLvls)
      (fvars head ++ idx' ++ [Expr.mkApps (.fvar f) (fvars ys)])))
  refine ⟨d.2.1, d.1, head, ihVals, by rw [hrrEq], by rw [hrrEq], by rw [hrrEq], hRuleFind, ?_⟩
  intro lps Γ us cus pre cargs extra hUsLen hPreLen hCargsLen
  have hRecInfo : env'.recInfo? t.recName = some (recEntry.lparams, ri) := by
    unfold Env.recInfo?
    rw [hRecFind]
  exact ⟨.iota hRecInfo hRuleFind hUsLen hPreLen hCargsLen,
    fun _ hA => .iota hRecInfo hRuleFind hUsLen hPreLen hCargsLen hA⟩

/-- **Mutant-RHS Negative Tooth (`tooth_mutated_recursor_rhs_rejected`):**
For a valid custom inductive (`CustomNat`), mutating the emitted `RecRule.rhs` to any distinct
expression `badRhs` provably disagrees with the unique rule synthesized by `checkCustomInductive`,
confirming `recursorSynth_iota_sound` binds the actual emitted rule rather than an arbitrary `hRule`. -/
theorem tooth_mutated_recursor_rhs_rejected (env : Env) :
    let natId  := customIndConstIdBase + 40
    let recId  := customIndConstIdBase + 41
    let zeroId := customIndConstIdBase + 42
    let succId := customIndConstIdBase + 43
    let blk : IndBlock :=
      ⟨[], 0, [⟨natId, .sort (.succ .zero),
        [(zeroId, .const natId []),
         (succId, .forallE (.const natId []) (.const natId []))],
        recId⟩]⟩
    let cert : IndCert := ⟨[], [[[], [.succ .zero]]]⟩
    ∃ entries steps t a recEntry ri,
      checkCustomInductive blk cert = some (entries, steps) ∧
      blk.types = [t] ∧
      analyzeBlock env blk ⟨steps, cert.fieldLvls⟩ = some a ∧
      recEntry ∈ entries ∧
      recEntry.kind = .recursor ri ∧
      ∀ (hr : 0 < ri.rules.length) (badRhs : Expr),
        badRhs ≠ (ri.rules[0]'hr).rhs →
        ri.rules.find? (fun r => r.ctor == zeroId) ≠ some ⟨zeroId, 0, badRhs⟩ := by
  intro natId recId zeroId succId blk cert
  have hOk : checkCustomInductive blk cert =
      some (emitBlock blk ⟨[[[], [[]]]], [[[], [.succ .zero]]]⟩
        ⟨[], .succ .zero,
          [⟨⟨natId, .sort (.succ .zero),
            [(zeroId, .const natId []), (succId, .forallE (.const natId []) (.const natId []))], recId⟩,
            [], .succ .zero,
            [⟨zeroId, .const natId [], [], [], []⟩,
             ⟨succId, .forallE (.const natId []) (.const natId []), [(0, .const natId [])], [.recur 0 [] []], []⟩]⟩],
          1⟩,
        [[[], [[]]]]) := by decide
  obtain ⟨t, a, recEntry, ri, hTys, hAn, hEnt, hMem, hName, hKind, _, _, _, _, hLen, _, hRules⟩ :=
    recursorSynth_iota_sound env blk cert _ _ hOk
  refine ⟨_, _, t, a, recEntry, ri, hOk, hTys, hAn, hMem, hKind, ?_⟩
  intro hr badRhs hne hBad
  obtain ⟨_, _, _, _, _, _, _, hFind0, _⟩ := hRules 0 hr
  have hZero : (ri.rules[0]'hr).ctor = zeroId := by
    have hEqRec : recEntry =
        (emitBlock blk ⟨[[[], [[]]]], [[[], [.succ .zero]]]⟩
          ⟨[], .succ .zero,
            [⟨⟨natId, .sort (.succ .zero),
              [(zeroId, .const natId []), (succId, .forallE (.const natId []) (.const natId []))], recId⟩,
              [], .succ .zero,
              [⟨zeroId, .const natId [], [], [], []⟩,
               ⟨succId, .forallE (.const natId []) (.const natId []), [(0, .const natId [])], [.recur 0 [] []], []⟩]⟩],
            1⟩)[3]'(by decide) := by
      have htEq : t.recName = recId := by
        simp only [blk, List.cons.injEq, and_true] at hTys
        rw [← hTys]
      rw [htEq] at hName
      change recEntry ∈
        (emitBlock blk ⟨[[[], [[]]]], [[[], [.succ .zero]]]⟩
          ⟨[], .succ .zero,
            [⟨⟨natId, .sort (.succ .zero),
              [(zeroId, .const natId []), (succId, .forallE (.const natId []) (.const natId []))], recId⟩,
              [], .succ .zero,
              [⟨zeroId, .const natId [], [], [], []⟩,
               ⟨succId, .forallE (.const natId []) (.const natId []), [(0, .const natId [])], [.recur 0 [] []], []⟩]⟩],
            1⟩) at hMem
      have hMem4 : recEntry = (emitBlock blk ⟨[[[], [[]]]], [[[], [.succ .zero]]]⟩
          ⟨[], .succ .zero,
            [⟨⟨natId, .sort (.succ .zero),
              [(zeroId, .const natId []), (succId, .forallE (.const natId []) (.const natId []))], recId⟩,
              [], .succ .zero,
              [⟨zeroId, .const natId [], [], [], []⟩,
               ⟨succId, .forallE (.const natId []) (.const natId []), [(0, .const natId [])], [.recur 0 [] []], []⟩]⟩],
            1⟩)[0]'(by decide) ∨
        recEntry = (emitBlock blk ⟨[[[], [[]]]], [[[], [.succ .zero]]]⟩
          ⟨[], .succ .zero,
            [⟨⟨natId, .sort (.succ .zero),
              [(zeroId, .const natId []), (succId, .forallE (.const natId []) (.const natId []))], recId⟩,
              [], .succ .zero,
              [⟨zeroId, .const natId [], [], [], []⟩,
               ⟨succId, .forallE (.const natId []) (.const natId []), [(0, .const natId [])], [.recur 0 [] []], []⟩]⟩],
            1⟩)[1]'(by decide) ∨
        recEntry = (emitBlock blk ⟨[[[], [[]]]], [[[], [.succ .zero]]]⟩
          ⟨[], .succ .zero,
            [⟨⟨natId, .sort (.succ .zero),
              [(zeroId, .const natId []), (succId, .forallE (.const natId []) (.const natId []))], recId⟩,
              [], .succ .zero,
              [⟨zeroId, .const natId [], [], [], []⟩,
               ⟨succId, .forallE (.const natId []) (.const natId []), [(0, .const natId [])], [.recur 0 [] []], []⟩]⟩],
            1⟩)[2]'(by decide) ∨
        recEntry = (emitBlock blk ⟨[[[], [[]]]], [[[], [.succ .zero]]]⟩
          ⟨[], .succ .zero,
            [⟨⟨natId, .sort (.succ .zero),
              [(zeroId, .const natId []), (succId, .forallE (.const natId []) (.const natId []))], recId⟩,
              [], .succ .zero,
              [⟨zeroId, .const natId [], [], [], []⟩,
               ⟨succId, .forallE (.const natId []) (.const natId []), [(0, .const natId [])], [.recur 0 [] []], []⟩]⟩],
            1⟩)[3]'(by decide) := by
        obtain ⟨idxE, hIdxLt, hIdxEq⟩ := List.getElem_of_mem hMem
        have hLen4 : (emitBlock blk ⟨[[[], [[]]]], [[[], [.succ .zero]]]⟩
          ⟨[], .succ .zero,
            [⟨⟨natId, .sort (.succ .zero),
              [(zeroId, .const natId []), (succId, .forallE (.const natId []) (.const natId []))], recId⟩,
              [], .succ .zero,
              [⟨zeroId, .const natId [], [], [], []⟩,
               ⟨succId, .forallE (.const natId []) (.const natId []), [(0, .const natId [])], [.recur 0 [] []], []⟩]⟩],
            1⟩).length = 4 := by decide
        rcases idxE with _ | _ | _ | _ | k
        · exact Or.inl hIdxEq.symm
        · exact Or.inr (Or.inl hIdxEq.symm)
        · exact Or.inr (Or.inr (Or.inl hIdxEq.symm))
        · exact Or.inr (Or.inr (Or.inr hIdxEq.symm))
        · omega
      rcases hMem4 with rfl | rfl | rfl | hEq3
      · exact absurd hName (by decide)
      · exact absurd hName (by decide)
      · exact absurd hName (by decide)
      · exact hEq3
    rw [hEqRec] at hKind
    let expectedRec : RecInfo := match (emitBlock blk ⟨[[[], [[]]]], [[[], [.succ .zero]]]⟩
        ⟨[], .succ .zero,
          [⟨⟨natId, .sort (.succ .zero),
            [(zeroId, .const natId []), (succId, .forallE (.const natId []) (.const natId []))], recId⟩,
            [], .succ .zero,
            [⟨zeroId, .const natId [], [], [], []⟩,
             ⟨succId, .forallE (.const natId []) (.const natId []), [(0, .const natId [])], [.recur 0 [] []], []⟩]⟩],
          1⟩)[3]'(by decide) with
      | ⟨_, _, _, .recursor r⟩ => r
      | _ => default
    have hRiEq : ri = expectedRec := by
      dsimp only [expectedRec]
      cases hk : (emitBlock blk ⟨[[[], [[]]]], [[[], [.succ .zero]]]⟩
        ⟨[], .succ .zero,
          [⟨⟨natId, .sort (.succ .zero),
            [(zeroId, .const natId []), (succId, .forallE (.const natId []) (.const natId []))], recId⟩,
            [], .succ .zero,
            [⟨zeroId, .const natId [], [], [], []⟩,
             ⟨succId, .forallE (.const natId []) (.const natId []), [(0, .const natId [])], [.recur 0 [] []], []⟩]⟩],
          1⟩)[3]'(by decide) with
      | mk nm lps ty kd =>
        rw [hk] at hKind
        cases kd <;> simp at hKind
        exact hKind.symm
    subst hRiEq
    exact (by decide : (expectedRec.rules[0]'(by decide)).ctor = zeroId)
  rw [hZero] at hFind0
  rw [hFind0] at hBad
  simp only [Option.some.injEq] at hBad
  exact hne (congrArg RecRule.rhs hBad).symm

/-! ## 3. Adversarial Negative Exploit Teeth (`#assert_std_axioms`) -/

section AdversarialTeeth

def customBadId     : Nat := customIndConstIdBase + 10
def customBadMkId   : Nat := customIndConstIdBase + 12
def customBadRecId  : Nat := customIndConstIdBase + 11

/-- Direct non-positive inductive `inductive Bad : Type 0 | mk : (Bad → False) → Bad`. -/
def badDirectBlk : IndBlock :=
  ⟨[], 0, [⟨customBadId, .sort (.succ .zero),
    [(customBadMkId, .forallE (.forallE (.const customBadId []) (.const 20 [])) (.const customBadId []))],
    customBadRecId⟩]⟩

/-- Definition-aliased non-positive inductive `inductive BadAlias : Type 0 | mk : Hide BadAlias → BadAlias`
where `Hide` (`const 50`) is `fun X : Type => X → False` in `PanZk.ZkLean.Teeth.E`. -/
def badAliasBlk : IndBlock :=
  ⟨[], 0, [⟨customBadId, .sort (.succ .zero),
    [(customBadMkId, .forallE (.app (.const 50 []) (.const customBadId [])) (.const customBadId []))],
    customBadRecId⟩]⟩

/-- **Adversarial Negative Tooth #1 (`tooth_nonpositive_inductive_bad_rejected`):**
1. Direct `inductive Bad : Type 0 | mk : (Bad → False) → Bad` is unconditionally rejected by
   `checkCustomInductive` and by `synthBlock` for every `IndCert`.
2. Definition-aliased `inductive BadAlias : Type 0 | mk : Hide BadAlias → BadAlias` is
   unconditionally rejected by `checkCustomInductive` for every `IndCert`.
3. **Why this check is load-bearing:** Admitting unchecked `Bad` with naive `Bad.mk` and `Bad.rec`
   into `PanZk.ZkLean.Teeth.E` constructs a closed term inhabiting `False` (`const 20`) in 3 lines. -/
theorem tooth_nonpositive_inductive_bad_rejected (env : Env) (cert : IndCert) :
    checkCustomInductive badDirectBlk cert = none ∧
    synthBlock env badDirectBlk cert = none ∧
    checkCustomInductive badAliasBlk cert = none ∧
    (let badTy : Expr := .const customBadId []
     let falseTy : Expr := .const 20 []
     let negBad : Expr := .forallE badTy falseTy
     -- Naive unchecked `Bad`, `Bad.mk : (Bad → False) → Bad`, `Bad.rec` (even with `Prop`-only motive `Bad → Prop`):
     let badOutRule : RecRule :=
       ⟨customBadMkId, 1,
         .lam (.forallE badTy (.sort .zero))
           (.lam (.forallE negBad negBad)
             (.lam negBad (.app (.bvar 1) (.bvar 0))))⟩
     let badRecTy : Expr :=
       .forallE (.forallE badTy (.sort .zero))
         (.forallE (.forallE negBad (.app (.bvar 1) (.app (.const customBadMkId []) (.bvar 0))))
           (.forallE badTy (.app (.bvar 2) (.bvar 0))))
     let badEnv : Env :=
       { PanZk.ZkLean.Teeth.E with
         consts :=
           ⟨customBadId, [], .sort (.succ .zero), .induct ⟨0, 0, [customBadMkId], [customBadId], true, .succ .zero, []⟩⟩ ::
           ⟨customBadMkId, [], .forallE negBad badTy, .ctor customBadId 0 0 1⟩ ::
           ⟨customBadRecId, [], badRecTy, .recursor ⟨customBadId, 0, 1, 1, 0, [badOutRule], false⟩⟩ ::
           PanZk.ZkLean.Teeth.E.consts }
     let outFn : Expr :=
       .app (.app (.const customBadRecId []) (.lam badTy negBad)) (.lam negBad (.bvar 0))
     let selfApp : Expr := .lam badTy (.app (.app outFn (.bvar 0)) (.bvar 0))
     let omegaTerm : Expr := .app (.const customBadMkId []) selfApp
     let pfFalse : Expr := .app selfApp omegaTerm
     HasType ⟨badEnv, []⟩ [] pfFalse falseTy) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold checkCustomInductive
    cases hfl : cert.fieldLvls with
    | nil => rfl
    | cons fls rest =>
      cases rest with
      | cons _ _ => rfl
      | nil => rfl
  · unfold synthBlock analyzeBlock
    cases hst : cert.steps with
    | nil => rfl
    | cons s0 ss =>
      cases s0 with
      | nil => rfl
      | cons c0 cs =>
        cases c0 with
        | nil => rfl
        | cons f0 fs =>
          cases f0 with
          | nil =>
            cases ss <;> cases cs <;> cases fs <;> rfl
          | cons n ns =>
            have hwh : whnfN env n (.forallE (.const customBadId []) (.const 20 [])) =
                .forallE (.const customBadId []) (.const 20 []) := by
              cases n <;> rfl
            have hCtorBad : ∀ fs, analyzeCtor env [customBadId] [0] [] [] 0 ((n :: ns) :: fs) 0
                (customBadMkId, .forallE (.forallE (.const customBadId []) (.const 20 [])) (.const customBadId [])) = none := by
              intro fs
              simp [analyzeCtor, Expr.openPis, Expr.piArity, fvars, kindsOf, posField, hwh,
                mentionsAny, Expr.consts]
            cases ss <;> cases cs <;>
              simp [badDirectBlk, guard, openTypes, Expr.openPis, Expr.piArity,
                analyzeTypes, analyzeCtors, hCtorBad]
  · unfold checkCustomInductive
    cases hfl : cert.fieldLvls with
    | nil => rfl
    | cons fls rest =>
      cases rest with
      | cons _ _ => rfl
      | nil => rfl
  · dsimp only
    let badTy : Expr := .const customBadId []
    let falseTy : Expr := .const 20 []
    let negBad : Expr := .forallE badTy falseTy
    let badOutRule : RecRule :=
      ⟨customBadMkId, 1,
        .lam (.forallE badTy (.sort .zero))
          (.lam (.forallE negBad negBad)
            (.lam negBad (.app (.bvar 1) (.bvar 0))))⟩
    let badRecTy : Expr :=
      .forallE (.forallE badTy (.sort .zero))
        (.forallE (.forallE negBad (.app (.bvar 1) (.app (.const customBadMkId []) (.bvar 0))))
          (.forallE badTy (.app (.bvar 2) (.bvar 0))))
    let badEnv : Env :=
      { PanZk.ZkLean.Teeth.E with
        consts :=
          ⟨customBadId, [], .sort (.succ .zero), .induct ⟨0, 0, [customBadMkId], [customBadId], true, .succ .zero, []⟩⟩ ::
          ⟨customBadMkId, [], .forallE negBad badTy, .ctor customBadId 0 0 1⟩ ::
          ⟨customBadRecId, [], badRecTy, .recursor ⟨customBadId, 0, 1, 1, 0, [badOutRule], false⟩⟩ ::
          PanZk.ZkLean.Teeth.E.consts }
    let T : TCtx := ⟨badEnv, []⟩
    let outFn : Expr := .app (.app (.const customBadRecId []) (.lam badTy negBad)) (.lam negBad (.bvar 0))
    let selfApp : Expr := .lam badTy (.app (.app outFn (.bvar 0)) (.bvar 0))
    let omegaTerm : Expr := .app (.const customBadMkId []) selfApp
    let pfFalse : Expr := .app selfApp omegaTerm
    exact hasType_of_search (T := T) (e := pfFalse) (A := falseTy) 25 (by decide +kernel)

def customPropBoolId   : Nat := customIndConstIdBase + 20
def customPropBoolRec  : Nat := customIndConstIdBase + 21
def customPropBoolTt   : Nat := customIndConstIdBase + 22
def customPropBoolFf   : Nat := customIndConstIdBase + 23

/-- Two-constructor `Prop` inductive `inductive PropBool : Prop | tt | ff`. -/
def propBoolBlk : IndBlock :=
  ⟨[], 0, [⟨customPropBoolId, .sort .zero,
    [(customPropBoolTt, .const customPropBoolId []),
     (customPropBoolFf, .const customPropBoolId [])],
    customPropBoolRec⟩]⟩

/-- **Adversarial Negative Tooth #2 (`tooth_prop_two_ctor_large_elim_rejected`):**
1. For `inductive PropBool : Prop | tt | ff`, `swarSmallOnlyOf propBoolBlk cert = true` holds for
   every `IndCert`, and `checkCustomInductive` never permits large elimination
   (`ri.largeElim = false ∧ ci.lparams = []`).
2. **Why this check is load-bearing:** If a large-eliminating `PropBool.rec` (eliminating into
   `Type 0` with `tt ↦ Nat.zero`, `ff ↦ Nat.succ Nat.zero`) IS admitted unchecked into `Teeth.E`,
   then `DefEq.proofIrrel` (`tt ≡ ff : PropBool`), congruence under the well-typed motive
   `fun _ => Nat`, and `DefEq.iota` derive the typed equation `Nat.zero ≡ Nat.succ Nat.zero : Nat`.
   Over `Teeth.E` that equation inhabits `False` (`tooth_fordism_data_witness_cannot_erase`). -/
theorem tooth_prop_two_ctor_large_elim_rejected (cert : IndCert) :
    swarSmallOnlyOf propBoolBlk cert = true ∧
    (∀ entries steps, checkCustomInductive propBoolBlk cert = some (entries, steps) →
      ∀ ci ∈ entries, ∀ ri : RecInfo, ci.kind = .recursor ri →
        ri.largeElim = false ∧ ci.lparams = []) ∧
    (let pbTy : Expr := .const customPropBoolId []
     let natT : Expr := .const 1 []
     let ruleTt : RecRule :=
       ⟨customPropBoolTt, 0,
         .lam (.forallE pbTy (.sort (.succ .zero))) (.lam natT (.lam natT (.bvar 1)))⟩
     let ruleFf : RecRule :=
       ⟨customPropBoolFf, 0,
         .lam (.forallE pbTy (.sort (.succ .zero))) (.lam natT (.lam natT (.bvar 0)))⟩
     let badRecTy : Expr :=
       .forallE (.forallE pbTy (.sort (.succ .zero)))
         (.forallE (.app (.bvar 0) (.const customPropBoolTt []))
           (.forallE (.app (.bvar 1) (.const customPropBoolFf []))
             (.forallE pbTy (.app (.bvar 3) (.bvar 0)))))
     let pbEnv : Env :=
       { PanZk.ZkLean.Teeth.E with
         consts :=
           ⟨customPropBoolId, [], .sort .zero, .induct ⟨0, 0, [customPropBoolTt, customPropBoolFf], [customPropBoolId], false, .zero, []⟩⟩ ::
           ⟨customPropBoolTt, [], pbTy, .ctor customPropBoolId 0 0 0⟩ ::
           ⟨customPropBoolFf, [], pbTy, .ctor customPropBoolId 1 0 0⟩ ::
           ⟨customPropBoolRec, [], badRecTy, .recursor ⟨customPropBoolId, 0, 1, 2, 0, [ruleTt, ruleFf], true⟩⟩ ::
           PanZk.ZkLean.Teeth.E.consts }
     -- `PropBool.rec (fun _ => Nat) 0 1 tt ≡ 0` and `≡ PropBool.rec (fun _ => Nat) 0 1 ff ≡ 1`.
     DefEq ⟨pbEnv, []⟩ [] (.const 2 []) (.app (.const 3 []) (.const 2 [])) natT) := by
  have hSmall : swarSmallOnlyOf propBoolBlk cert = true := by
    cases cert with
    | mk _ fl =>
      cases fl with
      | nil => rfl
      | cons _ _ => rfl
  refine ⟨hSmall, ?_, ?_⟩
  · intro entries steps h ci hci ri hk
    obtain ⟨hSwar, hRec⟩ := inductiveCheck_prop_large_elim_guard_sound PanZk.ZkLean.Teeth.E
      propBoolBlk cert entries steps h
    obtain ⟨hLE, hLP, _⟩ := hRec ci hci ri hk
    have hsm : smallOnlyOf propBoolBlk cert = true := hSwar.symm.trans hSmall
    rw [hsm] at hLE hLP
    exact ⟨hLE, hLP rfl⟩
  · dsimp only
    let pbTy : Expr := .const customPropBoolId []
    let natT : Expr := .const 1 []
    let ruleTt : RecRule :=
      ⟨customPropBoolTt, 0,
        .lam (.forallE pbTy (.sort (.succ .zero))) (.lam natT (.lam natT (.bvar 1)))⟩
    let ruleFf : RecRule :=
      ⟨customPropBoolFf, 0,
        .lam (.forallE pbTy (.sort (.succ .zero))) (.lam natT (.lam natT (.bvar 0)))⟩
    let badRecTy : Expr :=
      .forallE (.forallE pbTy (.sort (.succ .zero)))
        (.forallE (.app (.bvar 0) (.const customPropBoolTt []))
          (.forallE (.app (.bvar 1) (.const customPropBoolFf []))
            (.forallE pbTy (.app (.bvar 3) (.bvar 0)))))
    let pbEnv : Env :=
      { PanZk.ZkLean.Teeth.E with
        consts :=
          ⟨customPropBoolId, [], .sort .zero, .induct ⟨0, 0, [customPropBoolTt, customPropBoolFf], [customPropBoolId], false, .zero, []⟩⟩ ::
          ⟨customPropBoolTt, [], pbTy, .ctor customPropBoolId 0 0 0⟩ ::
          ⟨customPropBoolFf, [], pbTy, .ctor customPropBoolId 1 0 0⟩ ::
          ⟨customPropBoolRec, [], badRecTy, .recursor ⟨customPropBoolId, 0, 1, 2, 0, [ruleTt, ruleFf], true⟩⟩ ::
          PanZk.ZkLean.Teeth.E.consts }
    let T : TCtx := ⟨pbEnv, []⟩
    have hPbProp : HasType T [] pbTy (.sort .zero) := hasType_of_search 10 (by decide +kernel)
    have hTt : HasType T [] (.const customPropBoolTt []) pbTy := hasType_of_search 10 (by decide +kernel)
    have hFf : HasType T [] (.const customPropBoolFf []) pbTy := hasType_of_search 10 (by decide +kernel)
    have hPI : DefEq T [] (.const customPropBoolTt []) (.const customPropBoolFf []) pbTy :=
      DefEq.proofIrrel hPbProp hTt hFf
    let pre : List Expr := [.lam pbTy natT, .const 2 [], .app (.const 3 []) (.const 2 [])]
    let recApp (x : Expr) : Expr := .app (Expr.mkApps (.const customPropBoolRec []) pre) x
    -- `PropBool.rec (fun _ => Nat) 0 1 : PropBool → Nat`.
    have hRec : HasType T [] (Expr.mkApps (.const customPropBoolRec []) pre) (.forallE pbTy natT) :=
      hasType_of_search 25 (by decide +kernel)
    have hCong : DefEq T [] (recApp (.const customPropBoolTt [])) (recApp (.const customPropBoolFf []))
        natT := .congApp (.refl hRec) hPI
    let pbRecInfo : RecInfo := ⟨customPropBoolId, 0, 1, 2, 0, [ruleTt, ruleFf], true⟩
    have hIotaTt : DefEq T [] (recApp (.const customPropBoolTt []))
        (Expr.mkApps ruleTt.rhs pre) natT :=
      DefEq.iota (T := T) (r := customPropBoolRec) (us := []) (lps := []) (ri := pbRecInfo)
        (pre := pre) (k := customPropBoolTt) (cus := []) (cargs := []) (extra := []) (rule := ruleTt)
        (by decide +kernel) (by decide +kernel) rfl rfl rfl hCong.left
    have hIotaFf : DefEq T [] (recApp (.const customPropBoolFf []))
        (Expr.mkApps ruleFf.rhs pre) natT :=
      DefEq.iota (T := T) (r := customPropBoolRec) (us := []) (lps := []) (ri := pbRecInfo)
        (pre := pre) (k := customPropBoolFf) (cus := []) (cargs := []) (extra := []) (rule := ruleFf)
        (by decide +kernel) (by decide +kernel) rfl rfl rfl hCong.right
    have hBetaTt : DefEq T [] (Expr.mkApps ruleTt.rhs pre) (.const 2 []) natT :=
      defEq_of_search 20 (by decide +kernel)
    have hBetaFf : DefEq T [] (Expr.mkApps ruleFf.rhs pre) (.app (.const 3 []) (.const 2 [])) natT :=
      defEq_of_search 20 (by decide +kernel)
    exact .trans (.symm (.trans hIotaTt hBetaTt)) (.trans hCong (.trans hIotaFf hBetaFf))

def customBadUnivId  : Nat := customIndConstIdBase + 30
def customBadUnivRec : Nat := customIndConstIdBase + 31
def customBadUnivMk  : Nat := customIndConstIdBase + 32

/-- Universe-smuggling inductive `inductive BadUniv : Type 0 | mk : Type 1 → BadUniv`.
`Type 1 = Sort 2` has sort `Sort 3` (`u_field = 2` for `Type 0` field, `u_field = 3` for `Type 1` field);
either `u_field = 2` or `3` strictly exceeds `u_res = 1` (`Type 0`). -/
def badUnivBlk : IndBlock :=
  ⟨[], 0, [⟨customBadUnivId, .sort (.succ .zero),
    [(customBadUnivMk, .forallE (.sort (.succ (.succ .zero))) (.const customBadUnivId []))],
    customBadUnivRec⟩]⟩

/-- **Adversarial Negative Tooth #3 (`tooth_universe_bump_smuggling_rejected`):**
A `Type 1` (`Sort 2`, inferred sort `Sort 3`) or `Type 0` (`Sort 1`, inferred sort `Sort 2`) field
inside a `Type 0` (`Sort 1`) inductive is unconditionally rejected by:
1. 2-word 128-bit SWAR `swar128Leq` (`swar128Leq (Sort 2) (Sort 1) = false` & `swar128Leq (Sort 3) (Sort 1) = false`),
2. `swarFieldsFit`,
3. `checkCustomInductive` (for any field sort `u_field` with `2 ≤ u_field.eval (fun _ => 0)`), and
4. `PanZk.ZkLean.checkDecl` (for every `IndDeclCert`). -/
theorem tooth_universe_bump_smuggling_rejected (steps : List (List (List (List Nat)))) :
    swar128Leq (swar128OfLevel (.succ (.succ .zero))) (swar128OfLevel (.succ .zero)) = false ∧
    swar128Leq (swar128OfLevel (.succ (.succ (.succ .zero)))) (swar128OfLevel (.succ .zero)) = false ∧
    swarFieldsFit (.succ .zero) [.succ (.succ .zero)] = false ∧
    swarFieldsFit (.succ .zero) [.succ (.succ (.succ .zero))] = false ∧
    checkCustomInductive badUnivBlk ⟨steps, [[[.succ (.succ .zero)]]]⟩ = none ∧
    checkCustomInductive badUnivBlk ⟨steps, [[[.succ (.succ (.succ .zero))]]]⟩ = none ∧
    (∀ (uField : Level),
      swarLevelOk uField = true →
      2 ≤ uField.eval (fun _ => 0) →
      checkCustomInductive badUnivBlk ⟨steps, [[[uField]]]⟩ = none) := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl, ?_⟩
  intro uField hOk hGe
  have hNotLeq : Level.leq uField (.succ .zero) = false := by
    by_cases h : Level.leq uField (.succ .zero) = true
    · have h0 := (Level.leq_iff uField (.succ .zero)).1 h (fun _ => 0)
      simp [Level.eval] at h0; omega
    · exact Bool.eq_false_iff.2 h
  have hFitFalse : swarFieldsFit (.succ .zero) [uField] = false := by
    rw [swarFieldsFit_eq_fieldsFit (.succ .zero) [uField] (by decide) (by simp [hOk])]
    simp [fieldsFit, Level.isZero, Level.equiv, hNotLeq]
    decide
  unfold checkCustomInductive
  dsimp only [badUnivBlk]
  have h1 : customIdsValid ⟨customBadUnivId, .sort (.succ .zero),
      [(customBadUnivMk, .forallE (.sort (.succ (.succ .zero))) (.const customBadUnivId []))],
      customBadUnivRec⟩ = true := by decide
  have h2 : swarLevelOk (.succ .zero) = true := by decide
  have h3 : analyzeCtorsLinear customBadUnivId 0 [] []
      [(customBadUnivMk, .forallE (.sort (.succ (.succ .zero))) (.const customBadUnivId []))] 0 =
      some ([⟨customBadUnivMk, .forallE (.sort (.succ (.succ .zero))) (.const customBadUnivId []),
        [(0, .sort (.succ (.succ .zero)))], [.plain], []⟩], 1, [[[]]]) := by decide
  simp [guard, h1, h2, Expr.openPis, Expr.piArity, h3, hFitFalse]

end AdversarialTeeth

/-! ## 4. `SemDsl` Verified SWAR & `Prop`-Guard Micro-Regions + `zkLeanSemBook` Regions (`R_17 .. R_23`) -/

section SemDslMicroCircuits

private theorem evenMask60_eq_lit : evenMask60 = 0x003F03F03F03F03F#64 := by decide
private theorem borrowGuard60_eq_lit : borrowGuard60 = 0x0040040040040040#64 := by decide

/-- Modular 1-word (10×6-bit) SWAR `≤` check subroutine in `SemM`. -/
def swar60LeqCheckW (a b eMask bGuard : W .u64) : SemM Unit := do
  let aE ← a &&w eMask
  let bE ← b &&w eMask
  let bEG ← bE ||w bGuard
  let dE ← bEG -w aE
  let gE ← dE &&w bGuard
  requireEqW gE bGuard
  let aS ← shrW a 6
  let aO ← aS &&w eMask
  let bS ← shrW b 6
  let bO ← bS &&w eMask
  let bOG ← bO ||w bGuard
  let dO ← bOG -w aO
  let gO ← dO &&w bGuard
  requireEqW gO bGuard

private theorem wp_swar60LeqCheckW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {a b eMask bGuard : W .u64}
    (ha : a.id < n) (hb : b.id < n) (he : eMask.id < n) (hg : bGuard.id < n)
    (heVal : V eMask.id = 0x003F03F03F03F03F#64) (hgVal : V bGuard.id = 0x0040040040040040#64) :
    SemWP V g gVal n es (swar60LeqCheckW a b eMask bGuard) (fun _ n' es' =>
      n ≤ n' ∧ es'.log = es.log ∧ (gVal = true → swar60Leq (V a.id) (V b.id) = true)) := by
  dsimp only [swar60LeqCheckW]
  apply (wp_andW ha he).step; intro aE n1 es1 hle1 ⟨hn1, haE, hl1, hvaE⟩
  apply (wp_andW (Nat.lt_of_lt_of_le hb hle1) (Nat.lt_of_lt_of_le he hle1)).step
  intro bE n2 es2 hle2 ⟨hn2, hbE, hl2, hvbE⟩
  apply (wp_orW hbE (Nat.lt_of_lt_of_le hg (Nat.le_trans hle1 hle2))).step
  intro bEG n3 es3 hle3 ⟨hn3, hbEG, hl3, hvbEG⟩
  apply (wp_subW hbEG (Nat.lt_of_lt_of_le haE (Nat.le_trans hle2 hle3))).step
  intro dE n4 es4 hle4 ⟨hn4, hdE, hl4, hvdE⟩
  apply (wp_andW hdE (Nat.lt_of_lt_of_le hg (Nat.le_trans hle1 (Nat.le_trans hle2 (Nat.le_trans hle3 hle4))))).step
  intro gE n5 es5 hle5 ⟨hn5, hgE, hl5, hvgE⟩
  apply (wp_requireEqW hgE (Nat.lt_of_lt_of_le hg (Nat.le_trans hle1 (Nat.le_trans hle2 (Nat.le_trans hle3 (Nat.le_trans hle4 hle5)))))).step
  intro _ n6 es6 hle6 ⟨hn6, hl6, hReqE⟩
  have h16 : n ≤ n6 := by omega
  apply (wp_shrW (s := 6) (Nat.lt_of_lt_of_le ha h16)).step; intro aS n7 es7 hle7 ⟨hn7, haS, hl7, hvaS⟩
  apply (wp_andW haS (Nat.lt_of_lt_of_le he (Nat.le_trans h16 hle7))).step
  intro aO n8 es8 hle8 ⟨hn8, haO, hl8, hvaO⟩
  have h18 : n ≤ n8 := by omega
  apply (wp_shrW (s := 6) (Nat.lt_of_lt_of_le hb h18)).step; intro bS n9 es9 hle9 ⟨hn9, hbS, hl9, hvbS⟩
  apply (wp_andW hbS (Nat.lt_of_lt_of_le he (Nat.le_trans h18 hle9))).step
  intro bO n10 es10 hle10 ⟨hn10, hbO, hl10, hvbO⟩
  have h110 : n ≤ n10 := by omega
  apply (wp_orW hbO (Nat.lt_of_lt_of_le hg h110)).step
  intro bOG n11 es11 hle11 ⟨hn11, hbOG, hl11, hvbOG⟩
  apply (wp_subW hbOG (Nat.lt_of_lt_of_le haO (by omega))).step
  intro dO n12 es12 hle12 ⟨hn12, hdO, hl12, hvdO⟩
  apply (wp_andW hdO (Nat.lt_of_lt_of_le hg (by omega))).step
  intro gO n13 es13 hle13 ⟨hn13, hgO, hl13, hvgO⟩
  refine (wp_requireEqW hgO (Nat.lt_of_lt_of_le hg (by omega))).weaken fun _ n14 es14 hle14 ⟨hn14, hl14, hReqO⟩ => ?_
  refine ⟨by omega, by rw [hl14, hl13, hl12, hl11, hl10, hl9, hl8, hl7, hl6, hl5, hl4, hl3, hl2, hl1], fun hgT => ?_⟩
  have hE := hReqE hgT
  have hO := hReqO hgT
  rw [hvgE, hvdE, hvbEG, hvaE, hvbE, heVal, hgVal] at hE
  rw [hvgO, hvdO, hvbOG, hvaO, hvbO, hvaS, hvbS, heVal, hgVal] at hO
  unfold swar60Leq swarEvenLeq
  rw [evenMask60_eq_lit, borrowGuard60_eq_lit]
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨hE, hO⟩

/-- `SemDsl` 2-word 128-bit SWAR `u_j ≤ u_res` verifier (`ncarry = 2`:
`arg0 = aLo`, `arg1 = aHi`, `carry 0 = bLo`, `carry 1 = bHi`). -/
def zlSwar128LeqProg : SemM (W .u64) := do
  let aLo ← arg0W
  let aHi ← arg1W
  let bLo ← carryInW 0
  let bHi ← carryInW 1
  let eMask ← constW 0x003F03F03F03F03F#64
  let bGuard ← constW 0x0040040040040040#64
  swar60LeqCheckW aLo bLo eMask bGuard
  swar60LeqCheckW aHi bHi eMask bGuard
  constW 1#64

def zlSwar128LeqSrc : SemSrc :=
  SemM.regionC 24 "swar128_leq" 1 2 zlSwar128LeqProg

/-- **In-Circuit 2-Word SWAR Universe Bound Soundness (`zlSwar128Leq_eval_sound`):**
Any non-trapping execution of `zlSwar128LeqSrc` on `(swar128OfLevel l₁, swar128OfLevel l₂)`
establishes `Level.leq l₁ l₂ = true` across all universe assignments. -/
theorem zlSwar128Leq_eval_sound {l₁ l₂ : Level}
    (hp₁ : l₁.paramsIn [0, 1, 2] = true)
    (hp₂ : l₂.paramsIn [0, 1, 2] = true)
    (hb₁ : l₁.eval (fun _ => 1) < 64)
    (hb₂ : l₂.eval (fun _ => 1) < 64)
    (fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlSwar128LeqSrc
      (swar128OfLevel l₁).1 (swar128OfLevel l₁).2 fuelIn
      [(swar128OfLevel l₂).1, (swar128OfLevel l₂).2] rs).status = 0#64) :
    Level.leq l₁ l₂ = true := by
  have hsw : swar128Leq (swar128OfLevel l₁) (swar128OfLevel l₂) = true := by
    have hwp := (SemM.evalSrcC_wp 24 "swar128_leq" 1 2 zlSwar128LeqProg
      (swar128OfLevel l₁).1 (swar128OfLevel l₁).2 fuelIn
      [(swar128OfLevel l₂).1, (swar128OfLevel l₂).2] rfl rs
      (fun _ _ => swar128Leq (swar128OfLevel l₁) (swar128OfLevel l₂) = true)
      (fun V _ h0 h1 hc _ => by
        have hc0 : V 2 = (swar128OfLevel l₂).1 := hc 0 (by decide)
        have hc1 : V 3 = (swar128OfLevel l₂).2 := hc 1 (by decide)
        dsimp only [zlSwar128LeqProg, arg0W, arg1W, carryInW]
        simp only [pure_bind]
        apply (wp_constW 0x003F03F03F03F03F#64).step; intro eMask n1 es1 hle1 ⟨hn1, heM, _, hve⟩
        apply (wp_constW 0x0040040040040040#64).step; intro bGuard n2 es2 hle2 ⟨hn2, hbG, _, hvg⟩
        apply (wp_swar60LeqCheckW (by dsimp; omega) (by dsimp; omega)
          (Nat.lt_of_lt_of_le heM hle2) hbG hve hvg).step
        intro _ n3 es3 hle3 ⟨hn3, _, hLo⟩
        apply (wp_swar60LeqCheckW (by dsimp; omega) (by dsimp; omega)
          (Nat.lt_of_lt_of_le heM (by omega)) (Nat.lt_of_lt_of_le hbG hle3) hve hvg).step
        intro _ n4 es4 hle4 ⟨hn4, _, hHi⟩
        refine (wp_constW 1#64).weaken fun _ _ _ _ _ => ?_
        unfold swar128Leq
        rw [← h0, ← h1, ← hc0, ← hc1, hLo rfl, hHi rfl]; rfl) hok).2
    exact hwp
  exact (level_leq_iff_swar128Leq hp₁ hp₂ hb₁ hb₂).2 hsw

/-- **In-Circuit Negative Tooth (`tooth_swar128Leq_univ_bump_traps`):**
Attempting to prove `Type 1 ≤ Type 0` (`Sort 2 ≤ Sort 1`) in `zlSwar128LeqSrc` provably traps. -/
theorem tooth_swar128Leq_univ_bump_traps (fuelIn : BitVec 64) (rs : List Reply) :
    (evalSrc zlSwar128LeqSrc
      (swar128OfLevel (.succ (.succ .zero))).1 (swar128OfLevel (.succ (.succ .zero))).2 fuelIn
      [(swar128OfLevel (.succ .zero)).1, (swar128OfLevel (.succ .zero)).2] rs).status ≠ 0#64 := by
  intro hok
  have hle := zlSwar128Leq_eval_sound (l₁ := .succ (.succ .zero)) (l₂ := .succ .zero)
    (by decide) (by decide) (by decide) (by decide) fuelIn rs hok
  exact absurd hle (by decide)

/-- Packed `Prop` large-elimination check command (`PropGuardCmd`):
* `numCtors` (`16` bits): constructor count `K`
* `allPropOrIdx` (`8` bits): `1` iff every field of the unique constructor is `Prop` or in result indices
* `wantLarge` (`8` bits): `1` iff the submitted recursor claims large elimination (`motiveSort ≢ 0`)
* `reserved` (`32` bits): must be `0` -/
sem_packed PropGuardCmd where
  numCtors     : 16
  allPropOrIdx : 8
  wantLarge    : 8
  reserved     : 32

/-- `SemDsl` in-circuit `Prop` large-elimination guard (`arg0 = resLo`, `arg1 = packedCmd`):
enforces `wantLarge = 1` only when `resNeverZero` (`(resLo & 0x3F) != 0`), or `numCtors == 0`,
or (`numCtors == 1 ∧ allPropOrIdx == 1`). -/
def zlPropLargeElimGuardProg : SemM (W .u64) := do
  let resLo ← arg0W
  let packed ← arg1W
  let z ← constW 0#64
  let one ← constW 1#64
  let m6 ← constW 0x3F#64
  let cmd ← PropGuardCmd.unpackW packed
  let resNz ← neZeroW (← resLo &&w m6)
  let k0 ← (cmd.numCtors === z)
  let k1 ← (cmd.numCtors === one)
  let ap1 ← (cmd.allPropOrIdx === one)
  let k1Ok ← k1 &&w ap1
  let allowLarge ← resNz ||w (← k0 ||w k1Ok)
  let wantsLarge ← neZeroW cmd.wantLarge
  let forbidden ← wantsLarge &&w (← ~w allowLarge)
  trapWhenW forbidden
  constW 1#64

def zlPropLargeElimGuardSrc : SemSrc :=
  SemM.region 25 "prop_large_elim_guard" 1 zlPropLargeElimGuardProg

/-- **In-Circuit `Prop` Large-Elimination Guard Soundness (`zlPropLargeElimGuard_eval_sound`):** -/
theorem zlPropLargeElimGuard_eval_sound (resLo packed fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlPropLargeElimGuardSrc resLo packed fuelIn [] rs).status = 0#64) :
    PropGuardCmd.padOk packed ∧
    let c := PropGuardCmd.unpack packed
    c.wantLarge ≠ 0#64 →
      (resLo &&& 0x3F#64) ≠ 0#64 ∨ c.numCtors = 0#64 ∨ (c.numCtors = 1#64 ∧ c.allPropOrIdx = 1#64) := by
  have hwp := (SemM.evalSrc_wp 25 "prop_large_elim_guard" 1 zlPropLargeElimGuardProg
    resLo packed fuelIn rs
    (fun _ _ =>
      PropGuardCmd.padOk packed ∧
      let c := PropGuardCmd.unpack packed
      c.wantLarge ≠ 0#64 →
        (resLo &&& 0x3F#64) ≠ 0#64 ∨ c.numCtors = 0#64 ∨ (c.numCtors = 1#64 ∧ c.allPropOrIdx = 1#64))
    (fun V _ h0 h1 _ => by
      dsimp only [zlPropLargeElimGuardProg, PropGuardCmd.unpackW]
      sem_vcgen
      dsimp only [PropGuardCmd.padOk, PropGuardCmd.unpack]
      refine ⟨by assumption, fun hwl => ?_⟩
      by_cases hnz : (resLo &&& 0x3F#64) ≠ 0#64
      · exact Or.inl hnz
      · by_cases hk0 : extractField64 0 16 packed = 0#64
        · exact Or.inr (Or.inl hk0)
        · by_cases hk1 : extractField64 0 16 packed = 1#64 ∧ extractField64 16 8 packed = 1#64
          · exact Or.inr (Or.inr hk1)
          · exfalso
            simp_all) hok).2
  exact hwp

/-- **In-Circuit Negative Tooth (`tooth_propLargeElimGuard_two_ctor_traps`):**
A 2-constructor `Prop` inductive (`resLo = 0`, `numCtors = 2`, `wantLarge = 1`) provably traps. -/
theorem tooth_propLargeElimGuard_two_ctor_traps (fuelIn : BitVec 64) (rs : List Reply) :
    let cmd := PropGuardCmd.pack { numCtors := 2#64, allPropOrIdx := 1#64, wantLarge := 1#64 }
    (evalSrc zlPropLargeElimGuardSrc 0#64 cmd fuelIn [] rs).status ≠ 0#64 := by
  intro cmd hok
  have hspec := zlPropLargeElimGuard_eval_sound 0#64 cmd fuelIn rs hok
  have hRes := hspec.2 (by decide)
  rcases hRes with h1 | h2 | ⟨h3, _⟩
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)
  · exact absurd h3 (by decide)

end SemDslMicroCircuits

/-! ## 5. Single-Source `zkLeanSemBook` Extension Regions (`R_17 .. R_23`) -/

section BookRegions

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private def h8 (c w0 w1 w2 w3 w4 w5 w6 w7 : Nat) : SP (Nat × Nat × Nat × Nat) :=
  SP.hash64 c [w0, w1, w2, w3, w4, w5, w6, w7]

/-- Nonempty level arguments and the body fill one block. Wrap its entire digest
in a tagged block, shared by the declaration and citation regions. -/
def hashInstBody (c z l0 l1 l2 l3 b0 b1 b2 b3 : Nat) : SP (Nat × Nat × Nat × Nat) := do
  let (a, b, d, e) ← h8 c l0 l1 l2 l3 b0 b1 b2 b3
  h8 c (← SP.const domInstBodyBv) z z z a b d e

private def reqMask (ok : Nat) : SP Unit := do
  SP.trapIf (← SP.not ok)

private def reqWhen (cond ok : Nat) : SP Unit := do
  SP.trapIf (← SP.and cond (← SP.not ok))

private def reqEq (a b : Nat) : SP Unit := do
  SP.trapIf (← SP.neZero (← SP.xor a b))

private def reqEqWhen (cond a b : Nat) : SP Unit := do
  SP.trapIf (← SP.neZero (← SP.and cond (← SP.xor a b)))

private def reqLt (a b : Nat) : SP Unit := do
  reqMask (← SP.ltu a b)

private def reqLtWhen (cond a b : Nat) : SP Unit := do
  reqWhen cond (← SP.ltu a b)

private def leM (a b : Nat) : SP Nat := do
  SP.not (← SP.ltu b a)

private def reqHashEq (a b : Nat × Nat × Nat × Nat) : SP Unit := do
  let o01 ← SP.or (← SP.xor a.1 b.1) (← SP.xor a.2.1 b.2.1)
  let o23 ← SP.or (← SP.xor a.2.2.1 b.2.2.1) (← SP.xor a.2.2.2 b.2.2.2)
  SP.trapIf (← SP.neZero (← SP.or o01 o23))

private def reqHashEqWhen (cond : Nat) (a b : Nat × Nat × Nat × Nat) : SP Unit := do
  let o01 ← SP.or (← SP.xor a.1 b.1) (← SP.xor a.2.1 b.2.1)
  let o23 ← SP.or (← SP.xor a.2.2.1 b.2.2.1) (← SP.xor a.2.2.2 b.2.2.2)
  SP.trapIf (← SP.and cond (← SP.neZero (← SP.or o01 o23)))

private def sp32 (w : Nat) : SP (Nat × Nat) := do
  let lo ← SP.and w (← SP.const 0xFFFFFFFF#64)
  let hi ← SP.shr w 32
  return (lo, hi)

private def pk32 (lo hi : Nat) : SP Nat := do
  let loM ← SP.and lo (← SP.const 0xFFFFFFFF#64)
  SP.or loM (← SP.shl hi 32)

private def swar60LeqSP (a b : Nat) : SP Nat := do
  let eMask ← SP.const evenMask60
  let bGuard ← SP.const borrowGuard60
  let aE ← SP.and a eMask
  let bE ← SP.and b eMask
  let dE ← SP.sub (← SP.or bE bGuard) aE
  let okE ← SP.eq (← SP.and dE bGuard) bGuard
  let aO ← SP.and (← SP.shr a 6) eMask
  let bO ← SP.and (← SP.shr b 6) eMask
  let dO ← SP.sub (← SP.or bO bGuard) aO
  let okO ← SP.eq (← SP.and dO bGuard) bGuard
  SP.and okE okO

private def swar128LeqSP (aLo aHi bLo bHi : Nat) : SP Nat := do
  SP.and (← swar60LeqSP aLo bLo) (← swar60LeqSP aHi bHi)

private def swar60MaxSP (a b : Nat) : SP Nat := do
  let eMask ← SP.const evenMask60
  let bGuard ← SP.const borrowGuard60
  let evMax (xE yE : Nat) : SP Nat := do
    let g ← SP.and (← SP.sub (← SP.or yE bGuard) xE) bGuard
    let m ← SP.sub g (← SP.shr g 6)
    SP.or (← SP.and yE m) (← SP.and xE (← SP.xor eMask m))
  let mE ← evMax (← SP.and a eMask) (← SP.and b eMask)
  let mO ← evMax (← SP.and (← SP.shr a 6) eMask) (← SP.and (← SP.shr b 6) eMask)
  SP.or mE (← SP.shl mO 6)

private def swar60SuccSP (cHatOneConst kMaskConst : BitVec 64) (a : Nat) : SP Nat := do
  let eMask ← SP.const evenMask60
  let bGuard ← SP.const borrowGuard60
  let ak ← SP.and a (← SP.const kMaskConst)
  let kE ← SP.and ak eMask
  let kO ← SP.and (← SP.shr ak 6) eMask
  let incE ← SP.shr (← SP.and (← SP.add kE eMask) bGuard) 6
  let incO ← SP.shr (← SP.and (← SP.add kO eMask) bGuard) 6
  let incK ← SP.or incE (← SP.shl incO 6)
  SP.add (← SP.add a (← SP.const cHatOneConst)) incK

/-- **`R_17: ind_swar_lvl`** (`cost = 1`, **0 sponges, 0 muls**):
Computes and certifies the 2-word 128-bit `Swar128` normal form `(nfLo, nfHi)` for any level
`L[lvlIdx]` in `lvlCertArr` (`k ≤ 3` params, lanes `< 64`). -/
def zlIndSwarLvlSrc : SemSrc := SP.region 17 "ind_swar_lvl" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openEntId ← SP.const 12#64
  let selfId ← SP.const 17#64
  let lvlFlag ← SP.const 0x100000000#64
  let m8 ← SP.const 0xFF#64
  let m6 ← SP.const 0x3F#64
  let lvlIdx ← SP.arg0
  let bundlePtr ← SP.arg1
  let dPtr ← SP.call one openEntId (← SP.or lvlIdx lvlFlag) bundlePtr
  let (mword, _, kids, _) ← SP.hashRead one dPtr
  let ltag ← SP.and mword m8
  let (ch1, ch2) ← sp32 kids
  reqLt ltag (← SP.const 5#64)
  let t0 ← SP.isZero ltag
  let t1 ← SP.eq ltag one
  let t2 ← SP.eq ltag (← SP.const 2#64)
  let t3 ← SP.eq ltag (← SP.const 3#64)
  let t4 ← SP.eq ltag (← SP.const 4#64)
  let use1 ← SP.or (← SP.or t1 t2) t3
  let use2 ← SP.or t2 t3
  let p1 ← SP.call use1 selfId ch1 bundlePtr
  let p2 ← SP.call use2 selfId ch2 bundlePtr
  let (aLo, aHi, _, _) ← SP.hashRead use1 p1
  let (bLo, bHi, _, _) ← SP.hashRead use2 p2
  -- `Param`: `p < 3`
  reqLtWhen t4 ch1 (← SP.const 3#64)
  let pIs0 ← SP.isZero ch1
  let pIs1 ← SP.eq ch1 one
  let parLo ← SP.mux pIs0 (← SP.const swarParam0.1)
    (← SP.mux pIs1 (← SP.const swarParam1.1) (← SP.const swarParam2.1))
  let parHi ← SP.mux pIs0 (← SP.const swarParam0.2)
    (← SP.mux pIs1 (← SP.const swarParam1.2) (← SP.const swarParam2.2))
  -- `Succ`: enforce every lane `< 63` (`swar128Leq a all62`) before incrementing.
  let all62 ← SP.const all62Mask60
  let succFit ← swar128LeqSP aLo aHi all62 all62
  reqWhen t1 succFit
  let sLo ← swar60SuccSP cHatOneLo kMaskLo aLo
  let sHi ← swar60SuccSP cHatOneHi kMaskHi aHi
  -- `Max`:
  let mLo ← swar60MaxSP aLo bLo
  let mHi ← swar60MaxSP aHi bHi
  -- `Imax`: zero out each zero-set slice whose `b.cHat` lane is `0`.
  let keepM (bWord : Nat) (sh : UInt8) (maskC : BitVec 64) : SP Nat := do
    let v ← SP.and (← SP.shr bWord sh) m6
    let nz ← SP.neZero v
    SP.mux nz (← SP.const maskC) z
  let imMLo ← SP.or (← SP.or (← SP.or (← keepM bLo 0 imaxMaskM7Lo) (← keepM bLo 6 imaxMaskM6Lo))
    (← keepM bLo 18 imaxMaskM5Lo)) (← SP.or (← keepM bLo 30 imaxMaskM3Lo) (← keepM bLo 42 imaxMaskM4Lo))
  let imMHi ← SP.or (← SP.or (← keepM bHi 0 imaxMaskM2Hi) (← keepM bHi 18 imaxMaskM1Hi))
    (← keepM bHi 36 imaxMaskM0Hi)
  let imLo ← SP.and mLo imMLo
  let imHi ← SP.and mHi imMHi
  let outLo ← SP.mux t0 z (← SP.mux t1 sLo (← SP.mux t2 mLo (← SP.mux t3 imLo parLo)))
  let outHi ← SP.mux t0 z (← SP.mux t1 sHi (← SP.mux t2 mHi (← SP.mux t3 imHi parHi)))
  SP.hashAlloc one outLo outHi z z

/-- **`R_18: ind_expr_pos`** (`cost = 1`, **0 sponges, 0 muls**):
Linear-pass strict-positivity and forbidden-constant walker directly over `R_4`-authenticated
`exprCertArr` (`0` AST re-hashing):
* `mode = 0` (`IND_FREE`): rejects `OpaqueSubterm (tag=10)` and any constant/struct `>= customIndConstIdBase`.
* `mode = 1` (`VALID_IND_APP`): verifies `Expr.mkApps (.const indId indUlst) (paramBVars ++ idxArgs)`
  with `IND_FREE` indices and exact parameter de Bruijn indices at `depth`.
* `mode = 2` (`STRICT_POS_FIELD`): checks field type `τ` is either plain (`hint = 0` -> `IND_FREE`)
  or strictly positive recursive `Π ys, I params idx` (`hint = 1` -> `IND_FREE` arrow domains + `VALID_IND_APP` target),
  returning `isRec | (nYs << 16)`. -/
def zlIndExprPosSrc : SemSrc := SP.region 18 "ind_expr_pos" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openEntId ← SP.const 12#64
  let lvlEqId ← SP.const 16#64
  let selfId ← SP.const 18#64
  let m4 ← SP.const 0xF#64
  let m8 ← SP.const 0xFF#64
  let m12 ← SP.const 0xFFF#64
  let m32 ← SP.const 0xFFFFFFFF#64
  let a0 ← SP.arg0
  let ctxPtr ← SP.arg1
  let exprIdx ← SP.and a0 m32
  let mode ← SP.and (← SP.shr a0 32) m4
  let hint ← SP.and (← SP.shr a0 36) m4
  let depth ← SP.and (← SP.shr a0 40) m12
  let remArgs ← SP.and (← SP.shr a0 52) m12
  let (bundlePtr, indMetaPtr) ← SP.consRead one ctxPtr
  let (indId, _, metaWord, _) ← SP.hashRead one indMetaPtr
  let indUlst ← SP.and metaWord m32
  let np ← SP.and (← SP.shr metaWord 40) m8
  let ni ← SP.and (← SP.shr metaWord 48) m8
  let m0 ← SP.isZero mode
  let m1 ← SP.eq mode one
  let m2 ← SP.eq mode (← SP.const 2#64)
  reqMask (← SP.or (← SP.or m0 m1) m2)
  let mkArg (e md ht dp rm : Nat) : SP Nat := do
    let w1 ← SP.or (← SP.and e m32) (← SP.shl md 32)
    let w2 ← SP.or w1 (← SP.shl ht 36)
    let w3 ← SP.or w2 (← SP.shl dp 40)
    SP.or w3 (← SP.shl rm 52)
  -- Open `E[exprIdx]` once (`0` sponges):
  let ePtr ← SP.call one openEntId exprIdx bundlePtr
  let (ew, d1, kids, aux) ← SP.hashRead one ePtr
  let tag ← SP.and ew m8
  let (ch1, ch2) ← sp32 kids
  let (ch3, d2) ← sp32 aux
  -- `mode = 0` (`IND_FREE`): ban `OpaqueSubterm (10)` and any const/proj `>= indId`
  -- (permits references to previously verified custom blocks `< indId` while forbidding
  -- this block's own `indId`, `recId`, constructors, and any unapproved IDs `>= indId`).
  reqLtWhen m0 tag (← SP.const 10#64)
  let t3 ← SP.eq tag (← SP.const 3#64)
  let t4 ← SP.eq tag (← SP.const 4#64)
  let t5 ← SP.eq tag (← SP.const 5#64)
  let t6 ← SP.eq tag (← SP.const 6#64)
  let t7 ← SP.eq tag (← SP.const 7#64)
  let t9 ← SP.eq tag (← SP.const 9#64)
  reqLtWhen (← SP.and m0 (← SP.or t3 t9)) d1 indId
  let rec1_0 ← SP.and m0 (← SP.or (← SP.or (← SP.or t4 t5) (← SP.or t6 t7)) t9)
  let rec2_0 ← SP.and m0 (← SP.or (← SP.or t4 t5) (← SP.or t6 t7))
  let rec3_0 ← SP.and m0 t7
  let _ ← SP.call rec1_0 selfId (← mkArg ch1 z z z z) ctxPtr
  let _ ← SP.call rec2_0 selfId (← mkArg ch2 z z z z) ctxPtr
  let _ ← SP.call rec3_0 selfId (← mkArg ch3 z z z z) ctxPtr
  -- `mode = 1` (`VALID_IND_APP`):
  let m1Done ← SP.and m1 (← SP.isZero remArgs)
  let m1Step ← SP.and m1 (← SP.neZero remArgs)
  reqEqWhen m1Done tag (← SP.const 3#64)
  reqEqWhen m1Done d1 indId
  let ulstDiff ← SP.and m1Done (← SP.not (← SP.eq d2 indUlst))
  let _ ← SP.call ulstDiff lvlEqId (← pk32 d2 indUlst) bundlePtr
  reqEqWhen m1Step tag (← SP.const 4#64)
  let isIdxArg ← SP.and m1Step (← SP.ltu np remArgs)
  let isParArg ← SP.and m1Step (← leM remArgs np)
  let _ ← SP.call isIdxArg selfId (← mkArg ch2 z z z z) ctxPtr
  let aPtr ← SP.call isParArg openEntId ch2 bundlePtr
  let (amw, ad1, _, _) ← SP.hashRead isParArg aPtr
  reqEqWhen isParArg (← SP.and amw m8) z
  let expBvar ← SP.sub (← SP.add depth np) remArgs
  reqEqWhen isParArg ad1 expBvar
  let _ ← SP.call m1Step selfId (← mkArg ch1 one z depth (← SP.subK remArgs 1#64)) ctxPtr
  -- `mode = 2` (`STRICT_POS_FIELD`):
  reqLtWhen m2 hint (← SP.const 2#64)
  let m2Plain ← SP.and m2 (← SP.isZero hint)
  let m2Rec ← SP.and m2 (← SP.eq hint one)
  let _ ← SP.call m2Plain selfId (← mkArg exprIdx z z z z) ctxPtr
  let m2Pi ← SP.and m2Rec t6
  let m2App ← SP.and m2Rec (← SP.not t6)
  -- Arrow domain MUST be `IND_FREE` (rejects `(Bad -> False) -> Bad`)
  let _ ← SP.call m2Pi selfId (← mkArg ch1 z z z z) ctxPtr
  reqLtWhen m2Pi depth (← SP.const 4095#64)
  let piSub ← SP.call m2Pi selfId (← mkArg ch2 (← SP.const 2#64) one (← SP.addK depth 1#64) z) ctxPtr
  let piRet ← SP.add piSub (← SP.const 0x10000#64)
  let _ ← SP.call m2App selfId (← mkArg exprIdx one z depth (← SP.add np ni)) ctxPtr
  SP.mux m0 z (← SP.mux m1 one (← SP.mux m2Plain z (← SP.mux m2Pi piRet one)))

/-- **`R_19: ind_check_ctor`** (`cost = 1`, **0 sponges, 0 muls**):
Linear-pass constructor telescope verifier over `tmpBundle`:
* `phase = 0`: matches leading `np` parameter `ForallE` binders against `paramTysArr` and verifies
  the parameter `CtxDecl` telescope;
* `phase = 1`: checks each constructor field `j = 0..m_r-1` (`m_r < 4096`, the width of `R_18`'s
  depth and argument count) for strict positivity (`R_18`),
  well-sortedness in `tmpBundle` (`R_13`, with optional `OpAbs` chain `phase = 2`),
  2-word 128-bit SWAR universe bound `u_j ≤ u_res` (`R_17` + `swar128LeqSP`), tracks `allPropOrIdx`,
  extends the context by a `CtxDecl` of the field's opened type before every further field (so `bvar 0`
  of field `j + 1` is field `j`), and checks `ctorResult` via `R_18 (VALID_IND_APP)` at `j == m_r`;
* `phase = 2`: verifies `OpAbs` chain connecting `domOpen` (in `curCtx`) to closed/bound `dom`. -/
def zlIndCheckCtorSrc : SemSrc := SP.region 19 "ind_check_ctor" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openEntId ← SP.const 12#64
  let premId ← SP.const 13#64
  let swarId ← SP.const 17#64
  let posId ← SP.const 18#64
  let selfId ← SP.const 19#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let m32 ← SP.const 0xFFFFFFFF#64
  let emptyC ← SP.const emptyCtxBv
  let a0 ← SP.arg0
  let stPtr ← SP.arg1
  let curExpr ← SP.and a0 m32
  let j ← SP.and (← SP.shr a0 32) m16
  let phase ← SP.and (← SP.shr a0 48) m8
  let flags ← SP.shr a0 56
  let (ctxPtr, ctorRecPtr, curCtxCutId, recOrLink) ← SP.hashRead one stPtr
  let (bundlePtr, indMetaPtr) ← SP.consRead one ctxPtr
  let (_, _, metaWord, arrsWord) ← SP.hashRead one indMetaPtr
  let (resLo, resHi, _, _) ← SP.hashRead one (← SP.addK indMetaPtr 2#64)
  let np ← SP.and (← SP.shr metaWord 40) m8
  let ni ← SP.and (← SP.shr metaWord 48) m8
  let (paramTysArr, _) ← sp32 arrsWord
  let p0 ← SP.isZero phase
  let p1 ← SP.eq phase one
  let p2 ← SP.eq phase (← SP.const 2#64)
  reqMask (← SP.or (← SP.or p0 p1) p2)
  let p01 ← SP.or p0 p1
  let (_, cMeta, fieldsArr, paramCtxArr) ← SP.hashRead p01 ctorRecPtr
  let (initCtxCutId, resIdxArr, recFieldsArr, ctorResExprIdx) ← SP.hashRead p01 (← SP.addK ctorRecPtr 2#64)
  let mR ← SP.and (← SP.shr cMeta 32) m16
  reqLtWhen p01 mR (← SP.const 4096#64)
  let numRecs ← SP.shr cMeta 48
  let premArg1 ← pk32 bundlePtr emptyC
  let mkA0 (e jv ph fl : Nat) : SP Nat := do
    let w1 ← SP.or (← SP.and e m32) (← SP.shl jv 32)
    let w2 ← SP.or w1 (← SP.shl ph 48)
    SP.or w2 (← SP.shl fl 56)
  -- `phase = 0` (`PARAM_PREFIX`):
  let p0Step ← SP.and p0 (← SP.ltu j np)
  let p0Done ← SP.and p0 (← SP.not (← SP.ltu j np))
  reqEqWhen p0Done curCtxCutId initCtxCutId
  let eP0 ← SP.call p0Step openEntId curExpr bundlePtr
  let (mP0, _, kP0, _) ← SP.hashRead p0Step eP0
  reqEqWhen p0Step (← SP.and mP0 m8) (← SP.const 6#64)
  let (domP0, bodyP0) ← sp32 kP0
  let (_, expParTy) ← SP.consRead p0Step (← SP.add paramTysArr j)
  reqEqWhen p0Step domP0 expParTy
  let (pCtxSpec, pNextAndLink) ← SP.consRead p0Step (← SP.add paramCtxArr j)
  let (pNextCut, pOpenLink) ← sp32 pNextAndLink
  let pcPtr ← SP.call p0Step premId pCtxSpec premArg1
  let (pc0, pc1, pc2, _) ← SP.hashRead p0Step pcPtr
  reqEqWhen p0Step (← SP.and pc0 m8) (← SP.const 2#64)
  reqEqWhen p0Step (← SP.and (← SP.shr pc0 8) m16) one
  let curIsEmpty ← SP.eq curCtxCutId emptyC
  let p0Parent ← SP.and pc1 m32
  let p0FromEmpty ← SP.and p0Step curIsEmpty
  reqEqWhen (← SP.and p0Step (← SP.not curIsEmpty)) p0Parent curCtxCutId
  reqEqWhen p0Step (← SP.shr pc1 32) pNextCut
  let pcDomOpen ← SP.and pc2 m32
  let eDomP0 ← SP.call p0Step openEntId domP0 bundlePtr
  let (mDomP0, _) ← SP.consRead p0Step eDomP0
  let p0DomRng ← SP.and (← SP.shr mDomP0 16) m16
  let p0DomClosed ← SP.and p0Step (← SP.isZero p0DomRng)
  let p0DomDep ← SP.and p0Step (← SP.neZero p0DomRng)
  reqEqWhen p0DomClosed pcDomOpen domP0
  reqWhen p0DomDep (← SP.neZero pOpenLink)
  let p0AbsSt ← SP.hashAlloc p0DomDep ctxPtr domP0 curCtxCutId pOpenLink
  let _ ← SP.call p0DomDep selfId (← mkA0 pcDomOpen z (← SP.const 2#64) z) p0AbsSt
  let p0NextSt ← SP.hashAlloc p0Step ctxPtr ctorRecPtr pNextCut z
  let p0Rec ← SP.call p0Step selfId (← mkA0 bodyP0 (← SP.addK j 1#64) z one) p0NextSt
  let p0ToP1St ← SP.hashAlloc p0Done ctxPtr ctorRecPtr curCtxCutId z
  let p0ToP1 ← SP.call p0Done selfId (← mkA0 curExpr z one one) p0ToP1St
  -- `phase = 1` (`FIELD_LOOP`):
  let p1Step ← SP.and p1 (← SP.ltu j mR)
  let p1Done ← SP.and p1 (← SP.not (← SP.ltu j mR))
  let eP1 ← SP.call p1Step openEntId curExpr bundlePtr
  let (mP1, _, kP1, _) ← SP.hashRead p1Step eP1
  reqEqWhen p1Step (← SP.and mP1 m8) (← SP.const 6#64)
  let (domP1, bodyP1) ← sp32 kP1
  let (storedDom, fAdvPtr) ← SP.consRead p1Step (← SP.add fieldsArr j)
  reqEqWhen p1Step storedDom domP1
  let (fw0, fw1, fSortSpec, openLinkPtr) ← SP.hashRead p1Step fAdvPtr
  let (nextCtxSpec, nextCtxCut, _, _) ← SP.hashRead p1Step (← SP.addK fAdvPtr 2#64)
  let isRecHint ← SP.and fw0 one
  let expNYs ← SP.and (← SP.shr fw0 16) m16
  let inResIdxBit ← SP.and (← SP.shr fw0 32) one
  let inResIdxPos ← SP.and (← SP.shr fw0 40) m8
  let (uJLvlIdx, expCtxCut) ← sp32 fw1
  reqEqWhen p1Step expCtxCut curCtxCutId
  -- Strict positivity (`R_18` mode 2):
  let posArg0 ← SP.or (← SP.or (← SP.or domP1 (← SP.shl (← SP.const 2#64) 32))
    (← SP.shl isRecHint 36)) (← SP.shl j 40)
  let posRet ← SP.call p1Step posId posArg0 ctxPtr
  reqEqWhen p1Step (← SP.and posRet one) isRecHint
  reqEqWhen p1Step (← SP.shr posRet 16) expNYs
  -- Verify `recFieldsArr[recOrLink]` matches `(j, expNYs)` when recursive:
  let isRecStep ← SP.and p1Step (← SP.neZero isRecHint)
  reqLtWhen isRecStep recOrLink numRecs
  let (rfPacked, _) ← SP.consRead isRecStep (← SP.add recFieldsArr recOrLink)
  reqEqWhen isRecStep (← SP.and rfPacked m16) j
  reqEqWhen isRecStep (← SP.and (← SP.shr rfPacked 16) m16) expNYs
  -- Field sort typing (`R_13` in `tmpBundle`):
  let fsPtr ← SP.call p1Step premId fSortSpec premArg1
  let (fs0, fs1, fs2, _) ← SP.hashRead p1Step fsPtr
  reqEqWhen p1Step (← SP.and fs0 m8) one
  reqEqWhen p1Step (← SP.and fs1 m32) curCtxCutId
  let (domOpen, sortExprIdx) ← sp32 fs2
  let eDom ← SP.call p1Step openEntId domP1 bundlePtr
  let (mDom, _) ← SP.consRead p1Step eDom
  let domRng ← SP.and (← SP.shr mDom 16) m16
  let domClosed ← SP.and p1Step (← SP.isZero domRng)
  let domDep ← SP.and p1Step (← SP.neZero domRng)
  reqEqWhen domClosed domOpen domP1
  reqWhen domDep (← SP.neZero openLinkPtr)
  let absSt ← SP.hashAlloc domDep ctxPtr domP1 curCtxCutId openLinkPtr
  let _ ← SP.call domDep selfId (← mkA0 domOpen z (← SP.const 2#64) z) absSt
  let eSort ← SP.call p1Step openEntId sortExprIdx bundlePtr
  let (mSort, _, _, auxSort) ← SP.hashRead p1Step eSort
  reqEqWhen p1Step (← SP.and mSort m8) (← SP.const 2#64)
  reqEqWhen p1Step (← SP.shr auxSort 32) uJLvlIdx
  -- 2-word SWAR universe bound `u_j ≤ u_res` unless `u_res ≡ 0`:
  let swPtr ← SP.call p1Step swarId uJLvlIdx bundlePtr
  let (uJLo, uJHi, _, _) ← SP.hashRead p1Step swPtr
  let resIsZero ← SP.isZero (← SP.or resLo resHi)
  let needUnivLeq ← SP.and p1Step (← SP.not resIsZero)
  reqWhen needUnivLeq (← swar128LeqSP uJLo uJHi resLo resHi)
  let fIsProp ← SP.isZero (← SP.or uJLo uJHi)
  let chkResIdx ← SP.and p1Step (← SP.neZero inResIdxBit)
  reqLtWhen chkResIdx inResIdxPos ni
  let (_, resIdxE) ← SP.consRead chkResIdx (← SP.add resIdxArr inResIdxPos)
  let eRI ← SP.call chkResIdx openEntId resIdxE bundlePtr
  let (mRI, d1RI, _, _) ← SP.hashRead chkResIdx eRI
  reqEqWhen chkResIdx (← SP.and mRI m8) z
  reqEqWhen chkResIdx d1RI (← SP.sub (← SP.subK mR 1#64) j)
  let fPropOrIdx ← SP.or fIsProp (← SP.neZero inResIdxBit)
  let nextAllProp ← SP.and flags (← SP.mux fPropOrIdx one z)
  -- Advance the telescope context by this field; only the last field may leave it as it is:
  let hasCtxStep ← SP.neZero nextCtxSpec
  reqWhen (← SP.and p1Step (← SP.ltu (← SP.addK j 1#64) mR)) hasCtxStep
  let advCtx ← SP.and p1Step hasCtxStep
  let ncPtr ← SP.call advCtx premId nextCtxSpec premArg1
  let (nc0, nc1, nc2, _) ← SP.hashRead advCtx ncPtr
  reqEqWhen advCtx (← SP.and nc0 m8) (← SP.const 2#64)
  reqEqWhen advCtx (← SP.and (← SP.shr nc0 8) m16) one
  let ncParent ← SP.and nc1 m32
  let ncFromEmpty ← SP.and advCtx curIsEmpty
  reqEqWhen (← SP.and advCtx (← SP.not curIsEmpty)) ncParent curCtxCutId
  reqEqWhen advCtx (← SP.shr nc1 32) nextCtxCut
  reqEqWhen advCtx (← SP.and nc2 m32) domOpen
  -- When transitioning out of `emptyC` into the first `CtxDecl` (parameterized/dependent ctors),
  -- authenticate that the parent cut in `cutCertArr` is `CtxNil` (`cls == 2, n3 == 0`):
  let needNilParent ← SP.or p0FromEmpty ncFromEmpty
  let nilParIdx ← SP.mux p0FromEmpty p0Parent ncParent
  let (_, bCounts) ← SP.consRead needNilParent (← SP.addK bundlePtr 10#64)
  let nCut ← SP.and (← SP.shr bCounts 32) m16
  reqLtWhen needNilParent nilParIdx nCut
  let (cutCertArr, _) ← SP.consRead needNilParent (← SP.addK bundlePtr 3#64)
  let (_, nilParPtr) ← SP.consRead needNilParent (← SP.add cutCertArr nilParIdx)
  let (np0, _) ← SP.consRead needNilParent nilParPtr
  reqEqWhen needNilParent (← SP.and np0 m8) (← SP.const 2#64)
  reqEqWhen needNilParent (← SP.and (← SP.shr np0 8) m16) z
  let nextCtxId ← SP.mux advCtx nextCtxCut curCtxCutId
  let nextRecCnt ← SP.add recOrLink isRecHint
  let p1NextSt ← SP.hashAlloc p1Step ctxPtr ctorRecPtr nextCtxId nextRecCnt
  let p1Rec ← SP.call p1Step selfId (← mkA0 bodyP1 (← SP.addK j 1#64) one nextAllProp) p1NextSt
  -- `p1Done`: verify `ctorResult` via `R_18 (mode = 1, depth = mR, remArgs = np + ni)`:
  reqEqWhen p1Done curExpr ctorResExprIdx
  reqEqWhen p1Done recOrLink numRecs
  let resPosArg0 ← SP.or (← SP.or (← SP.or curExpr (← SP.shl one 32)) (← SP.shl mR 40))
    (← SP.shl (← SP.add np ni) 52)
  let _ ← SP.call p1Done posId resPosArg0 ctxPtr
  -- `phase = 2` (`ABS_CHAIN`): `ctorRecPtr` holds `targetDom`, `recOrLink` holds `openLinkPtr`.
  let p2Done ← SP.and p2 (← SP.eq curCtxCutId emptyC)
  let p2Step ← SP.and p2 (← SP.not (← SP.eq curCtxCutId emptyC))
  reqEqWhen p2Done curExpr ctorRecPtr
  reqWhen p2Step (← SP.neZero recOrLink)
  let (cSpec2, restLink) ← SP.consRead p2Step recOrLink
  let (aSpec2, nextLink) ← SP.consRead p2Step restLink
  let cp2 ← SP.call p2Step premId cSpec2 premArg1
  let (cp2_0, cp2_1, _, cp2_3) ← SP.hashRead p2Step cp2
  reqEqWhen p2Step (← SP.and cp2_0 m8) (← SP.const 2#64)
  let n3_2 ← SP.and (← SP.shr cp2_0 8) m16
  reqEqWhen p2Step (← SP.shr cp2_1 32) curCtxCutId
  let isNil2 ← SP.and p2Step (← SP.isZero n3_2)
  let isDecl2 ← SP.and p2Step (← SP.eq n3_2 one)
  reqWhen p2Step (← SP.or isNil2 isDecl2)
  reqEqWhen isNil2 curExpr ctorRecPtr
  let ap2 ← SP.call isDecl2 premId aSpec2 premArg1
  let (ap2_0, _, ap2_2, ap2_3) ← SP.hashRead isDecl2 ap2
  reqEqWhen isDecl2 (← SP.and ap2_0 m8) (← SP.const 4#64)
  reqEqWhen isDecl2 (← SP.and (← SP.shr ap2_0 24) m8) (← SP.const 2#64)
  reqEqWhen isDecl2 (← SP.and (← SP.shr ap2_0 8) m16) j
  reqEqWhen isDecl2 (← SP.and ap2_3 m32) (← SP.and cp2_3 m32)
  reqEqWhen isDecl2 (← SP.and ap2_2 m32) curExpr
  let nextAbsE ← SP.shr ap2_2 32
  let parentCtx2 ← SP.and cp2_1 m32
  let p2NextSt ← SP.hashAlloc isDecl2 ctxPtr ctorRecPtr parentCtx2 nextLink
  let _ ← SP.call isDecl2 selfId (← mkA0 nextAbsE (← SP.addK j 1#64) (← SP.const 2#64) z) p2NextSt
  SP.mux p0 (← SP.mux p0Step p0Rec p0ToP1) (← SP.mux p1 (← SP.mux p1Step p1Rec flags) one)

/-- **`R_20: ind_check_minor_rhs`** (`cost = 1`, **0 sponges, 0 muls**):
Verifies ONE constructor `r`'s canonical minor premise type (`sub = 0, 1`) and canonical
`RecRuleSchema` `ι`-reduction RHS (`sub = 2`), plus reusable consecutive-`bvar` application spine
peeler (`sub = 3`). -/
def zlIndCheckMinorRhsSrc : SemSrc := SP.region 20 "ind_check_minor_rhs" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openEntId ← SP.const 12#64
  let premId ← SP.const 13#64
  let lvlEqId ← SP.const 16#64
  let selfId ← SP.const 20#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let m32 ← SP.const 0xFFFFFFFF#64
  let emptyC ← SP.const emptyCtxBv
  let a0 ← SP.arg0
  let stPtr ← SP.arg1
  let curExpr ← SP.and a0 m32
  let idx ← SP.and (← SP.shr a0 32) m16
  let sub ← SP.and (← SP.shr a0 48) m8
  let aux8 ← SP.shr a0 56
  let (ctxPtr, ctorRecPtr, rAndAux, recUlstOrTarget) ← SP.hashRead one stPtr
  let (bundlePtr, indMetaPtr) ← SP.consRead one ctxPtr
  let (_, recId, metaWord, _) ← SP.hashRead one indMetaPtr
  let indUlst ← SP.and metaWord m32
  let np ← SP.and (← SP.shr metaWord 40) m8
  let ni ← SP.and (← SP.shr metaWord 48) m8
  let numCtors ← SP.shr metaWord 56
  let (ctorId, cMeta, fieldsArr, _) ← SP.hashRead one ctorRecPtr
  let (_, _, recFieldsArr, _) ← SP.hashRead one (← SP.addK ctorRecPtr 2#64)
  let mR ← SP.and (← SP.shr cMeta 32) m16
  let numRecs ← SP.shr cMeta 48
  let rIdx ← SP.and rAndAux m16
  let liftArr ← SP.shr rAndAux 16
  let s0 ← SP.isZero sub
  let s1 ← SP.eq sub one
  let s2 ← SP.eq sub (← SP.const 2#64)
  let s3 ← SP.eq sub (← SP.const 3#64)
  reqMask (← SP.or (← SP.or s0 s1) (← SP.or s2 s3))
  let premArg1 ← pk32 bundlePtr emptyC
  let mkA0 (e iv sb ax : Nat) : SP Nat := do
    let w1 ← SP.or (← SP.and e m32) (← SP.shl iv 32)
    let w2 ← SP.or w1 (← SP.shl sb 48)
    SP.or w2 (← SP.shl ax 56)
  -- `sub = 3` (`PEEL_BVAR_SPINE`): peel `idx` args `[bvar (start + idx - 1) .. bvar start]` (`start = rAndAux`), return head `exprIdx`.
  let s3Step ← SP.and s3 (← SP.neZero idx)
  let eS3 ← SP.call s3Step openEntId curExpr bundlePtr
  let (mS3, _, kS3, _) ← SP.hashRead s3Step eS3
  reqEqWhen s3Step (← SP.and mS3 m8) (← SP.const 4#64)
  let (fS3, aS3) ← sp32 kS3
  let eaS3 ← SP.call s3Step openEntId aS3 bundlePtr
  let (maS3, d1S3, _, _) ← SP.hashRead s3Step eaS3
  reqEqWhen s3Step (← SP.and maS3 m8) z
  reqEqWhen s3Step d1S3 rAndAux
  let s3NextSt ← SP.hashAlloc s3Step ctxPtr ctorRecPtr (← SP.addK rAndAux 1#64) z
  let s3Rec ← SP.call s3Step selfId (← mkA0 fS3 (← SP.subK idx 1#64) (← SP.const 3#64) z) s3NextSt
  let s3Out ← SP.mux s3Step s3Rec curExpr
  -- `sub = 0` (`WALK_MINOR_FIELDS`, `idx = 0 .. mR`):
  let s0Step ← SP.and s0 (← SP.ltu idx mR)
  let s0Done ← SP.and s0 (← SP.not (← SP.ltu idx mR))
  let eS0 ← SP.call s0Step openEntId curExpr bundlePtr
  let (mS0, _, kS0, _) ← SP.hashRead s0Step eS0
  reqEqWhen s0Step (← SP.and mS0 m8) (← SP.const 6#64)
  let (domS0, bodyS0) ← sp32 kS0
  let (expFieldTy, _) ← SP.consRead s0Step (← SP.add fieldsArr idx)
  let ef0 ← SP.call s0Step openEntId expFieldTy bundlePtr
  let (mf0, _) ← SP.consRead s0Step ef0
  let fRng ← SP.and (← SP.shr mf0 16) m16
  let fNoLift ← SP.and s0Step (← leM fRng idx)
  let fNeedLift ← SP.and s0Step (← SP.ltu idx fRng)
  reqEqWhen fNoLift domS0 expFieldTy
  let (_, liftSpec0) ← SP.consRead fNeedLift (← SP.add liftArr idx)
  let lp0 ← SP.call fNeedLift premId liftSpec0 premArg1
  let (lp0_0, _, lp0_2, lp0_3) ← SP.hashRead fNeedLift lp0
  reqEqWhen fNeedLift (← SP.and lp0_0 m8) (← SP.const 4#64)
  reqEqWhen fNeedLift (← SP.and (← SP.shr lp0_0 24) m8) one
  reqEqWhen fNeedLift (← SP.and (← SP.shr lp0_0 8) m16) idx
  reqEqWhen fNeedLift (← SP.and lp0_3 m32) (← SP.addK rIdx 1#64)
  reqEqWhen fNeedLift (← SP.and lp0_2 m32) expFieldTy
  reqEqWhen fNeedLift (← SP.shr lp0_2 32) domS0
  let _ ← SP.call s0Step selfId (← mkA0 bodyS0 (← SP.addK idx 1#64) z z) stPtr
  let _ ← SP.call s0Done selfId (← mkA0 curExpr z one z) stPtr
  -- `sub = 1` (`WALK_MINOR_IHS`, `idx = 0 .. numRecs`):
  let s1Step ← SP.and s1 (← SP.ltu idx numRecs)
  let s1Done ← SP.and s1 (← SP.not (← SP.ltu idx numRecs))
  let eS1 ← SP.call s1Step openEntId curExpr bundlePtr
  let (mS1, _, kS1, _) ← SP.hashRead s1Step eS1
  reqEqWhen s1Step (← SP.and mS1 m8) (← SP.const 6#64)
  let (ihDom, bodyS1) ← sp32 kS1
  let (rfPack1, _) ← SP.consRead s1Step (← SP.add recFieldsArr idx)
  let kT ← SP.and rfPack1 m16
  let nYsT ← SP.and (← SP.shr rfPack1 16) m16
  -- Fast structural IH check (`nYs == 0`, `ni == 0`: `App (bvar (r + mR + t)) (bvar (mR - 1 - kT + t))`):
  reqEqWhen s1Step nYsT z
  reqEqWhen s1Step ni z
  let eIh ← SP.call s1Step openEntId ihDom bundlePtr
  let (mIh, _, kIh, _) ← SP.hashRead s1Step eIh
  reqEqWhen s1Step (← SP.and mIh m8) (← SP.const 4#64)
  let (ihF, ihA) ← sp32 kIh
  let eIhF ← SP.call s1Step openEntId ihF bundlePtr
  let (mIhF, d1IhF, _, _) ← SP.hashRead s1Step eIhF
  reqEqWhen s1Step (← SP.and mIhF m8) z
  reqEqWhen s1Step d1IhF (← SP.add (← SP.add rIdx mR) idx)
  let eIhA ← SP.call s1Step openEntId ihA bundlePtr
  let (mIhA, d1IhA, _, _) ← SP.hashRead s1Step eIhA
  reqEqWhen s1Step (← SP.and mIhA m8) z
  reqEqWhen s1Step d1IhA (← SP.add (← SP.sub (← SP.subK mR 1#64) kT) idx)
  let _ ← SP.call s1Step selfId (← mkA0 bodyS1 (← SP.addK idx 1#64) one z) stPtr
  -- `s1Done`: minor return type `App (bvar (r + mR + numRecs)) (mkApps (ctor_r indUlst) (paramBVars ++ fieldBVars))` (for `ni == 0`):
  reqEqWhen s1Done ni z
  let eRes1 ← SP.call s1Done openEntId curExpr bundlePtr
  let (mRes1, _, kRes1, _) ← SP.hashRead s1Done eRes1
  reqEqWhen s1Done (← SP.and mRes1 m8) (← SP.const 4#64)
  let (motApp, ctorApp) ← sp32 kRes1
  let eMot1 ← SP.call s1Done openEntId motApp bundlePtr
  let (mMot1, d1Mot1, _, _) ← SP.hashRead s1Done eMot1
  reqEqWhen s1Done (← SP.and mMot1 m8) z
  reqEqWhen s1Done d1Mot1 (← SP.add (← SP.add rIdx mR) numRecs)
  let spFieldsSt ← SP.hashAlloc s1Done ctxPtr ctorRecPtr numRecs z
  let afterFields ← SP.call s1Done selfId (← mkA0 ctorApp mR (← SP.const 3#64) z) spFieldsSt
  let parStart ← SP.add (← SP.add (← SP.add numRecs mR) rIdx) one
  let spParSt ← SP.hashAlloc s1Done ctxPtr ctorRecPtr parStart z
  let ctorHead ← SP.call s1Done selfId (← mkA0 afterFields np (← SP.const 3#64) z) spParSt
  let eCH ← SP.call s1Done openEntId ctorHead bundlePtr
  let (mCH, d1CH, _, auxCH) ← SP.hashRead s1Done eCH
  reqEqWhen s1Done (← SP.and mCH m8) (← SP.const 3#64)
  reqEqWhen s1Done d1CH ctorId
  let chUlst ← SP.shr auxCH 32
  let chUDiff ← SP.and s1Done (← SP.not (← SP.eq chUlst indUlst))
  let _ ← SP.call chUDiff lvlEqId (← pk32 chUlst indUlst) bundlePtr
  -- `sub = 2` (`CHECK_RHS_LAM_AND_BODY`): `aux8 = 0` peels `idx` `Lam`s; `aux8 = 1` peels `idx` `ihVal`s + `mR` fields + checks `minor_r` head.
  let s2Lam ← SP.and s2 (← SP.isZero aux8)
  let s2LamStep ← SP.and s2Lam (← SP.neZero idx)
  let s2LamDone ← SP.and s2Lam (← SP.isZero idx)
  let eL2 ← SP.call s2LamStep openEntId curExpr bundlePtr
  let (mL2, _, kL2, _) ← SP.hashRead s2LamStep eL2
  reqEqWhen s2LamStep (← SP.and mL2 m8) (← SP.const 5#64)
  let (_, bodyL2) ← sp32 kL2
  let _ ← SP.call s2LamStep selfId (← mkA0 bodyL2 (← SP.subK idx 1#64) (← SP.const 2#64) z) stPtr
  let _ ← SP.call s2LamDone selfId (← mkA0 curExpr numRecs (← SP.const 2#64) one) stPtr
  let s2Ih ← SP.and s2 (← SP.eq aux8 one)
  let s2IhStep ← SP.and s2Ih (← SP.neZero idx)
  let s2IhDone ← SP.and s2Ih (← SP.isZero idx)
  let eB2 ← SP.call s2IhStep openEntId curExpr bundlePtr
  let (mB2, _, kB2, _) ← SP.hashRead s2IhStep eB2
  reqEqWhen s2IhStep (← SP.and mB2 m8) (← SP.const 4#64)
  let (fB2, ihVal) ← sp32 kB2
  let tIdx2 ← SP.subK idx 1#64
  let (rfPack2, _) ← SP.consRead s2IhStep (← SP.add recFieldsArr tIdx2)
  let kT2 ← SP.and rfPack2 m16
  reqEqWhen s2IhStep (← SP.and (← SP.shr rfPack2 16) m16) z
  -- `ihVal = App (mkApps (const recId recUlst) headBVars) (bvar (mR - 1 - kT2))`:
  let eIV ← SP.call s2IhStep openEntId ihVal bundlePtr
  let (mIV, _, kIV, _) ← SP.hashRead s2IhStep eIV
  reqEqWhen s2IhStep (← SP.and mIV m8) (← SP.const 4#64)
  let (ivF, ivArg) ← sp32 kIV
  let eIVA ← SP.call s2IhStep openEntId ivArg bundlePtr
  let (mIVA, d1IVA, _, _) ← SP.hashRead s2IhStep eIVA
  reqEqWhen s2IhStep (← SP.and mIVA m8) z
  reqEqWhen s2IhStep d1IVA (← SP.sub (← SP.subK mR 1#64) kT2)
  let headLen ← SP.add (← SP.add np one) numCtors
  let spHeadSt ← SP.hashAlloc s2IhStep ctxPtr ctorRecPtr mR z
  let recHead ← SP.call s2IhStep selfId (← mkA0 ivF headLen (← SP.const 3#64) z) spHeadSt
  let eRH ← SP.call s2IhStep openEntId recHead bundlePtr
  let (mRH, d1RH, _, auxRH) ← SP.hashRead s2IhStep eRH
  reqEqWhen s2IhStep (← SP.and mRH m8) (← SP.const 3#64)
  reqEqWhen s2IhStep d1RH recId
  let rhUlst ← SP.shr auxRH 32
  let rhUDiff ← SP.and s2IhStep (← SP.not (← SP.eq rhUlst recUlstOrTarget))
  let _ ← SP.call rhUDiff lvlEqId (← pk32 rhUlst recUlstOrTarget) bundlePtr
  let _ ← SP.call s2IhStep selfId (← mkA0 fB2 tIdx2 (← SP.const 2#64) one) stPtr
  -- `s2IhDone`: peel `mR` field bvars `[bvar (mR - 1) .. bvar 0]` and verify head is `bvar (mR + numCtors - 1 - rIdx)`:
  let spF2St ← SP.hashAlloc s2IhDone ctxPtr ctorRecPtr z z
  let minorHead ← SP.call s2IhDone selfId (← mkA0 curExpr mR (← SP.const 3#64) z) spF2St
  let eMH ← SP.call s2IhDone openEntId minorHead bundlePtr
  let (mMH, d1MH, _, _) ← SP.hashRead s2IhDone eMH
  reqEqWhen s2IhDone (← SP.and mMH m8) z
  reqEqWhen s2IhDone d1MH (← SP.sub (← SP.subK (← SP.add mR numCtors) 1#64) rIdx)
  SP.mux s3 s3Out one

/-- **`R_21: ind_check_rec_inst`** (`cost = 1`):
Checks one closed recursor instantiation (`smallOnly` guard via `R_17`, canonical `recType`,
calls `R_20` for every constructor's minor premise & `RecRuleSchema` `ι`-rule, and verifies all
`1 + K` synthesized `DOM_ENV_LEAF` entries in `deltaLeavesArr`). -/
def zlIndCheckRecInstSrc : SemSrc := SP.region 21 "ind_check_rec_inst" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openEntId ← SP.const 12#64
  let swarId ← SP.const 17#64
  let posId ← SP.const 18#64
  let minorId ← SP.const 20#64
  let selfId ← SP.const 21#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let m32 ← SP.const 0xFFFFFFFF#64
  let lvlFlag ← SP.const 0x100000000#64
  let dEL ← SP.const domEnvLeafBv
  let a0 ← SP.arg0
  let stPtr ← SP.arg1
  let curExpr ← SP.and a0 m32
  let idx ← SP.and (← SP.shr a0 32) m16
  let phase ← SP.shr a0 48
  let (ctxPtr, recInstPtr, deltaLeavesArr, leafBase) ← SP.hashRead one stPtr
  let (bundlePtr, indMetaPtr) ← SP.consRead one ctxPtr
  let (_, recId, metaWord, arrsWord) ← SP.hashRead one indMetaPtr
  let (_, _, ctorInfoArr, smallOnly) ← SP.hashRead one (← SP.addK indMetaPtr 2#64)
  let indUlst ← SP.and metaWord m32
  let indNumLParams ← SP.and (← SP.shr metaWord 32) m8
  let np ← SP.and (← SP.shr metaWord 40) m8
  let ni ← SP.and (← SP.shr metaWord 48) m8
  let numCtors ← SP.shr metaWord 56
  let (paramTysArr, _) ← sp32 arrsWord
  let (motAndUlst, tyAndNumUs, recRulesArr, minorAuxArr) ← SP.hashRead one recInstPtr
  let (motiveLvlIdx, recUlstIdx) ← sp32 motAndUlst
  let (recTypeIdx, recNumUs) ← sp32 tyAndNumUs
  let ph0 ← SP.isZero phase
  let ph1 ← SP.eq phase one
  let ph2 ← SP.eq phase (← SP.const 2#64)
  reqMask (← SP.or (← SP.or ph0 ph1) ph2)
  let mkA0 (e iv ph : Nat) : SP Nat := do
    SP.or (← SP.or (← SP.and e m32) (← SP.shl iv 32)) (← SP.shl ph 48)
  -- `phase = 0` (`ENTRY`): enforce `smallOnly` guard, verify `recType` closed & leaf hash, transition to `phase = 1`.
  let swMot ← SP.call ph0 swarId motiveLvlIdx bundlePtr
  let (motLo, motHi, _, _) ← SP.hashRead ph0 swMot
  let motIsZero ← SP.isZero (← SP.or motLo motHi)
  let isSmall ← SP.and ph0 (← SP.neZero smallOnly)
  let isLarge ← SP.and ph0 (← SP.isZero smallOnly)
  -- HARD `Prop` LARGE-ELIMINATION GUARD:
  reqWhen isSmall motIsZero
  reqEqWhen isSmall recNumUs indNumLParams
  reqEqWhen isSmall recUlstIdx indUlst
  reqEqWhen isLarge recNumUs (← SP.addK indNumLParams 1#64)
  let lRecPtr ← SP.call ph0 openEntId (← SP.or recUlstIdx lvlFlag) bundlePtr
  let (lRecM, _, lRecKids, _) ← SP.hashRead ph0 lRecPtr
  let (ul0, ul1, ul2, ul3) ← SP.hashRead ph0 (← SP.addK lRecPtr 2#64)
  reqEqWhen isLarge (← SP.and lRecM m8) (← SP.const 6#64)
  let (lHd, lTl) ← sp32 lRecKids
  reqEqWhen isLarge lHd motiveLvlIdx
  reqEqWhen isLarge lTl indUlst
  reqEqWhen ph0 (← SP.shr lRecM 16) recNumUs
  reqEqWhen ph0 (← SP.and (← SP.shr lRecM 8) one) z
  let eRT ← SP.call ph0 openEntId recTypeIdx bundlePtr
  let (mRT, _) ← SP.consRead ph0 eRT
  reqEqWhen ph0 (← SP.shr mRT 16) z
  reqEqWhen ph0 (← SP.and (← SP.shr mRT 8) one) z
  let (rt0, rt1, rt2, rt3) ← SP.hashRead ph0 (← SP.addK eRT 2#64)
  let hasUs0 ← SP.and ph0 (← SP.neZero recNumUs)
  let (pr0, pr1, pr2, pr3) ← hashInstBody hasUs0 z ul0 ul1 ul2 ul3 rt0 rt1 rt2 rt3
  let rr0 ← SP.mux hasUs0 pr0 rt0
  let rr1 ← SP.mux hasUs0 pr1 rt1
  let rr2 ← SP.mux hasUs0 pr2 rt2
  let rr3 ← SP.mux hasUs0 pr3 rt3
  let recMetaWord ← SP.or recNumUs (← SP.const 0x400#64) -- `ZoleanDeclKind::Rec = 4`
  let recLeaf ← h8 ph0 dEL z recId recMetaWord rr0 rr1 rr2 rr3
  let (_, expRecLeafPtr) ← SP.consRead ph0 (← SP.add deltaLeavesArr leafBase)
  reqHashEqWhen ph0 recLeaf (← SP.hashRead ph0 expRecLeafPtr)
  let _ ← SP.call ph0 selfId (← mkA0 recTypeIdx z one) stPtr
  -- `phase = 1` (`PEEL_PARAMS_AND_MOTIVE`, `idx = 0..np`):
  let p1Step ← SP.and ph1 (← SP.ltu idx np)
  let p1Done ← SP.and ph1 (← SP.not (← SP.ltu idx np))
  let e1 ← SP.call ph1 openEntId curExpr bundlePtr
  let (m1, _, k1, _) ← SP.hashRead ph1 e1
  reqEqWhen ph1 (← SP.and m1 m8) (← SP.const 6#64)
  let (dom1, body1) ← sp32 k1
  let (_, expPar1) ← SP.consRead p1Step (← SP.add paramTysArr idx)
  reqEqWhen p1Step dom1 expPar1
  let _ ← SP.call p1Step selfId (← mkA0 body1 (← SP.addK idx 1#64) one) stPtr
  -- `p1Done`: `dom1` is `motive : (major : I params) -> Sort motiveLvlIdx` (for `ni == 0`):
  reqEqWhen p1Done ni z
  let eMot ← SP.call p1Done openEntId dom1 bundlePtr
  let (mMot, _, kMot, _) ← SP.hashRead p1Done eMot
  reqEqWhen p1Done (← SP.and mMot m8) (← SP.const 6#64)
  let (motMaj, motRet) ← sp32 kMot
  let majPos0 ← SP.or (← SP.or motMaj (← SP.shl one 32)) (← SP.shl np 52)
  let _ ← SP.call p1Done posId majPos0 ctxPtr
  let eMR ← SP.call p1Done openEntId motRet bundlePtr
  let (mMR, _, _, auxMR) ← SP.hashRead p1Done eMR
  reqEqWhen p1Done (← SP.and mMR m8) (← SP.const 2#64)
  reqEqWhen p1Done (← SP.shr auxMR 32) motiveLvlIdx
  let _ ← SP.call p1Done selfId (← mkA0 body1 z (← SP.const 2#64)) stPtr
  -- `phase = 2` (`MINORS_AND_RULES`, `idx = 0..numCtors`):
  let p2Step ← SP.and ph2 (← SP.ltu idx numCtors)
  let p2Done ← SP.and ph2 (← SP.not (← SP.ltu idx numCtors))
  let e2 ← SP.call ph2 openEntId curExpr bundlePtr
  let (m2, _, k2, _) ← SP.hashRead ph2 e2
  reqEqWhen ph2 (← SP.and m2 m8) (← SP.const 6#64)
  let (dom2, body2) ← sp32 k2
  let (ctorId2, ctorRecPtr2) ← SP.consRead p2Step (← SP.add ctorInfoArr idx)
  let (_, cMeta2, _, _) ← SP.hashRead p2Step ctorRecPtr2
  let mR2 ← SP.and (← SP.shr cMeta2 32) m16
  let (rhsIdx2, _) ← SP.consRead p2Step (← SP.add recRulesArr idx)
  let (_, liftArr2) ← SP.consRead p2Step (← SP.add minorAuxArr idx)
  let minorSt ← SP.hashAlloc p2Step ctxPtr ctorRecPtr2 (← SP.or idx (← SP.shl liftArr2 16)) recUlstIdx
  -- Verify minor premise type (`R_20 sub = 0`):
  let _ ← SP.call p2Step minorId (← SP.and dom2 m32) minorSt
  -- Verify `rhsIdx2` (`R_20 sub = 2`, `aux8 = 0`, `nLams = np + 1 + numCtors + mR2`):
  let nLams ← SP.add (← SP.add (← SP.add np one) numCtors) mR2
  let rhsArg0 ← SP.or (← SP.or (← SP.and rhsIdx2 m32) (← SP.shl nLams 32)) (← SP.shl (← SP.const 2#64) 48)
  let _ ← SP.call p2Step minorId rhsArg0 minorSt
  -- Verify `RecRuleSchema` leaf hash in `deltaLeavesArr[leafBase + 1 + idx]`:
  let eRhs ← SP.call p2Step openEntId rhsIdx2 bundlePtr
  let (mRhs, _) ← SP.consRead p2Step eRhs
  reqEqWhen p2Step (← SP.shr mRhs 16) z
  let (rh0, rh1, rh2, rh3) ← SP.hashRead p2Step (← SP.addK eRhs 2#64)
  let lRecPtr2 ← SP.call p2Step openEntId (← SP.or recUlstIdx lvlFlag) bundlePtr
  let (ul2_0, ul2_1, ul2_2, ul2_3) ← SP.hashRead p2Step (← SP.addK lRecPtr2 2#64)
  let hasUs2 ← SP.and p2Step (← SP.neZero recNumUs)
  let (pr2_0, pr2_1, pr2_2, pr2_3) ← hashInstBody hasUs2 z ul2_0 ul2_1 ul2_2 ul2_3 rh0 rh1 rh2 rh3
  let rrh0 ← SP.mux hasUs2 pr2_0 rh0
  let rrh1 ← SP.mux hasUs2 pr2_1 rh1
  let rrh2 ← SP.mux hasUs2 pr2_2 rh2
  let rrh3 ← SP.mux hasUs2 pr2_3 rh3
  let nKeepPre ← SP.add (← SP.add np one) numCtors
  let nBefore ← SP.add nKeepPre ni
  let nCargs ← SP.add np mR2
  let fw3 ← SP.or (← SP.or nBefore (← SP.shl nCargs 16))
    (← SP.or (← SP.shl nKeepPre 32) (← SP.shl np 48))
  let sch ← h8 p2Step fw3 nKeepPre ctorId2 recNumUs rrh0 rrh1 rrh2 rrh3
  let rrLeaf ← h8 p2Step dEL (← SP.const 2#64) recId ctorId2 sch.1 sch.2.1 sch.2.2.1 sch.2.2.2
  let (_, expRrLeafPtr) ← SP.consRead p2Step (← SP.add deltaLeavesArr (← SP.add (← SP.addK leafBase 1#64) idx))
  reqHashEqWhen p2Step rrLeaf (← SP.hashRead p2Step expRrLeafPtr)
  let _ ← SP.call p2Step selfId (← mkA0 body2 (← SP.addK idx 1#64) (← SP.const 2#64)) stPtr
  -- `p2Done`: major binder (`VALID_IND_APP` at `depth = 1 + numCtors`) & result `App (bvar (numCtors + 1)) (bvar 0)`:
  let maj2Pos0 ← SP.or (← SP.or (← SP.or dom2 (← SP.shl one 32))
    (← SP.shl (← SP.addK numCtors 1#64) 40)) (← SP.shl np 52)
  let _ ← SP.call p2Done posId maj2Pos0 ctxPtr
  let eFin ← SP.call p2Done openEntId body2 bundlePtr
  let (mFin, _, kFin, _) ← SP.hashRead p2Done eFin
  reqEqWhen p2Done (← SP.and mFin m8) (← SP.const 4#64)
  let (finF, finA) ← sp32 kFin
  let eFF ← SP.call p2Done openEntId finF bundlePtr
  let (mFF, d1FF, _, _) ← SP.hashRead p2Done eFF
  reqEqWhen p2Done (← SP.and mFF m8) z
  reqEqWhen p2Done d1FF (← SP.addK numCtors 1#64)
  let eFA ← SP.call p2Done openEntId finA bundlePtr
  let (mFA, d1FA, _, _) ← SP.hashRead p2Done eFA
  reqEqWhen p2Done (← SP.and mFA m8) z
  reqEqWhen p2Done d1FA z
  return one

/-- **`R_22: ind_merkle_fold`** (`cost = 1`, **0 muls**):
* `mode = 0`: builds binary `TurboShake12` Merkle root bottom-up over `leavesArr[base .. base + 2^d)`
  (padding `idx >= cnt` with `zeroHash256`).
* `mode = 1`: lifts `curRoot` from `srcDepth` up to `targetDepth` by right-hashing with canonical
  inductively-computed zero-subtree hashes `Z_i` (`Z_0 = 0#256, Z_{i+1} = hashPair(Z_i, Z_i)`). -/
def zlIndMerkleFoldSrc : SemSrc := SP.region 22 "ind_merkle_fold" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let selfId ← SP.const 22#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let a0 ← SP.arg0
  let stPtr ← SP.arg1
  let mode ← SP.and a0 m8
  let m0 ← SP.isZero mode
  let m1 ← SP.eq mode one
  reqMask (← SP.or m0 m1)
  -- `mode = 0` (`BUILD_DELTA_TREE`): `a0 = 0 | (depth << 8) | (baseIdx << 16)`, `stPtr = (leavesArr, cnt)`
  let d0 ← SP.and (← SP.shr a0 8) m8
  let base0 ← SP.shr a0 16
  let isBr0 ← SP.and m0 (← SP.neZero d0)
  let isLf0 ← SP.and m0 (← SP.isZero d0)
  reqLtWhen m0 d0 (← SP.const 16#64)
  let d0m1 ← SP.subK d0 1#64
  -- Compute `half = 1 << (d0 - 1)` via 4-bit shift cascade (`d0 < 16`):
  let b0 ← SP.bit0 d0m1
  let s0 ← SP.mux b0 (← SP.const 2#64) one
  let b1 ← SP.bit0 (← SP.shr d0m1 1)
  let s1 ← SP.mux b1 (← SP.shl s0 2) s0
  let b2 ← SP.bit0 (← SP.shr d0m1 2)
  let s2 ← SP.mux b2 (← SP.shl s1 4) s1
  let b3 ← SP.bit0 (← SP.shr d0m1 3)
  let half ← SP.mux b3 (← SP.shl s2 8) s2
  let lArg0 ← SP.or (← SP.shl d0m1 8) (← SP.shl base0 16)
  let rArg0 ← SP.or (← SP.shl d0m1 8) (← SP.shl (← SP.add base0 half) 16)
  let lPtr0 ← SP.call isBr0 selfId lArg0 stPtr
  let rPtr0 ← SP.call isBr0 selfId rArg0 stPtr
  let (l0, l1, l2, l3) ← SP.hashRead isBr0 lPtr0
  let (r0, r1, r2, r3) ← SP.hashRead isBr0 rPtr0
  let (p0, p1, p2, p3) ← h8 isBr0 l0 l1 l2 l3 r0 r1 r2 r3
  let brPtr0 ← SP.hashAlloc isBr0 p0 p1 p2 p3
  let (leavesArr, cnt0) ← SP.consRead isLf0 stPtr
  let inB0 ← SP.ltu base0 cnt0
  let (_, lfPtr0) ← SP.consRead (← SP.and isLf0 inB0) (← SP.add leavesArr base0)
  let zPtr0 ← SP.hashAlloc (← SP.and isLf0 (← SP.not inB0)) z z z z
  let out0 ← SP.mux isBr0 brPtr0 (← SP.mux inB0 lfPtr0 zPtr0)
  -- `mode = 1` (`LIFT_WITH_ZEROS`): `a0 = 1 | (curI << 8) | (srcD << 16) | (tgtD << 24)`, `stPtr = (curRootPtr, zeroSubPtr)`
  let curI ← SP.and (← SP.shr a0 8) m8
  let srcD ← SP.and (← SP.shr a0 16) m8
  let tgtD ← SP.and (← SP.shr a0 24) m8
  let (curRootPtr, zSubPtr) ← SP.consRead m1 stPtr
  let step1 ← SP.and m1 (← SP.ltu curI tgtD)
  let doLift ← SP.and step1 (← leM srcD curI)
  let (cr0, cr1, cr2, cr3) ← SP.hashRead doLift curRootPtr
  let (zs0, zs1, zs2, zs3) ← SP.hashRead step1 zSubPtr
  let (nr0, nr1, nr2, nr3) ← h8 doLift cr0 cr1 cr2 cr3 zs0 zs1 zs2 zs3
  let liftedPtr ← SP.hashAlloc doLift nr0 nr1 nr2 nr3
  let nextRootPtr ← SP.mux doLift liftedPtr curRootPtr
  let (nz0, nz1, nz2, nz3) ← h8 step1 zs0 zs1 zs2 zs3 zs0 zs1 zs2 zs3
  let nextZPtr ← SP.hashAlloc step1 nz0 nz1 nz2 nz3
  let nextSt1 ← SP.consAlloc step1 nextRootPtr nextZPtr
  let nextArg1 ← SP.or (← SP.or one (← SP.shl (← SP.addK curI 1#64) 8))
    (← SP.or (← SP.shl srcD 16) (← SP.shl tgtD 24))
  let rec1 ← SP.call step1 selfId nextArg1 nextSt1
  let out1 ← SP.mux step1 rec1 curRootPtr
  let _ := m16
  SP.mux m0 out0 out1

/-- **`R_23: custom_ind_root`** (`cost = 2`, **0 muls**):
End-to-end entry region for `ZoleanEntryMode::CustomInductive` (`mode_flag = 2`):
1. Authenticates verifier's 48B `baseEnvRoot` (`0` pre-trusted custom inductive entries);
2. Builds `tmpMerkleRoot = baseEnv ∪ {indId : indType}` (`0` ctors, `0` recursor) and certifies
   `tmpBundle` via `R_4`;
3. Checks `indId >= customIndConstIdBase`, strict ID monotonicity `indId < recId < ctor_0 < ...`,
   `indType` closed & `IND_FREE` & well-sorted, SWAR `(resLo, resHi)` via `R_17`;
4. Loops over all `K` constructors (`R_19`: strict positivity, field sorts, SWAR universe bounds,
   `smallOnly`), verifies `smallOnly` matches `indMetaPtr`;
5. Loops over all `nRecInsts` recursor instantiations (`R_21`: `smallOnly` guard, canonical `#REC`
   type, `R_20` minor & `ι`-rule checks, `DOM_ENV_LEAF` synthesis);
6. Folds `deltaMerkleRoot` + lifts `(baseMerkleRoot, deltaMerkleRoot)` via `R_22` to synthesize
   `extMerkleRoot`, verifies `extBundle` matches `extMerkleRoot` bit-for-bit;
7. Calls `R_0: zklean_root` on `(extHdrPtr, 2#64)` to verify the theorem proof in `extEnv`,
   folds bus ports via `R_3`, and settles against `baseEnvRoot` (`mode_flag = 2`). -/
def zlCustomIndRootSrc : SemSrc := SP.region 23 "custom_ind_root" 2 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let two ← SP.const 2#64
  let rootId ← SP.const 0#64
  let busId ← SP.const 3#64
  let buildId ← SP.const 4#64
  let openEntId ← SP.const 12#64
  let premId ← SP.const 13#64
  let swarId ← SP.const 17#64
  let posId ← SP.const 18#64
  let ctorChkId ← SP.const 19#64
  let recInstId ← SP.const 21#64
  let foldId ← SP.const 22#64
  let selfId ← SP.const 23#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let m32 ← SP.const 0xFFFFFFFF#64
  let emptyC ← SP.const emptyCtxBv
  let dEL ← SP.const domEnvLeafBv
  let hdrPtr ← SP.arg0
  let modeArg ← SP.arg1
  -- Support internal helper loop calls (`modeArg != 0`) so `R_23` stays compact:
  -- * `modeArg == 0`: top-level entry (`hdrPtr = customHdrPtr`)
  -- * `modeArg` low byte `1`: param/ctor loop helper
  -- * `modeArg` low byte `2`: recInst loop helper
  let loopKind ← SP.and modeArg m8
  let isEntry ← SP.isZero loopKind
  let isCtorLoop ← SP.eq loopKind one
  let isRecLoop ← SP.eq loopKind two
  let isIndWalk ← SP.eq loopKind (← SP.const 3#64)
  reqMask (← SP.or (← SP.or isEntry isCtorLoop) (← SP.or isRecLoop isIndWalk))
  -- Helper `isIndWalk` (`loopKind = 3`): walks `np` params + `ni` indices of `indType` down to `Sort uRes`:
  -- `arg0 = curExpr | (idx << 32)`, `arg1 = 3 | (stPtr << 8)` where `stPtr = (tmpBundle, paramTysArr, idxTysArr, np_ni_uRes)`
  let walkStPtr ← SP.shr modeArg 8
  let (wBundle, wParArr, wIdxArr, wMeta) ← SP.hashRead isIndWalk walkStPtr
  let wExpr ← SP.and hdrPtr m32
  let wIdx ← SP.shr hdrPtr 32
  let wNp ← SP.and wMeta m8
  let wNi ← SP.and (← SP.shr wMeta 8) m8
  let wURes ← SP.shr wMeta 32
  let wTot ← SP.add wNp wNi
  let wStep ← SP.and isIndWalk (← SP.ltu wIdx wTot)
  let wDone ← SP.and isIndWalk (← SP.not (← SP.ltu wIdx wTot))
  let eW ← SP.call isIndWalk openEntId wExpr wBundle
  let (mW, _, kW, auxW) ← SP.hashRead isIndWalk eW
  reqEqWhen wStep (← SP.and mW m8) (← SP.const 6#64)
  let (domW, bodyW) ← sp32 kW
  let wInPar ← SP.ltu wIdx wNp
  let wArr ← SP.mux wInPar wParArr wIdxArr
  let wOff ← SP.mux wInPar wIdx (← SP.sub wIdx wNp)
  let (_, expWTy) ← SP.consRead wStep (← SP.add wArr wOff)
  reqEqWhen wStep domW expWTy
  let _ ← SP.call wStep selfId (← pk32 bodyW (← SP.addK wIdx 1#64)) modeArg
  reqEqWhen wDone (← SP.and mW m8) two
  reqEqWhen wDone (← SP.shr auxW 32) wURes
  -- Helper `isCtorLoop` (`loopKind = 1`): iterates `r = 0..K-1`, checking strict ID monotonicity, `R_19`, and ctor `DOM_ENV_LEAF`.
  -- `arg0 = r | (allPropSoFar << 32)`, `arg1 = 1 | (cLoopSt << 8)` where `cLoopSt = (ctxPtr, deltaLeavesArr, prevId, indNumUs)`
  let cLoopSt ← SP.shr modeArg 8
  let (clCtx, clDeltaArr, clPrevId, clNumUs) ← SP.hashRead isCtorLoop cLoopSt
  let (clBundle, clMetaPtr) ← SP.consRead isCtorLoop clCtx
  let (_, _, clMetaW, _) ← SP.hashRead isCtorLoop clMetaPtr
  let (_, _, clCtorArr, _) ← SP.hashRead isCtorLoop (← SP.addK clMetaPtr 2#64)
  let clK ← SP.shr clMetaW 56
  let clR ← SP.and hdrPtr m32
  let clAllProp ← SP.shr hdrPtr 32
  let clStep ← SP.and isCtorLoop (← SP.ltu clR clK)
  let (clCtorId, clCtorRec) ← SP.consRead clStep (← SP.add clCtorArr clR)
  reqLtWhen clStep clPrevId clCtorId
  let (clCidChk, clCMeta, _, _) ← SP.hashRead clStep clCtorRec
  reqEqWhen clStep clCidChk clCtorId
  let clCtorTy ← SP.and clCMeta m32
  let eCT ← SP.call clStep openEntId clCtorTy clBundle
  let (mCT, _) ← SP.consRead clStep eCT
  reqEqWhen clStep (← SP.shr mCT 16) z
  reqEqWhen clStep (← SP.and (← SP.shr mCT 8) one) z
  let ctH ← SP.hashRead clStep (← SP.addK eCT 2#64)
  let indUlstCL ← SP.and clMetaW m32
  let lIndCL ← SP.call (← SP.and clStep (← SP.neZero clNumUs)) openEntId
    (← SP.or indUlstCL (← SP.const 0x100000000#64)) clBundle
  let ulCL ← SP.hashRead (← SP.and clStep (← SP.neZero clNumUs)) (← SP.addK lIndCL 2#64)
  let hasUsCL ← SP.and clStep (← SP.neZero clNumUs)
  let pCT ← hashInstBody hasUsCL z ulCL.1 ulCL.2.1 ulCL.2.2.1 ulCL.2.2.2 ctH.1 ctH.2.1 ctH.2.2.1 ctH.2.2.2
  let rct0 ← SP.mux hasUsCL pCT.1 ctH.1
  let rct1 ← SP.mux hasUsCL pCT.2.1 ctH.2.1
  let rct2 ← SP.mux hasUsCL pCT.2.2.1 ctH.2.2.1
  let rct3 ← SP.mux hasUsCL pCT.2.2.2 ctH.2.2.2
  let ctorLeaf ← h8 clStep dEL z clCtorId (← SP.or clNumUs (← SP.const 0x300#64)) rct0 rct1 rct2 rct3
  let (_, expCtorLeafPtr) ← SP.consRead clStep (← SP.add clDeltaArr (← SP.addK clR 1#64))
  reqHashEqWhen clStep ctorLeaf (← SP.hashRead clStep expCtorLeafPtr)
  let chkSt ← SP.hashAlloc clStep clCtx clCtorRec emptyC z
  let ctorProp ← SP.call clStep ctorChkId (← SP.or clCtorTy (← SP.shl one 56)) chkSt
  let nextAP ← SP.and clAllProp ctorProp
  let nextCLSt ← SP.hashAlloc clStep clCtx clDeltaArr clCtorId clNumUs
  let clRec ← SP.call clStep selfId (← pk32 (← SP.addK clR 1#64) nextAP)
    (← SP.or one (← SP.shl nextCLSt 8))
  let clOut ← SP.mux clStep clRec clAllProp
  -- Helper `isRecLoop` (`loopKind = 2`): iterates `u = 0..nRecInsts-1`, calling `R_21`.
  -- `arg0 = u | (leafOff << 32)`, `arg1 = 2 | (rLoopSt << 8)` where `rLoopSt = (ctxPtr, recInstsArr, deltaLeavesArr, nRecInsts_K)`
  let rLoopSt ← SP.shr modeArg 8
  let (rlCtx, rlInstsArr, rlDeltaArr, rlMeta) ← SP.hashRead isRecLoop rLoopSt
  let (rlNRec, rlK) ← sp32 rlMeta
  let (rlU, rlLeafOff) ← sp32 hdrPtr
  let rlStep ← SP.and isRecLoop (← SP.ltu rlU rlNRec)
  let (_, rlInstPtr) ← SP.consRead rlStep (← SP.add rlInstsArr rlU)
  let rlCallSt ← SP.hashAlloc rlStep rlCtx rlInstPtr rlDeltaArr rlLeafOff
  let _ ← SP.call rlStep recInstId z rlCallSt
  let nextLeafOff ← SP.add (← SP.addK rlLeafOff 1#64) rlK
  let _ ← SP.call rlStep selfId (← pk32 (← SP.addK rlU 1#64) nextLeafOff) modeArg
  -- Top-level entry (`isEntry`):
  let (br0, br1, br2, br3) ← SP.hashRead isEntry hdrPtr
  let (br4, br5, baseCount, baseDepth) ← SP.hashRead isEntry (← SP.addK hdrPtr 2#64)
  let (bm0, bm1, bm2, bm3) ← SP.hashRead isEntry (← SP.addK hdrPtr 4#64)
  let (gh0, gh1, gh2, gh3) ← SP.hashRead isEntry (← SP.addK hdrPtr 6#64)
  let (gh4, gh5, tmpBundlePtr, extHdrPtr) ← SP.hashRead isEntry (← SP.addK hdrPtr 8#64)
  let (indMetaPtr, indTyAndURes, indSortSpec, recInfoWord) ← SP.hashRead isEntry (← SP.addK hdrPtr 10#64)
  let (deltaDepthCnt, deltaLeavesArr, busInfoWord, _) ← SP.hashRead isEntry (← SP.addK hdrPtr 12#64)
  -- 1. Authenticate 48B `baseEnvRoot`:
  reqLtWhen isEntry baseDepth (← SP.const 29#64)
  reqEqWhen isEntry (← SP.shr tmpBundlePtr 32) z
  let dER ← SP.const domEnvRootBv
  let dER1 ← SP.const (domEnvRootBv ^^^ 1#64)
  let calcB ← h8 isEntry dER baseDepth baseCount bm0 bm1 bm2 bm3 z
  reqHashEqWhen isEntry calcB (br0, br1, br2, br3)
  let (bhi0, bhi1, _, _) ← h8 isEntry dER1 bm0 bm1 bm2 bm3 baseCount baseDepth calcB.1
  let expBr5 ← SP.or (← SP.and bhi1 (← SP.const 0xFFFFFFFFFFFFFF00#64)) (← SP.and baseDepth m8)
  reqEqWhen isEntry br4 bhi0
  reqEqWhen isEntry br5 expBr5
  -- 2. Read `indMetaPtr` & enforce custom namespace `customIndConstIdBase <= indId < recId`:
  let (indId, recId, metaWord, arrsWord) ← SP.hashRead isEntry indMetaPtr
  let (resLo, resHi, _, smallOnly) ← SP.hashRead isEntry (← SP.addK indMetaPtr 2#64)
  let indUlst ← SP.and metaWord m32
  let indNumLParams ← SP.and (← SP.shr metaWord 32) m8
  let np ← SP.and (← SP.shr metaWord 40) m8
  let ni ← SP.and (← SP.shr metaWord 48) m8
  let numCtors ← SP.shr metaWord 56
  let (paramTysArr, idxTysArr) ← sp32 arrsWord
  let (indTypeIdx, uResLvlIdx) ← sp32 indTyAndURes
  let (nRecInsts, recInstsArr) ← sp32 recInfoWord
  reqWhen isEntry (← leM (← SP.const customIndConstIdBaseBv) indId)
  reqLtWhen isEntry indId recId
  reqWhen isEntry (← leM indNumLParams (← SP.const 3#64))
  -- 3. Certify `tmpBundle` (`lvlCertArr`, `exprCertArr`, `cutCertArr`) via `R_4`, FIRST verifying
  --    `tmpBundle` Merkle root = `hashPair(baseMerkleRoot, lift(tmpIndLeaf, 0 -> baseDepth))`.
  --    Note: we certify `lvlCertArr` and `exprCertArr` first so `E[indTypeIdx]` is certified,
  --    while `tmpBundle` has zero ctors/rec/RecRuleSchema — only `baseEnv` + `indId : indType`.
  let (tmpDepths, tmpCounts) ← SP.consRead isEntry (← SP.addK tmpBundlePtr 10#64)
  let tmpEnvDepth ← SP.and tmpDepths m8
  let tmpLvlD ← SP.and (← SP.shr tmpDepths 8) m8
  let tmpExprD ← SP.and (← SP.shr tmpDepths 16) m8
  let tmpCutD ← SP.and (← SP.shr tmpDepths 24) m8
  let tmpPortD ← SP.and (← SP.shr tmpDepths 32) m8
  let tmpNL ← SP.and tmpCounts m16
  let tmpNE ← SP.and (← SP.shr tmpCounts 16) m16
  let tmpNCut ← SP.and (← SP.shr tmpCounts 32) m16
  let tmpNPorts ← SP.shr tmpCounts 48
  reqEqWhen isEntry tmpEnvDepth (← SP.addK baseDepth 1#64)
  reqEqWhen isEntry tmpPortD z
  reqEqWhen isEntry tmpNPorts z
  reqHashEqWhen isEntry (← SP.hashRead isEntry (← SP.addK tmpBundlePtr 8#64)) (z, z, z, z)
  reqWhen isEntry (← SP.neZero tmpNE)
  let _ ← SP.call (← SP.and isEntry (← SP.neZero tmpNL)) buildId (← SP.shl tmpLvlD 8) tmpBundlePtr
  let _ ← SP.call isEntry buildId (← SP.or one (← SP.shl tmpExprD 8)) tmpBundlePtr
  -- Open certified `E[indTypeIdx]` to compute exact `tmpIndLeaf`, pin `tmpBundle[0..3]`, then certify `cutCertArr`.
  let eInd ← SP.call isEntry openEntId indTypeIdx tmpBundlePtr
  let (mInd, _) ← SP.consRead isEntry eInd
  reqEqWhen isEntry (← SP.shr mInd 16) z
  reqEqWhen isEntry (← SP.and (← SP.shr mInd 8) one) z
  let indH ← SP.hashRead isEntry (← SP.addK eInd 2#64)
  let lIndPtr ← SP.call (← SP.and isEntry (← SP.neZero indNumLParams)) openEntId
    (← SP.or indUlst (← SP.const 0x100000000#64)) tmpBundlePtr
  let lIndM ← SP.consRead (← SP.and isEntry (← SP.neZero indNumLParams)) lIndPtr
  reqEqWhen (← SP.and isEntry (← SP.neZero indNumLParams)) (← SP.shr lIndM.1 16) indNumLParams
  reqEqWhen (← SP.and isEntry (← SP.neZero indNumLParams)) (← SP.and (← SP.shr lIndM.1 8) one) z
  let ulInd ← SP.hashRead (← SP.and isEntry (← SP.neZero indNumLParams)) (← SP.addK lIndPtr 2#64)
  let hasIndUs ← SP.and isEntry (← SP.neZero indNumLParams)
  let pInd ← hashInstBody hasIndUs z ulInd.1 ulInd.2.1 ulInd.2.2.1 ulInd.2.2.2 indH.1 indH.2.1 indH.2.2.1 indH.2.2.2
  let ri0 ← SP.mux hasIndUs pInd.1 indH.1
  let ri1 ← SP.mux hasIndUs pInd.2.1 indH.2.1
  let ri2 ← SP.mux hasIndUs pInd.2.2.1 indH.2.2.1
  let ri3 ← SP.mux hasIndUs pInd.2.2.2 indH.2.2.2
  let tmpIndLeaf ← h8 isEntry dEL z indId (← SP.or indNumLParams (← SP.const 0x200#64)) ri0 ri1 ri2 ri3
  let tmpIndLeafPtr ← SP.hashAlloc isEntry tmpIndLeaf.1 tmpIndLeaf.2.1 tmpIndLeaf.2.2.1 tmpIndLeaf.2.2.2
  let zHashPtr ← SP.hashAlloc isEntry z z z z
  let liftTmpSt ← SP.consAlloc isEntry tmpIndLeafPtr zHashPtr
  let liftedTmpPtr ← SP.call isEntry foldId (← SP.or one (← SP.shl baseDepth 24)) liftTmpSt
  let liftedTmp ← SP.hashRead isEntry liftedTmpPtr
  let calcTmpRoot ← h8 isEntry bm0 bm1 bm2 bm3 liftedTmp.1 liftedTmp.2.1 liftedTmp.2.2.1 liftedTmp.2.2.2
  reqHashEqWhen isEntry calcTmpRoot (← SP.hashRead isEntry tmpBundlePtr)
  -- If `tmpBundle` has `natIdsPtr != 0`, authenticate `(natId, zeroId, succId, addId, mulId)` in `tmpBundle` (`entryKind = 3`):
  let (_, tmpNatIdsPtr) ← SP.consRead isEntry (← SP.addK tmpBundlePtr 11#64)
  let tmpHasNat ← SP.and isEntry (← SP.neZero tmpNatIdsPtr)
  let (tNatId, tZeroId) ← SP.consRead tmpHasNat tmpNatIdsPtr
  let (tSuccId, tAddId) ← SP.consRead tmpHasNat (← SP.addK tmpNatIdsPtr 1#64)
  let (tMulId, tNatInfoPtr) ← SP.consRead tmpHasNat (← SP.addK tmpNatIdsPtr 2#64)
  let (tNatIdx, tNatPath) ← SP.consRead tmpHasNat tNatInfoPtr
  let tNl ← h8 tmpHasNat dEL (← SP.const 3#64) tNatId tZeroId tSuccId tAddId tMulId z
  let tNlPtr ← SP.hashAlloc tmpHasNat tNl.1 tNl.2.1 tNl.2.2.1 tNl.2.2.2
  let tNatReq ← SP.hashAlloc tmpHasNat (← SP.or tmpEnvDepth (← SP.shl tNatIdx 16)) tNatPath tmpBundlePtr z
  let _ ← SP.call tmpHasNat two tNlPtr tNatReq
  -- Now certify `tmpBundle`'s `cutCertArr` against the pinned `tmpMerkleRoot` (`baseEnv ∪ {indId}`).
  let _ ← SP.call (← SP.and isEntry (← SP.neZero tmpNCut)) buildId (← SP.or two (← SP.shl tmpCutD 8)) tmpBundlePtr
  -- Check `deltaLeavesArr[0]` equals `tmpIndLeaf`:
  let (_, expDelta0Ptr) ← SP.consRead isEntry deltaLeavesArr
  reqHashEqWhen isEntry tmpIndLeaf (← SP.hashRead isEntry expDelta0Ptr)
  -- 4. Verify `indType` is `IND_FREE`, well-sorted in `tmpBundle`, walks to `Sort uRes`, and `Swar128(uRes)` matches `(resLo, resHi)`:
  let ctxPtr ← SP.consAlloc isEntry tmpBundlePtr indMetaPtr
  let _ ← SP.call isEntry posId indTypeIdx ctxPtr
  let isfPtr ← SP.call isEntry premId indSortSpec (← pk32 tmpBundlePtr emptyC)
  let (isf0, isf1, isf2, _) ← SP.hashRead isEntry isfPtr
  reqEqWhen isEntry (← SP.and isf0 m8) one
  reqEqWhen isEntry (← SP.and isf1 m32) emptyC
  reqEqWhen isEntry (← SP.and isf2 m32) indTypeIdx
  let eIndSort ← SP.call isEntry openEntId (← SP.shr isf2 32) tmpBundlePtr
  let (mIS, _) ← SP.consRead isEntry eIndSort
  reqEqWhen isEntry (← SP.and mIS m8) two
  let indWalkSt ← SP.hashAlloc isEntry tmpBundlePtr paramTysArr idxTysArr
    (← SP.or (← SP.or np (← SP.shl ni 8)) (← SP.shl uResLvlIdx 32))
  let _ ← SP.call isEntry selfId indTypeIdx (← SP.or (← SP.const 3#64) (← SP.shl indWalkSt 8))
  let swResPtr ← SP.call isEntry swarId uResLvlIdx tmpBundlePtr
  let (gotResLo, gotResHi, _, _) ← SP.hashRead isEntry swResPtr
  reqEqWhen isEntry gotResLo resLo
  reqEqWhen isEntry gotResHi resHi
  -- 5. Check all `K` constructors + compute `smallOnly` (`Prop` large-elimination guard):
  let clInitSt ← SP.hashAlloc isEntry ctxPtr deltaLeavesArr recId indNumLParams
  let allProp ← SP.call isEntry selfId (← pk32 z one) (← SP.or one (← SP.shl clInitSt 8))
  let resNz ← SP.neZero (← SP.and resLo (← SP.const 0x3F#64))
  let kIs0 ← SP.isZero numCtors
  let kIs1 ← SP.eq numCtors one
  let allowLarge ← SP.or resNz (← SP.or kIs0 (← SP.and kIs1 (← SP.neZero allProp)))
  let expSmallOnly ← SP.mux allowLarge z one
  reqEqWhen isEntry smallOnly expSmallOnly
  -- 6. Check all `nRecInsts` recursor instantiations & `RecRuleSchema`s:
  let rlInitSt ← SP.hashAlloc isEntry ctxPtr recInstsArr deltaLeavesArr (← pk32 nRecInsts numCtors)
  let _ ← SP.call isEntry selfId (← pk32 z (← SP.addK numCtors 1#64)) (← SP.or two (← SP.shl rlInitSt 8))
  -- 7. Verify `deltaCount`, fold `deltaMerkleRoot`, lift `base` & `delta` to `dHalf = max(baseDepth, deltaDepth)`,
  --    compute `extMerkleRoot = hashPair(liftedBase, liftedDelta)`, and pin `extBundle`.
  let deltaDepth ← SP.and deltaDepthCnt m16
  let deltaCount ← SP.shr deltaDepthCnt 16
  -- `deltaCount == 1 + K + nRecInsts * (1 + K)` checked without `SP.mul` (since `nRecInsts <= 4` in practice,
  -- or verify `nRecInsts ∈ 0..4` via repeated add):
  reqWhen isEntry (← leM nRecInsts (← SP.const 4#64))
  let stride ← SP.addK numCtors 1#64
  let r0 ← SP.isZero nRecInsts
  let r1 ← SP.eq nRecInsts one
  let r2 ← SP.eq nRecInsts two
  let r3 ← SP.eq nRecInsts (← SP.const 3#64)
  let s2 ← SP.add stride stride
  let s3 ← SP.add s2 stride
  let s4 ← SP.add s2 s2
  let recLeaves ← SP.mux r0 z (← SP.mux r1 stride (← SP.mux r2 s2 (← SP.mux r3 s3 s4)))
  reqEqWhen isEntry deltaCount (← SP.add stride recLeaves)
  let dFoldSt ← SP.consAlloc isEntry deltaLeavesArr deltaCount
  let deltaRootPtr ← SP.call isEntry foldId (← SP.shl deltaDepth 8) dFoldSt
  let bLtD ← SP.ltu baseDepth deltaDepth
  let dHalf ← SP.mux bLtD deltaDepth baseDepth
  let baseRootPtr ← SP.hashAlloc isEntry bm0 bm1 bm2 bm3
  let liftBaseSt ← SP.consAlloc isEntry baseRootPtr zHashPtr
  let liftedBasePtr ← SP.call isEntry foldId
    (← SP.or one (← SP.or (← SP.shl baseDepth 16) (← SP.shl dHalf 24))) liftBaseSt
  let liftDeltaSt ← SP.consAlloc isEntry deltaRootPtr zHashPtr
  let liftedDeltaPtr ← SP.call isEntry foldId
    (← SP.or one (← SP.or (← SP.shl deltaDepth 16) (← SP.shl dHalf 24))) liftDeltaSt
  let lb ← SP.hashRead isEntry liftedBasePtr
  let ld ← SP.hashRead isEntry liftedDeltaPtr
  let extMerkle ← h8 isEntry lb.1 lb.2.1 lb.2.2.1 lb.2.2.2 ld.1 ld.2.1 ld.2.2.1 ld.2.2.2
  -- Verify `extHdrPtr`'s `extBundle` matches `extMerkle`, `extDepth = dHalf + 1`, and `goalHash48`.
  let (_, _, _, extBundlePtr) ← SP.hashRead isEntry (← SP.addK extHdrPtr 2#64)
  let extGhLo ← SP.hashRead isEntry (← SP.addK extHdrPtr 4#64)
  let (eGh4, eGh5, _, _) ← SP.hashRead isEntry (← SP.addK extHdrPtr 6#64)
  reqHashEqWhen isEntry extGhLo (gh0, gh1, gh2, gh3)
  reqEqWhen isEntry eGh4 gh4
  reqEqWhen isEntry eGh5 gh5
  reqHashEqWhen isEntry extMerkle (← SP.hashRead isEntry extBundlePtr)
  let (extDepths, extCounts) ← SP.consRead isEntry (← SP.addK extBundlePtr 10#64)
  reqEqWhen isEntry (← SP.and extDepths m8) (← SP.addK dHalf 1#64)
  -- 8. Run `R_0: zklean_root` on `(extHdrPtr, 2#64)` in the same `sem_vm` transaction.
  let _ ← SP.call isEntry rootId extHdrPtr two
  -- 9. Fold `bus_ports` (matching `extBundle`) and settle against verifier's `baseEnvRoot` (`mode_flag = 2`).
  let (nBusPorts, busPortArr) ← sp32 busInfoWord
  let extNPorts ← SP.shr extCounts 48
  reqEqWhen isEntry nBusPorts extNPorts
  let (extArrsPtr, _) ← SP.consRead isEntry (← SP.addK extBundlePtr 11#64)
  let (_, extPortArr) ← SP.consRead isEntry (← SP.addK extArrsPtr 1#64)
  reqEqWhen isEntry busPortArr extPortArr
  let hasBus ← SP.and isEntry (← SP.neZero nBusPorts)
  let initBusSt ← SP.hashAlloc isEntry busPortArr zHashPtr zHashPtr (← SP.addK hdrPtr 6#64)
  let busOutSt ← SP.call hasBus busId (← pk32 z nBusPorts) initBusSt
  let finalBusSt ← SP.mux hasBus busOutSt initBusSt
  let (_, fAccLo, fAccHi, _) ← SP.hashRead isEntry finalBusSt
  let (ba0, ba1, ba2, ba3) ← SP.hashRead isEntry fAccLo
  let (ba4, ba5, _, _) ← SP.hashRead isEntry fAccHi
  let dPre ← SP.const domZoleanPreBv
  let (p0, p1, p2, p3) ← h8 isEntry dPre br0 br1 br2 br3 br4 br5 baseDepth
  let (bp0, bp1, bp2, bp3) ← h8 isEntry p0 p1 p2 p3 ba0 ba1 ba2 ba3
  let (bph0, bph1, bph2, bph3) ← h8 isEntry bp0 bp1 bp2 bp3 ba4 ba5 baseDepth z
  let dGoal ← SP.const domZoleanGoalBv
  let (bg0, bg1, bg2, bg3) ← h8 isEntry dGoal gh0 gh1 gh2 gh3 gh4 gh5 two
  let (st0, st1, st2, st3) ← h8 isEntry bph0 bph1 bph2 bph3 bg0 bg1 bg2 bg3
  let outEntry ← SP.hashAlloc isEntry st0 st1 st2 st3
  SP.mux isEntry outEntry (← SP.mux isCtorLoop clOut one)

/-- The 7 narrow `zkLeanSemBook` custom-inductive regions (`R_17 .. R_23`). -/
def indCheckSemBookRegions : List SemSrc :=
  [ zlIndSwarLvlSrc,       -- R_17
    zlIndExprPosSrc,       -- R_18
    zlIndCheckCtorSrc,     -- R_19
    zlIndCheckMinorRhsSrc, -- R_20
    zlIndCheckRecInstSrc,  -- R_21
    zlIndMerkleFoldSrc,    -- R_22
    zlCustomIndRootSrc ]   -- R_23

private def isMulOrBlockOp : SOp → Bool
  | .mul _ _ | .block _ _ => true
  | _ => false

private def isHashOp : SOp → Bool
  | .hash _ _ | .hashAl _ _ => true
  | _ => false

/-- **Zero-Multiplier & Zero-AST-Rehashing Guarantee (`indCheckRegions_costs_and_zero_muls`):**
Every region in `R_17 .. R_23` satisfies `1 ≤ cost < 2^64` and contains zero `mul`/`block` ops,
and all four AST/level/positivity/recursor walking regions (`R_17 .. R_20`) execute **0 sponge
hashes** (zero AST re-hashing over `exprCertArr` / `lvlCertArr`). -/
theorem indCheckRegions_costs_and_zero_muls :
    (∀ s ∈ indCheckSemBookRegions, 1 ≤ s.cost ∧ s.cost < 2 ^ 64 ∧ s.ops.any isMulOrBlockOp = false) ∧
    zlIndSwarLvlSrc.ops.any isHashOp = false ∧
    zlIndExprPosSrc.ops.any isHashOp = false ∧
    zlIndCheckCtorSrc.ops.any isHashOp = false ∧
    zlIndCheckMinorRhsSrc.ops.any isHashOp = false := by
  decide +kernel

end BookRegions

end PanZk.ZkLean.InductiveKernelCheck

#assert_std_axioms
  PanZk.ZkLean.InductiveKernelCheck.swar60Leq_pack10x6_iff
  PanZk.ZkLean.InductiveKernelCheck.zTuple_eval_le_iff
  PanZk.ZkLean.InductiveKernelCheck.level_leq_iff_swar128Leq
  PanZk.ZkLean.InductiveKernelCheck.level_isZero_iff_swar128IsZero
  PanZk.ZkLean.InductiveKernelCheck.level_isNeverZero_iff_swar128IsNeverZero
  PanZk.ZkLean.InductiveKernelCheck.swar60Max_pack10x6
  PanZk.ZkLean.InductiveKernelCheck.swar128MaxBitwise_eq_swar128Max
  PanZk.ZkLean.InductiveKernelCheck.swar128SuccBitwise_eq_swar128Succ
  PanZk.ZkLean.InductiveKernelCheck.swar128ImaxBitwise_eq_swar128Imax
  PanZk.ZkLean.InductiveKernelCheck.checkStrictPosFuel_sound_posField
  PanZk.ZkLean.InductiveKernelCheck.inductiveCheck_strict_positivity_sound
  PanZk.ZkLean.InductiveKernelCheck.inductiveCheck_prop_large_elim_guard_sound
  PanZk.ZkLean.InductiveKernelCheck.recursorSynth_iota_sound
  PanZk.ZkLean.InductiveKernelCheck.tooth_mutated_recursor_rhs_rejected
  PanZk.ZkLean.InductiveKernelCheck.tooth_nonpositive_inductive_bad_rejected
  PanZk.ZkLean.InductiveKernelCheck.tooth_prop_two_ctor_large_elim_rejected
  PanZk.ZkLean.InductiveKernelCheck.tooth_universe_bump_smuggling_rejected
  PanZk.ZkLean.InductiveKernelCheck.zlSwar128Leq_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.tooth_swar128Leq_univ_bump_traps
  PanZk.ZkLean.InductiveKernelCheck.zlPropLargeElimGuard_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.tooth_propLargeElimGuard_two_ctor_traps
  PanZk.ZkLean.InductiveKernelCheck.indCheckRegions_costs_and_zero_muls

