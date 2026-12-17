import Dsig.Verifier.IntMulCBitRun

/-! # The compiled receiver's `Ω~(ρ_w)`

`IntMulC.omegaAt` pushes, run by run and group by group, a running sum whose last entry the
receiver checks against the segment gather's last claim. This module proves that, at the model
instance, that sum is the multilinear extension at `ρ_w` of `Runs.omega` of `Plan.segRuns`: the
value `Plan.bitPhase`'s `segFinal` reads.

* `omega_mle`: for any words and runs, `Ω~(ρ_w)` is the sum over runs, words and rows of
  `w~_(ρ,u)(θ) eq(pt_ρ, y) eq(ρ_w, rd ρ y u)` (the reads below `2^m`).
* `segOmega_mle`: for a plan, the same sum taken group by group, run by run (`runVal`).
* `decode_OK`: the statement's plan satisfies `Plan.OK` when its words pass `planOk`.
-/

namespace Dsig.Verifier.IntMulCOmegaRun

open Dsig.Spine.IntMulSound Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.IntMulCSound Dsig.Verifier.IntMulCRun Dsig.Verifier.IntMulCTreeRun
open Dsig.Verifier.IntMulCBatchRun Dsig.Verifier.IntMulCWords Dsig.Verifier.IntMulCDyn
open Dsig.Verifier.IntMulCRootRun Dsig.Verifier.IntMulCColRun Dsig.Verifier.IntMulCColPhase
open Dsig.Verifier.IntMulCBitRun
open Dsig.BinField (sqIter npow)
open Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## `Ω~(ρ_w)` as a sum over the runs -/

section Spec

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

theorem sum_mul_sum (v : Nat → R) (φ : Nat → Nat → R) (N K : Nat) :
    sumTo (fun w => mul (v w) (sumTo (fun i => φ i w) K)) N
      = sumTo (fun i => sumTo (fun w => mul (v w) (φ i w)) N) K := by
  have h : ∀ w, mul (v w) (sumTo (fun i => φ i w) K) = sumTo (fun i => mul (v w) (φ i w)) K :=
    fun w => (sumTo_mul_left' _ _ _).symm
  simp only [h]
  exact sumTo_comm (fun w i => mul (v w) (φ i w)) N K

theorem sum_ind (v : Nat → R) (a : Nat) (c : R) (N : Nat) (ha : a < N) :
    sumTo (fun w => mul (v w) (if a = w then c else zero)) N = mul (v a) c := by
  rw [← sumTo_ite_eq (fun w => mul (v w) c) a N ha]
  apply sumTo_congr
  intro w _
  by_cases h : a = w
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), LawfulCommRing.mul_zero]

/-- **`Ω~(ρ_w)` is a sum over the runs**: with every read below `2^m`, the extension of
`Runs.omega` at `ρ_w` is `Σ_ρ Σ_u w~_(ρ,u)(θ) Σ_y eq(pt_ρ, y) eq(ρ_w, rd ρ y u)`. -/
theorem omega_mle {X : Type} (G : Words) (A : Runs X R) (x : X) (η : R) (θ ρw : List R)
    (hρ : ρw.length = G.m)
    (hok : ∀ ρ, ρ < G.M → ∀ y, y < G.count ρ → ∀ u, u < G.W ρ → G.rd ρ y u < 2 ^ G.m) :
    mle (A.omega G x η θ) ρw = sumTo (fun ρ => sumTo (fun u => mul (mle (A.wTab x η ρ u) θ)
      (sumTo (fun y => mul (eqTab (A.pts x ρ) y) (eqTab ρw (G.rd ρ y u))) (G.count ρ))) (G.W ρ)) G.M := by
  rw [← sum_eq_mul_eq_mle, hρ]
  unfold Runs.omega
  rw [sum_mul_sum]
  apply sumTo_congr
  intro ρ hρM
  rw [sum_mul_sum]
  apply sumTo_congr
  intro u hu
  rw [sum_mul_sum, ← sumTo_mul_left']
  apply sumTo_congr
  intro y hy
  rw [sum_ind _ _ _ _ (hok ρ hρM y hy u hu), mul_comm (eqTab ρw _), mul_assoc]

variable (P : Plan) (gen : R)

/-- Run `r` of group `g`'s part of `Ω~(ρ_w)`: `Σ_u w~_u(θ) Σ_x eq(pt, x) eq(ρ_w, rd r x u)`, the
word weights those of `Plan.segRuns` (`η` to the run's claim, its coefficients), the rows those of
the group. -/
def runVal (y : LeafC R) (η : R) (θ ρw : List R) (g r : Nat) : R :=
  sumTo (fun u => mul (mle (fun j => mul (npow η (P.segGrp g r)) (P.segCoef gen y g r (j + 64 * u))) θ)
    (sumTo (fun x => mul (eqTab (P.segPts y g r) x) (eqTab ρw ((P.grp g).rd r x u))) (P.grp g).count))
    ((P.grp g).W r)

/-- **`Ω~(ρ_w)` of the plan's segment, group by group and run by run.** -/
theorem segOmega_mle (hP : P.OK) (seg : Nat → BitVec 64) (y : LeafC R) (η : R) (θ ρw : List R)
    (hρ : ρw.length = P.m) :
    mle ((P.segRuns gen).omega (P.words seg) y η θ) ρw
      = sumTo (fun g => sumTo (fun r => runVal P gen y η θ ρw g r) (P.Mg g)) P.G := by
  rw [omega_mle _ _ _ _ _ _ hρ fun ρ hρ' y hy u hu => ((P.words_ok hP seg) ρ hρ').2 y u hy hu]
  show sumTo _ (blockOff P.Mg P.G) = _
  rw [sumTo_blocks]
  apply sumTo_congr
  intro g hg
  apply sumTo_congr
  intro r hr
  have hb : P.runOf (blockOff P.Mg g + r) = (g, r) := blockOf_off _ _ _ _ hg hr
  unfold Runs.wTab
  simp only [Plan.words, Plan.segRuns, hb]
  rfl

end Spec

/-! ## The statement's plan is `Plan.OK` -/

section Ok

variable (w : UInt64 → UInt64) (o : Nat)

theorem runOff_succ (ρ : Nat) : runOff w o (ρ + 1) = runOff w o ρ + IntMulCDyn.wordsOf (runBits w o ρ) := by
  rw [runOff_eq_blockOff, runOff_eq_blockOff]; rfl

/-- A run's words lie in its row: `runOff ρ + W ρ ≤ rowW` for every run of the group. -/
theorem runOff_le (ρ : Nat) (hρ : ρ < 2 * wd w (o + 1) + wd w (o + 2)) :
    runOff w o ρ + IntMulCDyn.wordsOf (runBits w o ρ) ≤ rowW w o := by
  rw [← runOff_succ, runOff_eq_blockOff, rowW, runOff_eq_blockOff]
  exact blockOff_mono _ hρ

/-- `hi 2^(s+i) + a 2^s + b < 2^m` for `hi < 2^(m-s-i)`, `a < 2^i`, `b < 2^s`, `s + i ≤ m`. -/
theorem strided_lt (hi a b s i m : Nat) (hhi : hi < 2 ^ (m - s - i)) (ha : a < 2 ^ i) (hb : b < 2 ^ s)
    (hm : s + i ≤ m) : hi * 2 ^ (s + i) + a * 2 ^ s + b < 2 ^ m := by
  have h1 : a * 2 ^ s + b < 2 ^ (s + i) := by
    have := Nat.mul_le_mul_right (2 ^ s) (show a + 1 ≤ 2 ^ i from ha)
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, Nat.add_comm i s] at this; omega
  have h2 := Nat.mul_le_mul_right (2 ^ (s + i)) (show hi + 1 ≤ 2 ^ (m - s - i) from hhi)
  rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, show m - s - i + (s + i) = m by omega] at h2
  omega

theorem shape_ok (n m : Nat) (h : GrpOk w n m o) : (shapeAt w o).OK n m := by
  have hM : ∀ ρ, ρ < (shapeAt w o).M → ρ < 2 * wd w (o + 1) + wd w (o + 2) := by
    intro ρ hρ; unfold Shape.M at hρ; rw [shape_K, shape_J] at hρ; exact hρ
  have hW : ∀ ρ, (shapeAt w o).W ρ = IntMulCDyn.wordsOf (runBits w o ρ) := fun ρ => by
    unfold Shape.W; rw [shape_bits]; rfl
  rcases h.rows with ⟨hk, hc, _, hrd⟩ | ⟨hk, hs, hin, hsi, hP, hcnt, hhi, _, _, hrd⟩
  · refine ⟨hc, fun ρ hρ x hx u hu => ?_⟩
    rw [hW] at hu
    have hle := runOff_le w o ρ (hM ρ hρ)
    rw [shape_count] at hx
    rw [shape_rd]
    unfold rdAt
    rw [ite_eq_left hk]
    have := Nat.mul_le_mul_right (rowW w o) (show x + 1 ≤ wd w o from hx)
    rw [Nat.add_mul, Nat.one_mul] at this
    have h' := hrd (x * rowW w o + (runOff w o ρ + u)) (by omega)
    rwa [← Nat.add_assoc] at h'
  · refine ⟨?_, fun ρ hρ x hx u hu => ?_⟩
    · rw [shape_count, hcnt]
      have := Nat.mul_le_mul_right (2 ^ wd w (o + 6)) hP
      rw [← Nat.pow_add, Nat.sub_add_cancel hin] at this; exact this
    rw [hW] at hu
    have hle := runOff_le w o ρ (hM ρ hρ)
    rw [shape_count, hcnt] at hx
    rw [shape_rd]
    unfold rdAt
    rw [ite_eq_right (by omega)]
    dsimp only
    have hp : x / 2 ^ wd w (o + 6) < wd w (o + 8) := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)
    have := Nat.mul_le_mul_right (rowW w o) (show x / 2 ^ wd w (o + 6) + 1 ≤ wd w (o + 8) from hp)
    rw [Nat.add_mul, Nat.one_mul] at this
    have h' := hrd (x / 2 ^ wd w (o + 6) * rowW w o + (runOff w o ρ + u)) (by omega)
    rw [← Nat.add_assoc] at h'
    exact strided_lt _ _ _ _ _ _ hhi (Nat.mod_lt _ (Nat.two_pow_pos _)) h' hsi

/-- **The statement's plan is `Plan.OK`**: every group's rows fit `2^n` and every read is a word
of the segment, when the words pass `planOk` (`planOk_words`). -/
theorem decode_OK (hW : WordsOk w) : (decode w).OK := by
  intro g hg
  rw [decode_G] at hg
  rw [decode_grp w g hg]
  exact shape_ok w _ _ _ (hW.grp g hg)

end Ok

end Dsig.Verifier.IntMulCOmegaRun
