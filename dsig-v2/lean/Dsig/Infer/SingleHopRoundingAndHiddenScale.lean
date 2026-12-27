-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.DovetailBitLift
import Dsig.Infer.Half
import Dsig.Piop.Core
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-! # `Dsig.Infer.SingleHopRoundingAndHiddenScale`: native-float hops, lineage cost, hidden scales

An engine serving in `BF16` / `FP8` rounds differently on every tile order, so its activations drift
from any reference that is chained through the layers. The check here never chains: each hop
is compared with a reference evaluated on the input the engine itself committed (FlashProve-Next,
arXiv 2611.33741, §4.3 and §6).

All values are integers in one unit. A finite set of floats is a finite set of dyadic
rationals, so some power of two is a unit in which every value below is an integer, and every
bound here is homogeneous in that unit.

**A. One hop.**
* `Runs D φ T v`: `v` is a value that the schedule `T` (any order and grouping of the additions,
  with rescalings) can produce when each operation rounds with relative error `1/D` plus an
  underflow floor `φ`. `runs_error`: `D·|v - exact| ≤ 2·depth·Σ|terms| + 2·D·floor`.
* `Contract.convicts`: the integer inequality a verifier evaluates on the exact sum `S`, the magnitude
  `A = Σ|terms|` and the claimed output. `dreggference_wire::hop_slash` evaluates this inequality on
  chain. `honest_gemm_not_convicted`: no output of any schedule within the contract satisfies it.
* `singleHop_completeness`: a run whose every hop is within its own radius passes every hop
  check, whichever hops are sampled. `chained_reference_diverges`: the same run can be
  `2^L - 1` away from a reference chained through `L` hops, so no fixed tolerance on a chained
  reference accepts all honest runs (`no_chained_tolerance`).
* `lineage_cost_detection_bound`: if work of cost at least `a/b` of the total was skipped, each
  skipped atom failing its own check or reading a block that fails, then at most
  `((b-a)/b)^k` of the `k`-fold cost-weighted samples accept; `grinding_bound` is the union bound
  over `Q` attempts. `tooth_zero_operand_trivialization`: charging each block only for its
  own check misses a consumer fed zeros.

**B. Requantization with a committed scale.** The scale `num/den` is a witness, never a public
parameter (publishing scales leaks the weights: ePrint 2026/3228). `hiddenScale_requant_sound`: the
relation's constraints, modulo a prime and with the remainder a top-weight word of
`Dsig.Crypto.DovetailBitLift`, force `q` to be the round-half-to-even quotient.
`normalize_den`: every scale has a representation of one fixed public width, so the
width says nothing about the scale.

What is assumed, not proved: that a deployed kernel meets its contract (`Runs` for its schedule),
and that a skipped atom shows up as a failed check in its lineage (the hypothesis `hskip`). A run
that zeroes the whole prefix above some layer escapes a lineage of bounded depth.
-/
namespace Dsig.Infer.SingleHop

set_option autoImplicit false

open Dsig.Crypto.DovetailBitLift

/-! ## A.1 Rounded sums in any order -/

/-- Exact sum of a list of terms. -/
def isum : List Int → Int
  | [] => 0
  | t :: ts => t + isum ts

/-- Sum of the magnitudes. -/
def msum : List Int → Nat
  | [] => 0
  | t :: ts => t.natAbs + msum ts

theorem isum_append : ∀ a b : List Int, isum (a ++ b) = isum a + isum b
  | [], b => by simp [isum]
  | t :: a, b => by simp only [List.cons_append, isum, isum_append a b]; omega

theorem msum_append : ∀ a b : List Int, msum (a ++ b) = msum a + msum b
  | [], b => by simp [msum]
  | t :: a, b => by simp only [List.cons_append, msum, msum_append a b]; omega

theorem isum_scale (s : Int) : ∀ a : List Int, isum (a.map (s * ·)) = s * isum a
  | [] => by simp [isum]
  | t :: a => by simp only [List.map_cons, isum, isum_scale s a, Int.mul_add]

theorem msum_scale (s : Int) : ∀ a : List Int, msum (a.map (s * ·)) = s.natAbs * msum a
  | [] => by simp [msum]
  | t :: a => by simp only [List.map_cons, msum, msum_scale s a, Int.natAbs_mul, Nat.mul_add]

theorem isum_perm {a b : List Int} (h : a.Perm b) : isum a = isum b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [isum, ih]
  | swap => simp only [isum]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem msum_perm {a b : List Int} (h : a.Perm b) : msum a = msum b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [msum, ih]
  | swap => simp only [msum]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem isum_le_msum : ∀ a : List Int, (isum a).natAbs ≤ msum a
  | [] => by simp [isum, msum]
  | t :: a => by have := isum_le_msum a; simp only [isum, msum]; omega

/-- A compute schedule of one output: products at the leaves, additions in any order and grouping,
and multiplications by a scale wherever the kernel does them. -/
inductive Sched where
  | leaf (t : Int)
  | add (l r : Sched)
  | scale (s : Int) (t : Sched)

namespace Sched

/-- The exact terms the schedule sums. -/
def terms : Sched → List Int
  | leaf t => [t]
  | add l r => l.terms ++ r.terms
  | scale s t => t.terms.map (s * ·)

/-- Most roundings on a path from a product to the output. -/
def depth : Sched → Nat
  | leaf _ => 1
  | add l r => max l.depth r.depth + 1
  | scale _ t => t.depth + 1

/-- What the underflow floors of all operations add up to at the output. -/
def floor (φ : Nat) : Sched → Nat
  | leaf _ => φ
  | add l r => l.floor φ + r.floor φ + φ
  | scale s t => s.natAbs * t.floor φ + φ

end Sched

/-- `v` is a rounding of `z`: relative error `1/D` plus an additive floor `φ`. -/
def Rounds (D φ : Nat) (z v : Int) : Prop := D * (v - z).natAbs ≤ z.natAbs + D * φ

/-- `v` is an output the schedule can produce. Nothing ties two runs of one schedule to the same
roundings. -/
inductive Runs (D φ : Nat) : Sched → Int → Prop
  | leaf {t v : Int} : Rounds D φ t v → Runs D φ (.leaf t) v
  | add {l r : Sched} {a b v : Int} :
      Runs D φ l a → Runs D φ r b → Rounds D φ (a + b) v → Runs D φ (.add l r) v
  | scale {s : Int} {t : Sched} {a v : Int} :
      Runs D φ t a → Rounds D φ (s * a) v → Runs D φ (.scale s t) v

theorem pow_step (D d s e a g e' φ : Nat)
    (H : D ^ d * (e + a) ≤ (D + 1) ^ d * (a + g))
    (H' : D * e' ≤ s * (a + e) + D * (s * e) + D * φ) :
    D ^ (d + 1) * (e' + s * a) ≤ (D + 1) ^ (d + 1) * (s * a + (s * g + φ)) := by
  have h1 : D * e' + D * (s * a) ≤ (D + 1) * (s * (e + a)) + D * φ := by
    have : (D + 1) * (s * (e + a)) = s * (a + e) + D * (s * e) + D * (s * a) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
    omega
  have h2 : D ^ (d + 1) * φ ≤ (D + 1) ^ (d + 1) * φ :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ D) _)
  calc D ^ (d + 1) * (e' + s * a)
      = D ^ d * (D * e' + D * (s * a)) := by
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_add D]
    _ ≤ D ^ d * ((D + 1) * (s * (e + a)) + D * φ) := Nat.mul_le_mul_left _ h1
    _ = (D + 1) * s * (D ^ d * (e + a)) + D ^ (d + 1) * φ := by
        rw [Nat.mul_add, Nat.pow_succ, Nat.mul_assoc (D ^ d) D φ]
        congr 1
        rw [Nat.mul_assoc (D + 1) s, Nat.mul_left_comm s (D ^ d), Nat.mul_left_comm (D + 1) (D ^ d)]
    _ ≤ (D + 1) * s * ((D + 1) ^ d * (a + g)) + (D + 1) ^ (d + 1) * φ :=
        Nat.add_le_add (Nat.mul_le_mul_left _ H) h2
    _ = (D + 1) ^ (d + 1) * (s * a + (s * g + φ)) := by
        rw [← Nat.add_assoc, Nat.mul_add _ (s * a + s * g), ← Nat.mul_add s, Nat.pow_succ]
        congr 1
        rw [Nat.mul_assoc (D + 1) s, Nat.mul_left_comm s ((D + 1) ^ d),
          Nat.mul_left_comm (D + 1) ((D + 1) ^ d), Nat.mul_assoc ((D + 1) ^ d) (D + 1)]

theorem pow_mono (D X Y : Nat) {d : Nat} (H : D ^ d * X ≤ (D + 1) ^ d * Y) :
    ∀ k, D ^ (d + k) * X ≤ (D + 1) ^ (d + k) * Y
  | 0 => H
  | k + 1 => by
    have ih := pow_mono D X Y H k
    calc D ^ (d + (k + 1)) * X = D * (D ^ (d + k) * X) := by
          rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm (D ^ (d + k)) D, Nat.mul_assoc]
      _ ≤ (D + 1) * ((D + 1) ^ (d + k) * Y) := Nat.mul_le_mul (Nat.le_succ D) ih
      _ = (D + 1) ^ (d + (k + 1)) * Y := by
          rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm ((D + 1) ^ (d + k)) (D + 1), Nat.mul_assoc]

/-- The invariant of a run, before the growth factor is bounded. -/
theorem runs_pow {D φ : Nat} {T : Sched} {v : Int} (h : Runs D φ T v) :
    D ^ T.depth * ((v - isum T.terms).natAbs + msum T.terms) ≤
      (D + 1) ^ T.depth * (msum T.terms + T.floor φ) := by
  induction h with
  | @leaf t v hr =>
    have := pow_step D 0 1 0 t.natAbs 0 (v - t).natAbs φ (by simp)
      (by simpa [Rounds] using hr)
    simpa [Sched.depth, Sched.terms, Sched.floor, isum, msum] using this
  | @add l r a b v _ _ hr ihl ihr =>
    have hL := pow_mono D _ _ ihl (max l.depth r.depth - l.depth)
    have hR := pow_mono D _ _ ihr (max l.depth r.depth - r.depth)
    rw [show l.depth + (max l.depth r.depth - l.depth) = max l.depth r.depth by omega] at hL
    rw [show r.depth + (max l.depth r.depth - r.depth) = max l.depth r.depth by omega] at hR
    have hs := Nat.add_le_add hL hR
    rw [← Nat.mul_add, ← Nat.mul_add] at hs
    have hl := isum_le_msum l.terms
    have hr' := isum_le_msum r.terms
    simp only [Rounds] at hr
    have key := pow_step D (max l.depth r.depth) 1
      ((a - isum l.terms).natAbs + (b - isum r.terms).natAbs) (msum l.terms + msum r.terms)
      (l.floor φ + r.floor φ) (v - (isum l.terms + isum r.terms)).natAbs φ
      (by
        refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans hs (Nat.le_of_eq ?_)) <;>
          congr 1 <;> omega)
      (by
        have h1 : (v - (isum l.terms + isum r.terms)).natAbs ≤
            (v - (a + b)).natAbs + ((a - isum l.terms).natAbs + (b - isum r.terms).natAbs) := by
          omega
        have h2 := Nat.mul_le_mul_left D h1
        rw [Nat.mul_add] at h2
        rw [Nat.one_mul, Nat.one_mul]
        omega)
    simpa [Sched.depth, Sched.terms, Sched.floor, isum_append, msum_append] using key
  | @scale s t a v _ hr ih =>
    have hl := isum_le_msum t.terms
    simp only [Rounds] at hr
    have key := pow_step D t.depth s.natAbs (a - isum t.terms).natAbs (msum t.terms) (t.floor φ)
      (v - s * isum t.terms).natAbs φ ih
      (by
        have e : s * a - s * isum t.terms = s * (a - isum t.terms) := (Int.mul_sub ..).symm
        have h1 : (v - s * isum t.terms).natAbs ≤
            (v - s * a).natAbs + s.natAbs * (a - isum t.terms).natAbs := by
          rw [← Int.natAbs_mul, ← e]; omega
        have h2 := Nat.mul_le_mul_left D h1
        rw [Nat.mul_add] at h2
        have h3 : (s * a).natAbs ≤ s.natAbs * (msum t.terms + (a - isum t.terms).natAbs) := by
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul_left _ (by omega)
        omega)
    simpa [Sched.depth, Sched.terms, Sched.floor, isum_scale, msum_scale] using key

theorem pow_growth (D : Nat) : ∀ d, 2 * d ≤ D → D * (D + 1) ^ d ≤ D ^ d * (D + 2 * d)
  | 0, _ => by simp
  | d + 1, h => by
    have ih := pow_growth D d (by omega)
    have e : (D + 2 * d) * (D + 1) ≤ D * (D + 2 * (d + 1)) := by
      have h1 : (D + 2 * d) * (D + 1) = D * (D + 2 * d) + (D + 2 * d) := by
        rw [Nat.mul_succ, Nat.mul_comm]
      have h2 : D * (D + 2 * (d + 1)) = D * (D + 2 * d) + 2 * D := by
        rw [show D + 2 * (d + 1) = D + 2 * d + 2 by omega, Nat.mul_add D _ 2, Nat.mul_comm D 2]
      omega
    calc D * (D + 1) ^ (d + 1) = D * (D + 1) ^ d * (D + 1) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ D ^ d * (D + 2 * d) * (D + 1) := Nat.mul_le_mul_right _ ih
      _ = D ^ d * ((D + 2 * d) * (D + 1)) := Nat.mul_assoc ..
      _ ≤ D ^ d * (D * (D + 2 * (d + 1))) := Nat.mul_le_mul_left _ e
      _ = D ^ (d + 1) * (D + 2 * (d + 1)) := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- **Error of a rounded sum, for every order of the additions.** -/
theorem runs_error {D φ : Nat} (hD : 0 < D) {T : Sched} {v : Int} (h : Runs D φ T v)
    (hd : 2 * T.depth ≤ D) :
    D * (v - isum T.terms).natAbs ≤ 2 * T.depth * msum T.terms + 2 * (D * T.floor φ) := by
  have h1 := Nat.mul_le_mul_left D (runs_pow h)
  rw [← Nat.mul_assoc D ((D + 1) ^ _)] at h1
  have h2 := Nat.le_trans h1 (Nat.mul_le_mul_right _ (pow_growth D T.depth hd))
  rw [Nat.mul_left_comm, Nat.mul_assoc (D ^ T.depth)] at h2
  have h3 := Nat.le_of_mul_le_mul_left h2 (Nat.pow_pos hD)
  have h4 : 2 * T.depth * T.floor φ ≤ D * T.floor φ := Nat.mul_le_mul_right _ hd
  simp only [Nat.mul_add, Nat.add_mul] at h3
  omega

/-- Every value a schedule produces stays within twice its magnitude: with the magnitude below half
the format's range, no operation overflows. -/
theorem runs_bounded {D φ : Nat} (hD : 0 < D) {T : Sched} {v : Int} (h : Runs D φ T v)
    (hd : 2 * T.depth ≤ D) : v.natAbs ≤ 2 * msum T.terms + 2 * T.floor φ := by
  have h1 := runs_error hD h hd
  have h2 : 2 * T.depth * msum T.terms ≤ D * msum T.terms := Nat.mul_le_mul_right _ hd
  have h3 : D * (v - isum T.terms).natAbs ≤ D * (msum T.terms + 2 * T.floor φ) := by
    rw [Nat.mul_add, Nat.mul_left_comm D 2]; omega
  have h4 := Nat.le_of_mul_le_mul_left h3 hD
  have h5 := isum_le_msum T.terms
  omega

/-! ## A.2 The contract and the verdict -/

/-- A rounding contract of one matrix product: accumulation in a format of relative error `1/acc`, at most
`depth` roundings on a path, the output stored with relative error `1/store`, and one absolute
floor for every underflow. -/
structure Contract where
  acc : Nat
  store : Nat
  depth : Nat
  floor : Nat

/-- **The verdict.** `S` is the exact sum, `A` the sum of the magnitudes, `y` the committed output.
`true` exactly when `|y - S| > |S|/store + 2·(1 + 1/store)·depth/acc·A + floor`. -/
def Contract.convicts (c : Contract) (S : Int) (A : Nat) (y : Int) : Bool :=
  decide (c.acc * S.natAbs + 2 * (c.store + 1) * (c.depth * A) + c.store * c.acc * c.floor <
    c.store * c.acc * (y - S).natAbs)

/-- `y` is an output an engine within the contract can commit for the terms `ts`: some schedule over
`ts` in any order, run with any roundings, then stored. -/
structure Contract.Produces (c : Contract) (ts : List Int) (y : Int) : Prop where
  run : ∃ (T : Sched) (v : Int) (φ η : Nat), T.terms.Perm ts ∧ T.depth ≤ c.depth ∧
    Runs c.acc φ T v ∧ Rounds c.store η v y ∧
    c.store * η + 2 * ((c.store + 1) * T.floor φ) ≤ c.store * c.floor

/-- **No honest output is convicted.** -/
theorem honest_gemm_not_convicted (c : Contract) (hacc : 0 < c.acc) (hdep : 2 * c.depth ≤ c.acc)
    (ts : List Int) (y : Int) (h : c.Produces ts y) :
    c.convicts (isum ts) (msum ts) y = false := by
  obtain ⟨T, v, φ, η, hp, hd, hrun, hst, hfl⟩ := h.run
  have herr := runs_error hacc hrun (by omega)
  rw [isum_perm hp, msum_perm hp] at herr
  simp only [Contract.convicts, decide_eq_false_iff_not, Nat.not_lt]
  simp only [Rounds] at hst
  generalize isum ts = S at *
  generalize msum ts = A at *
  generalize hg : T.floor φ = g at *
  have h1 : (y - S).natAbs ≤ (y - v).natAbs + (v - S).natAbs := by omega
  have h2 : c.store * (y - S).natAbs ≤
      S.natAbs + (c.store + 1) * (v - S).natAbs + c.store * η := by
    have := Nat.mul_le_mul_left c.store h1
    rw [Nat.mul_add] at this
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h3 : 2 * T.depth * A ≤ 2 * (c.depth * A) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd)
  have h4 : (c.store + 1) * (c.acc * (v - S).natAbs) ≤
      (c.store + 1) * (2 * (c.depth * A) + 2 * (c.acc * g)) :=
    Nat.mul_le_mul_left _ (by omega)
  have h5 := Nat.mul_le_mul_left c.acc h2
  have h6 := Nat.mul_le_mul_left c.acc hfl
  have e1 : c.acc * (c.store * (y - S).natAbs) = c.store * c.acc * (y - S).natAbs := by
    rw [Nat.mul_left_comm, Nat.mul_assoc]
  have e2 : c.acc * ((c.store + 1) * (v - S).natAbs) = (c.store + 1) * (c.acc * (v - S).natAbs) :=
    Nat.mul_left_comm ..
  have e3 : (c.store + 1) * (2 * (c.depth * A) + 2 * (c.acc * g)) =
      2 * (c.store + 1) * (c.depth * A) + 2 * (c.acc * ((c.store + 1) * g)) := by
    rw [Nat.mul_add, Nat.mul_left_comm _ 2, Nat.mul_left_comm _ 2, Nat.mul_left_comm _ c.acc,
      Nat.mul_assoc 2]
  have e4 : c.acc * (c.store * c.floor) = c.store * c.acc * c.floor := by
    rw [Nat.mul_left_comm, Nat.mul_assoc]
  have e5 : c.acc * (2 * ((c.store + 1) * g)) = 2 * (c.acc * ((c.store + 1) * g)) :=
    Nat.mul_left_comm ..
  simp only [Nat.mul_add] at h5 h6
  omega

/-- A conviction is evidence: no schedule within the contract, in any order and with any roundings,
produces the committed output from the committed input. -/
theorem convicted_is_outside (c : Contract) (hacc : 0 < c.acc) (hdep : 2 * c.depth ≤ c.acc)
    (ts : List Int) (y : Int) (h : c.convicts (isum ts) (msum ts) y = true) :
    ¬ c.Produces ts y := fun hp => by
  rw [honest_gemm_not_convicted c hacc hdep ts y hp] at h
  exact Bool.noConfusion h

/-- The terms of one output of a matrix product with a scale `s`. -/
def gemmTerms (s : Int) (x w : List Int) : List Int := List.zipWith (fun a b => s * (a * b)) x w

theorem gemmTerms_scale (s : Int) : ∀ x w : List Int,
    (gemmTerms 1 x w).map (s * ·) = gemmTerms s x w
  | [], _ => by simp [gemmTerms]
  | _ :: _, [] => by simp [gemmTerms]
  | a :: x, b :: w => by
    have ih := gemmTerms_scale s x w
    simp only [gemmTerms, Int.one_mul] at ih
    simp only [gemmTerms, List.zipWith_cons_cons, List.map_cons, ih, Int.one_mul]

/-- **The quantized kernel.** Products of `FP8` codes added in any order (`T`), then the row's scale and the
column's scale each applied with a rounding, then the store: never convicted on the exact scaled
sum. The roundings of `T` and the two scalings count toward the contract's depth. -/
theorem honest_scaled_kernel_not_convicted (c : Contract) (hacc : 0 < c.acc)
    (hdep : 2 * c.depth ≤ c.acc) (sx sw : Int) (x w : List Int) (T : Sched) (v y : Int) (φ η : Nat)
    (hT : T.terms.Perm (gemmTerms 1 x w)) (hd : T.depth + 2 ≤ c.depth)
    (hrun : Runs c.acc φ (.scale sw (.scale sx T)) v) (hst : Rounds c.store η v y)
    (hfl : c.store * η + 2 * ((c.store + 1) * (Sched.scale sw (.scale sx T)).floor φ) ≤
      c.store * c.floor) :
    c.convicts (isum (gemmTerms (sw * sx) x w)) (msum (gemmTerms (sw * sx) x w)) y = false := by
  refine honest_gemm_not_convicted c hacc hdep _ y ⟨⟨_, v, φ, η, ?_, by simpa [Sched.depth] using hd, hrun, hst, hfl⟩⟩
  have h := (hT.map (sx * ·)).map (sw * ·)
  show ((T.terms.map (sx * ·)).map (sw * ·)).Perm _
  rw [← gemmTerms_scale (sw * sx)]
  refine h.trans (List.Perm.of_eq ?_)
  rw [List.map_map]
  exact List.map_congr_left fun t _ => by simp only [Function.comp, Int.mul_assoc]

/-- `BF16` in, `BF16` out, `binary32` accumulation, at most 4,100 roundings on a path. -/
def bf16Contract (floor : Nat) : Contract := ⟨2 ^ 24, 2 ^ 8, 4100, floor⟩

/-- The hypotheses are satisfiable by a run that rounds: `1000·1000 + 7` accumulated exactly and stored
at eight bits as `999424` differs from the exact sum and is not convicted; the output `990000` is. -/
theorem contract_example :
    (bf16Contract 0).Produces [1000000, 7] 999424 ∧
    (bf16Contract 0).convicts (isum [1000000, 7]) (msum [1000000, 7]) 999424 = false ∧
    (bf16Contract 0).convicts (isum [1000000, 7]) (msum [1000000, 7]) 990000 = true := by
  have hp : (bf16Contract 0).Produces [1000000, 7] 999424 :=
    ⟨⟨.add (.leaf 1000000) (.leaf 7), 1000007, 0, 0, List.Perm.refl _, by decide,
      .add (.leaf (v := 1000000) (by simp [Rounds])) (.leaf (v := 7) (by simp [Rounds]))
        (by simp [Rounds]),
      by simp [Rounds, bf16Contract], by simp [Sched.floor]⟩⟩
  exact ⟨hp, honest_gemm_not_convicted _ (by decide) (by decide) _ _ hp, by decide⟩

/-! ## A.3 Hops do not accumulate -/

variable {ι : Type}

/-- `y` is within the box of radius `r` around `z`. -/
def Within (r : ι → Nat) (y z : ι → Int) : Prop := ∀ i, (y i - z i).natAbs ≤ r i

/-- One hop: the exact map, the verifier's reference, and the certified radius of each, which may depend on
the input. -/
structure Hop (ι : Type) where
  exact : (ι → Int) → ι → Int
  ref : (ι → Int) → ι → Int
  rad : (ι → Int) → ι → Nat
  radRef : (ι → Int) → ι → Nat
  ref_within : ∀ x, Within (radRef x) (ref x) (exact x)

/-- The verifier's check of one hop on the committed pair `(x, y)`. -/
def Hop.Check (h : Hop ι) (x y : ι → Int) : Prop :=
  Within (fun i => h.rad x i + h.radRef x i) y (h.ref x)

/-- An honest engine: each committed boundary is within the hop's radius of the exact map *of the
boundary committed before it*. -/
def Honest : List (Hop ι) → (ι → Int) → List (ι → Int) → Prop
  | [], _, [] => True
  | h :: hs, x, y :: ys => Within (h.rad x) y (h.exact x) ∧ Honest hs y ys
  | _, _, _ => False

/-- The hops with their committed inputs and outputs. -/
def steps : List (Hop ι) → (ι → Int) → List (ι → Int) → List (Hop ι × (ι → Int) × (ι → Int))
  | h :: hs, x, y :: ys => (h, x, y) :: steps hs y ys
  | _, _, _ => []

theorem check_of_within (h : Hop ι) (x y : ι → Int) (hy : Within (h.rad x) y (h.exact x)) :
    h.Check x y := fun i => by
  have h1 := hy i
  have h2 := h.ref_within x i
  show (y i - h.ref x i).natAbs ≤ h.rad x i + h.radRef x i
  omega

/-- **Single-hop completeness.** Every hop of an honest run passes, so for every list of sampled hops
the verifier accepts: the acceptance probability is one and a refusal carries no information about
the numerics. The bound of hop `ℓ` is `r_ℓ + r_ℓ^ref` and involves no other hop. -/
theorem singleHop_completeness : ∀ (hs : List (Hop ι)) (x : ι → Int) (ys : List (ι → Int)),
    Honest hs x ys → (steps hs x ys).length = hs.length ∧
      ∀ sample : List (Hop ι × (ι → Int) × (ι → Int)), (∀ s ∈ sample, s ∈ steps hs x ys) →
        ∀ s ∈ sample, s.1.Check s.2.1 s.2.2 := by
  have all : ∀ (hs : List (Hop ι)) (x : ι → Int) (ys : List (ι → Int)), Honest hs x ys →
      (steps hs x ys).length = hs.length ∧ ∀ s ∈ steps hs x ys, s.1.Check s.2.1 s.2.2 := by
    intro hs
    induction hs with
    | nil => intro x ys _; simp [steps]
    | cons h hs ih =>
      intro x ys hh
      cases ys with
      | nil => exact hh.elim
      | cons y ys =>
        obtain ⟨h1, h2⟩ := hh
        obtain ⟨l, c⟩ := ih y ys h2
        refine ⟨by simp [steps, l], fun s hs' => ?_⟩
        simp only [steps, List.mem_cons] at hs'
        rcases hs' with rfl | hs'
        · exact check_of_within _ _ _ h1
        · exact c s hs'
  intro hs x ys hh
  exact ⟨(all hs x ys hh).1, fun sample hsub s hs' => (all hs x ys hh).2 s (hsub s hs')⟩

/-- What a passed hop says about the exact map: within `r_ℓ + 2·r_ℓ^ref`. -/
theorem singleHop_sound (h : Hop ι) (x y : ι → Int) (hc : h.Check x y) :
    Within (fun i => h.rad x i + 2 * h.radRef x i) y (h.exact x) := fun i => by
  have h1 : (y i - h.ref x i).natAbs ≤ h.rad x i + h.radRef x i := hc i
  have h2 := h.ref_within x i
  show (y i - h.exact x i).natAbs ≤ h.rad x i + 2 * h.radRef x i
  omega

/-- The reference chained through its own outputs, as an integer surrogate of the model is. -/
def chainRef : List (Hop ι) → (ι → Int) → ι → Int
  | [], x => x
  | h :: hs, x => chainRef hs (h.ref x)

/-- The last boundary an engine committed. -/
def lastOut : (ι → Int) → List (ι → Int) → ι → Int
  | x, [] => x
  | _, y :: ys => lastOut y ys

/-- Doubling with a rounding radius of one unit. -/
def doubling : Hop Unit where
  exact x i := 2 * x i
  ref x i := 2 * x i
  rad _ _ := 1
  radRef _ _ := 0
  ref_within x i := by simp

theorem doubling_run : ∀ (L : Nat) (x : Int), ∃ ys,
    Honest (List.replicate L doubling) (fun _ => x) ys ∧
      lastOut (fun _ => x) ys () = 2 ^ L * (x + 1) - 1
  | 0, x => ⟨[], trivial, by simp [lastOut]⟩
  | L + 1, x => by
    obtain ⟨ys, h1, h2⟩ := doubling_run L (2 * x + 1)
    refine ⟨(fun _ => 2 * x + 1) :: ys, ⟨fun i => ?_, h1⟩, ?_⟩
    · show (2 * x + 1 - 2 * x).natAbs ≤ 1
      omega
    · show lastOut (fun _ => 2 * x + 1) ys () = _
      rw [h2, Int.pow_succ, Int.mul_assoc]
      congr 2
      omega

theorem chainRef_doubling : ∀ L : Nat,
    chainRef (List.replicate L doubling) (fun _ => 0) = fun _ => 0
  | 0 => rfl
  | L + 1 => by
    show chainRef (List.replicate L doubling) (fun _ => 2 * 0) = _
    exact chainRef_doubling L

/-- **A chained reference diverges while every hop passes.** -/
theorem chained_reference_diverges (L : Nat) : ∃ ys,
    Honest (List.replicate L doubling) (fun _ => 0) ys ∧
      (∀ s ∈ steps (List.replicate L doubling) (fun _ => 0) ys, s.1.Check s.2.1 s.2.2) ∧
      lastOut (fun _ => 0) ys () - chainRef (List.replicate L doubling) (fun _ => 0) () =
        2 ^ L - 1 := by
  obtain ⟨ys, h1, h2⟩ := doubling_run L 0
  exact ⟨ys, h1, (singleHop_completeness _ _ _ h1).2 _ (fun _ h => h),
    by rw [h2, chainRef_doubling]; simp⟩

/-- No fixed tolerance on a chained reference accepts every honest run. -/
theorem no_chained_tolerance (τ : Nat) : ∃ (L : Nat) (ys : List (Unit → Int)),
    Honest (List.replicate L doubling) (fun _ => 0) ys ∧
      (τ : Int) < lastOut (fun _ => 0) ys () -
        chainRef (List.replicate L doubling) (fun _ => 0) () := by
  obtain ⟨ys, h1, _, h3⟩ := chained_reference_diverges (τ + 1)
  refine ⟨τ + 1, ys, h1, ?_⟩
  rw [h3]
  have h : τ + 1 < 2 ^ (τ + 1) := Nat.lt_two_pow_self
  have h' : ((τ + 1 : Nat) : Int) < ((2 ^ (τ + 1) : Nat) : Int) := Int.ofNat_lt.mpr h
  rw [Int.natCast_pow] at h'
  simp only [Int.natCast_add, Int.cast_ofNat_Int] at h'
  omega

/-! ## A.4 Cost-weighted sampling over lineages -/

section Counting
variable {α : Type}

/-- Every `k`-tuple over `l`, with multiplicity: the outcomes of `k` independent uniform draws. -/
def tuples (l : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => l.flatMap fun a => (tuples l k).map (a :: ·)

theorem length_tuples (l : List α) : ∀ k, (tuples l k).length = l.length ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [tuples, List.length_flatMap, List.length_map, length_tuples l k]
    rw [List.map_const', List.sum_replicate_nat, Nat.pow_succ, Nat.mul_comm]

theorem countP_all_flatMap (p : α → Bool) (ts : List (List α)) : ∀ l : List α,
    (l.flatMap fun a => ts.map (a :: ·)).countP (·.all p) = l.countP p * ts.countP (·.all p)
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.countP_append, countP_all_flatMap p ts l, List.countP_map,
      List.countP_cons]
    cases h : p a
    · have : (List.countP ((fun x => x.all p) ∘ fun x => a :: x) ts) = 0 := by
        rw [List.countP_eq_zero]; intro x _; simp [h]
      simp [this]
    · have : ((fun x : List α => x.all p) ∘ fun x => a :: x) = fun x => x.all p := by
        funext x; simp [h]
      rw [this]; simp [Nat.add_mul, Nat.add_comm]

/-- Tuples whose every entry satisfies `p`. -/
theorem countP_all_tuples (p : α → Bool) (l : List α) : ∀ k,
    (tuples l k).countP (·.all p) = l.countP p ^ k
  | 0 => by simp [tuples]
  | k + 1 => by
    rw [tuples, countP_all_flatMap, countP_all_tuples p l k, Nat.pow_succ, Nat.mul_comm]

theorem countP_any_flatMap (p : α → Bool) (ts : List (List α)) : ∀ l : List α,
    (l.flatMap fun a => ts.map (a :: ·)).countP (·.any p) ≤
      l.countP p * ts.length + l.length * ts.countP (·.any p)
  | [] => by simp
  | a :: l => by
    have ih := countP_any_flatMap p ts l
    rw [List.flatMap_cons, List.countP_append, List.countP_map, List.countP_cons, List.length_cons]
    cases h : p a
    · have : ((fun x : List α => x.any p) ∘ fun x => a :: x) = fun x => x.any p := by
        funext x; simp [h]
      rw [this]; simp only [Nat.add_mul, Nat.one_mul]; simp; omega
    · have h1 : List.countP ((fun x : List α => x.any p) ∘ fun x => a :: x) ts ≤ ts.length :=
        List.countP_le_length
      simp only [Nat.add_mul, Nat.one_mul, ite_true]; omega

/-- **Grinding.** Of the outcomes of `Q` independent attempts, those with a success number at most
`Q · (successes of one attempt) · N^(Q-1)`, written without the subtraction. -/
theorem grinding_bound (p : α → Bool) (l : List α) : ∀ Q,
    l.length * (tuples l Q).countP (·.any p) ≤ Q * l.countP p * l.length ^ Q
  | 0 => by simp [tuples]
  | Q + 1 => by
    have ih := grinding_bound p l Q
    have h := countP_any_flatMap p (tuples l Q) l
    rw [length_tuples] at h
    have h' := Nat.mul_le_mul_left l.length h
    have ih' := Nat.mul_le_mul_left l.length ih
    have e1 : l.length * (l.countP p * l.length ^ Q) = l.countP p * l.length ^ (Q + 1) := by
      rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm l.length (l.length ^ Q)]
    have e2 : l.length * (Q * l.countP p * l.length ^ Q) =
        Q * l.countP p * l.length ^ (Q + 1) := by
      rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm l.length (l.length ^ Q)]
    rw [Nat.mul_add, e1] at h'
    rw [e2] at ih'
    show l.length * (List.flatMap _ l).countP _ ≤ _
    rw [Nat.succ_mul, Nat.add_mul]
    omega

end Counting

/-- The committed cost atoms `0 .. n-1`, what each reads, and which pass their own check. -/
structure Net where
  n : Nat
  cost : Nat → Nat
  reads : Nat → List Nat
  ok : Nat → Bool

namespace Net
variable (N : Net)

/-- An atom with everything it reads, to depth `h`. -/
def lineage : Nat → Nat → List Nat
  | 0, b => [b]
  | h + 1, b => b :: (N.reads b).flatMap (lineage h)

/-- Rule CA: an atom is charged when any check in its lineage fails. -/
def charged (h b : Nat) : Bool := (N.lineage h b).any fun c => !N.ok c

/-- One entry per unit of cost. A uniform draw from it is a cost-weighted sample. -/
def wheel : List Nat := (List.range N.n).flatMap fun b => List.replicate (N.cost b) b

/-- Cost of the atoms satisfying `p`. -/
def costOf (p : Nat → Bool) : Nat := N.wheel.countP p

/-- The samples a verifier accepts: no drawn atom is charged. -/
def accepting (h k : Nat) : Nat := (tuples N.wheel k).countP (·.all fun b => !N.charged h b)

theorem mem_lineage_self : ∀ h b, b ∈ N.lineage h b
  | 0, b => by simp [lineage]
  | h + 1, b => by simp [lineage]

/-- A consumer is charged when a block it reads fails its check. -/
theorem charged_of_read_bad (h b c : Nat) (hc : c ∈ N.reads b) (hbad : N.ok c = false) :
    N.charged (h + 1) b = true := by
  simp only [charged, List.any_eq_true]
  refine ⟨c, ?_, by simp [hbad]⟩
  simp only [lineage, List.mem_cons, List.mem_flatMap]
  exact Or.inr ⟨c, hc, N.mem_lineage_self h c⟩

theorem charged_of_bad (h b : Nat) (hbad : N.ok b = false) : N.charged h b = true := by
  simp only [charged, List.any_eq_true]
  exact ⟨b, N.mem_lineage_self h b, by simp [hbad]⟩

/-- With every check passing, every sample accepts. -/
theorem honest_accepts (h k : Nat) (hok : ∀ b, N.ok b = true) :
    N.accepting h k = N.wheel.length ^ k := by
  rw [accepting, countP_all_tuples]
  congr 1
  rw [List.countP_eq_length]
  intro b _
  simp [charged, hok]

end Net

/-- **Lineage cost soundness.** Let `skipped` mark atoms that were not computed, each of which fails its own
check or reads a block that fails, and let their cost be at least `a/b` of the total. Then among
the `C^k` outcomes of `k` cost-weighted draws, at most `((b-a)/b)^k · C^k` accept, and at least
`(1 - ((b-a)/b)^k) · C^k` reject. -/
theorem lineage_cost_detection_bound (N : Net) (h k a b : Nat) (skipped : Nat → Bool)
    (hskip : ∀ s, skipped s = true →
      N.ok s = false ∨ ∃ c ∈ N.reads s, N.ok c = false)
    (hcost : a * N.wheel.length ≤ b * N.costOf skipped) :
    b ^ k * N.accepting (h + 1) k ≤ (b - a) ^ k * N.wheel.length ^ k ∧
    b ^ k * N.wheel.length ^ k ≤
      b ^ k * (N.wheel.length ^ k - N.accepting (h + 1) k) + (b - a) ^ k * N.wheel.length ^ k := by
  have hle : N.costOf skipped ≤ N.wheel.countP (N.charged (h + 1)) := by
    refine List.countP_mono_left fun s _ hs => ?_
    rcases hskip s hs with hb | ⟨c, hc, hb⟩
    · exact N.charged_of_bad _ _ hb
    · exact N.charged_of_read_bad _ _ _ hc hb
  have hsum : N.wheel.countP (N.charged (h + 1)) +
      N.wheel.countP (fun s => !N.charged (h + 1) s) = N.wheel.length := by
    have := List.length_eq_countP_add_countP (N.charged (h + 1)) (l := N.wheel)
    rw [this]
    congr 1
  have hone : b * N.wheel.countP (fun s => !N.charged (h + 1) s) ≤ (b - a) * N.wheel.length := by
    have h1 := Nat.mul_le_mul_left b hle
    have h2 : b * N.wheel.countP (N.charged (h + 1)) +
        b * N.wheel.countP (fun s => !N.charged (h + 1) s) = b * N.wheel.length := by
      rw [← Nat.mul_add, hsum]
    rw [Nat.sub_mul]
    omega
  have hacc : b ^ k * N.accepting (h + 1) k ≤ (b - a) ^ k * N.wheel.length ^ k := by
    rw [Net.accepting, countP_all_tuples, ← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hone k
  refine ⟨hacc, ?_⟩
  have hlen : N.accepting (h + 1) k ≤ N.wheel.length ^ k := by
    rw [← length_tuples]; exact List.countP_le_length
  have : b ^ k * N.wheel.length ^ k =
      b ^ k * (N.wheel.length ^ k - N.accepting (h + 1) k) + b ^ k * N.accepting (h + 1) k := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hlen]
  omega

/-- A product with a zero operand checks out for every weight column and every contract, so its own
check says nothing about whether it was computed. -/
theorem zero_operand_passes (c : Contract) (s : Int) (n : Nat) (w : List Int) :
    c.convicts (isum (gemmTerms s (List.replicate n 0) w))
      (msum (gemmTerms s (List.replicate n 0) w)) 0 = false := by
  have h : ∀ (n : Nat) (w : List Int), isum (gemmTerms s (List.replicate n 0) w) = 0 ∧
      msum (gemmTerms s (List.replicate n 0) w) = 0 := by
    intro n
    induction n with
    | zero => intro w; simp [gemmTerms, isum, msum]
    | succ n ih =>
      intro w
      cases w with
      | nil => simp [gemmTerms, isum, msum]
      | cons a w =>
        have := ih w
        simp only [gemmTerms] at this
        simp [gemmTerms, List.replicate_succ, isum, msum, this.1, this.2]
  rw [(h n w).1, (h n w).2]
  simp [Contract.convicts]

/-- A cheap block 0 (a normalization, cost 1) whose exact output is `[5, 5]` commits `[0, 0]`; block 1
(a matrix product, cost 1000) reads it, skips the work and commits `0`. -/
def zeroedNet : Net where
  n := 2
  cost b := if b = 0 then 1 else 1000
  reads b := if b = 0 then [] else [0]
  ok b := if b = 0 then !(bf16Contract 0).convicts (isum [5]) (msum [5]) 0
    else !(bf16Contract 0).convicts (isum (gemmTerms 1 [0, 0] [3, 4])) (msum (gemmTerms 1 [0, 0] [3, 4])) 0

/-- **Zero-operand trivialization.** Charging each block for its own check (`h = 0`) finds cost
1 of 1,001 bad although all of it was skipped; charging the consumer for the block it reads
finds all 1,001. -/
#tooth tooth_zero_operand_trivialization :
    zeroedNet.ok 1 = true ∧
    zeroedNet.costOf (zeroedNet.charged 0) = 1 ∧
    zeroedNet.costOf (zeroedNet.charged 1) = 1001 ∧ zeroedNet.wheel.length = 1001 := by
  have h0 : zeroedNet.ok 0 = false := by decide
  have h1 : zeroedNet.ok 1 = true := by decide
  have w : ∃ m, m = 1000 ∧ zeroedNet.wheel = 0 :: List.replicate m 1 := by
    refine ⟨zeroedNet.cost 1, rfl, ?_⟩
    show List.flatMap (fun b => List.replicate (zeroedNet.cost b) b) [0, 1] = _
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      show zeroedNet.cost 0 = 1 from rfl]
    rfl
  obtain ⟨m, hm, w⟩ := w
  have c00 : zeroedNet.charged 0 0 = true := by simp [Net.charged, Net.lineage, h0]
  have c01 : zeroedNet.charged 0 1 = false := by simp [Net.charged, Net.lineage, h1]
  have c10 : zeroedNet.charged 1 0 = true := zeroedNet.charged_of_bad _ _ h0
  have c11 : zeroedNet.charged 1 1 = true :=
    zeroedNet.charged_of_read_bad 0 1 0 (by simp [zeroedNet]) h0
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [Net.costOf, w, List.countP_cons, List.countP_replicate, c00, c01]; rfl
  · rw [Net.costOf, w, List.countP_cons, List.countP_replicate, c10, c11, hm]; rfl
  · rw [w, List.length_cons, List.length_replicate, hm]

/-! ## B. Requantization with a committed scale -/

/-- `acc · num / den` rounded to nearest, ties to even, sign-symmetric. -/
def requant (acc : Int) (num den : Nat) : Int :=
  if acc < 0 then -(Half.rneDiv (acc.natAbs * num) den : Int)
  else (Half.rneDiv (acc.natAbs * num) den : Int)

/-- `q` is a nearest integer to `t / d`, and the even one when two are nearest. -/
def IsNearestEven (t : Int) (d : Nat) (q : Int) : Prop :=
  2 * (t - q * d).natAbs < d ∨ (2 * (t - q * d).natAbs = d ∧ q % 2 = 0)

theorem isNearestEven_unique {t : Int} {d : Nat} {p q : Int} (hd0 : 0 < d)
    (hp : IsNearestEven t d p) (hq : IsNearestEven t d q) : p = q := by
  have key : ∀ {p q : Int}, IsNearestEven t d p → IsNearestEven t d q → ¬ p < q := by
    intro p q hp hq hlt
    have hd : (d : Int) ≤ (q - p) * d := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ q - p by omega) (Int.natCast_nonneg d)
      simpa using this
    have e : (q - p) * (d : Int) = q * d - p * d := Int.sub_mul ..
    have h2 : q - p = 1 ∨ 2 * (d : Int) ≤ (q - p) * d := by
      rcases Int.lt_or_le (q - p) 2 with h | h
      · left; omega
      · right; exact Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg d)
    simp only [IsNearestEven] at hp hq
    generalize p * (d : Int) = P at *
    generalize q * (d : Int) = Q at *
    generalize (q - p) * (d : Int) = R at *
    omega
  have h1 := key hp hq
  have h2 := key hq hp
  omega

theorem rneDiv_nearest (t d : Nat) (hd : 0 < d) :
    IsNearestEven (t : Int) d (Half.rneDiv t d : Int) := by
  have e := Nat.div_add_mod t d
  have hr := Nat.mod_lt t hd
  have e' : (t : Int) = (d : Int) * ((t / d : Nat) : Int) + ((t % d : Nat) : Int) := by
    exact_mod_cast e.symm
  have c : ((t / d : Nat) : Int) * (d : Int) = (d : Int) * ((t / d : Nat) : Int) := Int.mul_comm ..
  have c1 : (((t / d + 1 : Nat)) : Int) * (d : Int) = (d : Int) * ((t / d : Nat) : Int) + d := by
    rw [Int.natCast_add, Int.add_mul, c]; simp
  simp only [Half.rneDiv, IsNearestEven]
  generalize hX : (d : Int) * ((t / d : Nat) : Int) = X at *
  split
  · rw [c1]; omega
  · rw [c]; omega

theorem requant_nearest (acc : Int) (num den : Nat) (hd : 0 < den) :
    IsNearestEven (acc * num) den (requant acc num den) := by
  have h := rneDiv_nearest (acc.natAbs * num) den hd
  unfold requant
  split
  · rename_i hneg
    have e : acc * (num : Int) = -((acc.natAbs * num : Nat) : Int) := by
      rw [Int.natCast_mul, ← Int.neg_mul]; congr 1; omega
    rw [e]
    simp only [IsNearestEven, Int.neg_mul] at h ⊢
    omega
  · rename_i hpos
    have e : acc * (num : Int) = ((acc.natAbs * num : Nat) : Int) := by
      rw [Int.natCast_mul]; congr 1; omega
    rw [e]; exact h

/-- Public parameters of the relation: the prime, the width of every denominator and bounds on
the accumulator, the numerator and the output. No scale appears. -/
structure Params where
  p : Nat
  n : Nat
  accB : Nat
  numB : Nat
  qB : Nat

/-- The bounds under which the division identity cannot wrap modulo `p`. -/
def Params.NoWrap (P : Params) : Prop :=
  2 * (P.accB * P.numB) + 2 ^ P.n + (2 * 2 ^ P.n * P.qB + 2 * 2 ^ P.n) < P.p

/-- The private scale, normalized: `den` has its top bit at position `n - 1`. -/
structure Scale where
  num : Nat
  den : Nat

/-- What the prover holds for one output: the scale and the bits of the shifted remainder
`z = 2·acc·num + den - 2·den·q`. -/
structure Wit where
  scale : Scale
  zbits : List Bool

/-- **The constraints.** The division identity is only known modulo `p`. The remainder is the
top-weight word of `2·den`; its last weight is `2·den + 1 - 2^n`, linear in the committed `den`. -/
structure Requant (P : Params) (w : Wit) (acc q : Int) : Prop where
  den_lo : 2 ^ (P.n - 1) ≤ w.scale.den
  den_hi : w.scale.den < 2 ^ P.n
  num_le : w.scale.num ≤ P.numB
  acc_le : acc.natAbs ≤ P.accB
  q_le : q.natAbs ≤ P.qB
  zlen : w.zbits.length = P.n + 1
  ident : (P.p : Int) ∣ 2 * (acc * w.scale.num) + w.scale.den -
    (2 * w.scale.den * q + topWeightEval (2 * w.scale.den) w.zbits)
  tie : topWeightEval (2 * w.scale.den) w.zbits = 0 ∨
    topWeightEval (2 * w.scale.den) w.zbits = 2 * w.scale.den → q % 2 = 0

theorem eq_zero_of_dvd_small {p : Nat} {x : Int} (h : (p : Int) ∣ x) (hx : x.natAbs < p) : x = 0 := by
  obtain ⟨k, rfl⟩ := h
  rcases Int.lt_trichotomy k 0 with hk | hk | hk
  · rw [Int.natAbs_mul, Int.natAbs_natCast] at hx
    have := Nat.mul_le_mul_left p (show 1 ≤ k.natAbs by omega)
    omega
  · simp [hk]
  · rw [Int.natAbs_mul, Int.natAbs_natCast] at hx
    have := Nat.mul_le_mul_left p (show 1 ≤ k.natAbs by omega)
    omega

theorem two_pow_pred (n : Nat) (hn : 1 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  rw [← Nat.pow_succ']; congr 1; omega

/-- **Soundness with a hidden scale.** The constraints force `q` to be the round-half-to-even quotient
under the committed scale. -/
theorem hiddenScale_requant_sound (P : Params) (hn : 1 ≤ P.n) (hP : P.NoWrap) (w : Wit)
    (acc q : Int) (h : Requant P w acc q) : q = requant acc w.scale.num w.scale.den := by
  obtain ⟨⟨num, den⟩, zbits⟩ := w
  obtain ⟨hlo, hhi, hnum, hacc, hq, hz, hid, htie⟩ := h
  simp only at *
  have hdpos : 0 < den := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hlo
  have hzle : topWeightEval (2 * den) zbits ≤ 2 * den :=
    topWeight_sound (2 * den) (P.n + 1) (by omega)
      (by rw [Nat.add_sub_cancel, two_pow_pred P.n hn]; omega) zbits hz
  generalize topWeightEval (2 * den) zbits = z at *
  have b1 : (acc * (num : Int)).natAbs ≤ P.accB * P.numB := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul hacc hnum
  have b2 : (2 * (den : Int) * q).natAbs ≤ 2 * 2 ^ P.n * P.qB := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (by omega) hq
  simp only [Params.NoWrap] at hP
  have hzero := eq_zero_of_dvd_small hid (by omega)
  refine isNearestEven_unique hdpos ?_ (requant_nearest acc num den hdpos)
  have e : 2 * (den : Int) * q = 2 * (q * den) := by rw [Int.mul_assoc, Int.mul_comm (den : Int) q]
  rw [e] at hzero
  simp only [IsNearestEven]
  generalize acc * (num : Int) = t at *
  generalize q * (den : Int) = Q at *
  by_cases ht : z = 0 ∨ z = 2 * den
  · right; exact ⟨by omega, htie ht⟩
  · left; omega

/-- **Completeness.** For a normalized scale within the bounds, the rounded quotient has a witness. -/
theorem hiddenScale_requant_complete (P : Params) (hn : 1 ≤ P.n) (s : Scale) (acc : Int)
    (hlo : 2 ^ (P.n - 1) ≤ s.den) (hhi : s.den < 2 ^ P.n) (hnum : s.num ≤ P.numB)
    (hacc : acc.natAbs ≤ P.accB) (hq : (requant acc s.num s.den).natAbs ≤ P.qB) :
    ∃ zbits, Requant P ⟨s, zbits⟩ acc (requant acc s.num s.den) := by
  obtain ⟨num, den⟩ := s
  simp only at *
  have hdpos : 0 < den := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hlo
  have hnear := requant_nearest acc num den hdpos
  generalize requant acc num den = q at *
  have e : 2 * (den : Int) * q = 2 * (q * den) := by rw [Int.mul_assoc, Int.mul_comm (den : Int) q]
  have hr : ∃ z : Nat, z ≤ 2 * den ∧ 2 * (acc * (num : Int)) + den - (2 * den * q + z) = 0 ∧
      (z = 0 ∨ z = 2 * den → q % 2 = 0) := by
    refine ⟨(2 * (acc * (num : Int)) + den - 2 * (q * den)).toNat, ?_⟩
    rw [e]
    simp only [IsNearestEven] at hnear
    generalize acc * (num : Int) = t at *
    generalize q * (den : Int) = Q at *
    omega
  obtain ⟨z, hz, hid, ht⟩ := hr
  have hp := two_pow_pred P.n hn
  obtain ⟨bs, hl, he⟩ := topWeight_complete (2 * den) (P.n + 1) (by omega)
    (by rw [Nat.add_sub_cancel]; omega) (by rw [Nat.pow_succ]; omega) z hz
  exact ⟨bs, hlo, hhi, hnum, hacc, hq, hl, by rw [he, hid]; exact Int.dvd_zero _, by rw [he]; exact ht⟩

/-- A public requantization profile over the workshop's prime. The magnitude
limits of the accumulator and output are 32-bit words. The numerator and
normalized denominator use at most 16 bits. -/
def Params.wordScale (a q : UInt32) (u : UInt16) (width : Fin 16) : Params :=
  ⟨Dsig.Piop.p61, width.val + 1, a.toNat, u.toNat, q.toNat⟩

theorem Params.wordScale_noWrap (a q : UInt32) (u : UInt16) (width : Fin 16) :
    (wordScale a q u width).NoWrap := by
  have ha : a.toNat ≤ 2 ^ 32 := Nat.le_of_lt a.toNat_lt
  have hq : q.toNat ≤ 2 ^ 32 := Nat.le_of_lt q.toNat_lt
  have hu : u.toNat ≤ 2 ^ 16 := Nat.le_of_lt u.toNat_lt
  have hd : 2 ^ (width.val + 1) ≤ (2 : Nat) ^ 16 := Nat.pow_le_pow_right (by decide) width.isLt
  have lhs := Nat.mul_le_mul ha hu
  have rhs := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd) hq
  unfold NoWrap wordScale Dsig.Piop.p61
  dsimp only
  omega

/-- For these public words a satisfying hidden-scale witness gives exactly the
rounded output, and the rounded output in range has a witness. -/
theorem wordScale_requant_iff (a b : UInt32) (u : UInt16) (width : Fin 16) (s : Scale) (acc q : Int)
    (lo : 2 ^ width.val ≤ s.den) (hi : s.den < 2 ^ (width.val + 1))
    (num : s.num ≤ u.toNat) (ha : acc.natAbs ≤ a.toNat) (hq : q.natAbs ≤ b.toNat) :
    (∃ bits, Requant (Params.wordScale a b u width) ⟨s, bits⟩ acc q) ↔
      q = requant acc s.num s.den := by
  have hn : 1 ≤ (Params.wordScale a b u width).n := Nat.succ_pos _
  constructor
  · rintro ⟨bits, h⟩
    exact hiddenScale_requant_sound _ hn (Params.wordScale_noWrap a b u width) _ _ _ h
  · rintro rfl
    exact hiddenScale_requant_complete _ hn s acc lo hi num ha hq

/-- One commitment admits one output per accumulator, or it is opened to two scales. -/
theorem hiddenScale_binding {C R : Type} (com : Scale → R → C) (P : Params) (hn : 1 ≤ P.n)
    (hP : P.NoWrap) (w w' : Wit) (r r' : R) (acc q q' : Int)
    (hc : com w.scale r = com w'.scale r')
    (h : Requant P w acc q) (h' : Requant P w' acc q') :
    q = q' ∨ (w.scale ≠ w'.scale ∧ com w.scale r = com w'.scale r') := by
  by_cases e : w.scale = w'.scale
  · left
    rw [hiddenScale_requant_sound P hn hP w acc q h, hiddenScale_requant_sound P hn hP w' acc q' h', e]
  · exact Or.inr ⟨e, hc⟩

theorem isNearestEven_scale (t : Int) (d : Nat) (q : Int) (m : Nat) (hm : 0 < m)
    (h : IsNearestEven t d q) : IsNearestEven (t * m) (d * m) q := by
  have e : t * (m : Int) - q * ((d * m : Nat) : Int) = (t - q * d) * m := by
    rw [Int.natCast_mul, Int.sub_mul, Int.mul_assoc]
  simp only [IsNearestEven, e, Int.natAbs_mul, Int.natAbs_natCast]
  rw [← Nat.mul_assoc]
  rcases h with h | ⟨h, hq⟩
  · exact Or.inl (Nat.mul_lt_mul_of_pos_right h hm)
  · exact Or.inr ⟨by rw [h], hq⟩

/-- **The public width hides the scale's size.** Every denominator below `2^n` is a power of two
away from one with its top bit at `n - 1`, and the quotient does not change. -/
theorem normalize_den (n : Nat) (num den : Nat) (hd : 0 < den) (hlt : den < 2 ^ n) :
    ∃ k, 2 ^ (n - 1) ≤ den * 2 ^ k ∧ den * 2 ^ k < 2 ^ n ∧
      ∀ acc, requant acc (num * 2 ^ k) (den * 2 ^ k) = requant acc num den := by
  have hw := bitWidth_spec den hd
  have hle : bitWidth den ≤ n := by
    rcases Nat.lt_or_ge n (bitWidth den) with h | h
    · have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show n ≤ bitWidth den - 1 by omega)
      omega
    · exact h
  have h1 : 1 ≤ bitWidth den := by simp [bitWidth]
  refine ⟨n - bitWidth den, ?_, ?_, fun acc => ?_⟩
  · have := Nat.mul_le_mul_right (2 ^ (n - bitWidth den)) hw.1
    rwa [← Nat.pow_add, show bitWidth den - 1 + (n - bitWidth den) = n - 1 by omega] at this
  · have := Nat.mul_lt_mul_of_pos_right hw.2 (Nat.pow_pos (n := n - bitWidth den) (show 0 < 2 by omega))
    rwa [← Nat.pow_add, show bitWidth den + (n - bitWidth den) = n by omega] at this
  · have hm : 0 < 2 ^ (n - bitWidth den) := Nat.pow_pos (by omega)
    refine isNearestEven_unique (Nat.mul_pos hd hm) (requant_nearest acc _ _ (Nat.mul_pos hd hm)) ?_
    have := isNearestEven_scale _ _ _ _ hm (requant_nearest acc num den hd)
    rwa [Int.mul_assoc, ← Int.natCast_mul] at this

/-- **Without the range of the remainder every output passes**: for any scale and any claimed `q` some
integer `z` satisfies the division identity exactly. -/
#tooth tooth_unchecked_remainder_forges : ∀ (acc q : Int) (num den : Nat),
    ∃ z : Int, 2 * (acc * num) + den = 2 * den * q + z :=
  fun acc q num den => ⟨2 * (acc * num) + den - 2 * den * q, by omega⟩

/-- **Ordinary binary bits overflow the range.** For `7 · 5 / 9` (exactly `35/9`, nearest `4`), the
five-bit word `25` closes the identity for the false output `3`. As a binary word it is accepted;
the top-weight word of `18` stops at `18`, and no five bits reach `25`. -/
#tooth tooth_binary_remainder_overflow :
    requant 7 5 9 = 4 ∧
    (2 * (7 * 5) + 9 : Int) = 2 * 9 * 3 + binVal [true, false, false, true, true] ∧
    ∀ bs : List Bool, bs.length = 5 → topWeightEval 18 bs ≠ 25 := by
  refine ⟨by decide, by decide, fun bs h => ?_⟩
  have := topWeight_sound 18 5 (by decide) (by decide) bs h
  omega

/-- A tie goes to the even neighbour on both sides of zero, and the tie constraint is what decides it: at
`5/2` both `2` and `3` leave a remainder of half the denominator. -/
#tooth tooth_tie_needs_parity :
    requant 5 1 2 = 2 ∧ requant (-5) 1 2 = -2 ∧ requant 7 1 2 = 4 ∧
    2 * ((5 : Int) - 2 * 2).natAbs = 2 ∧ 2 * ((5 : Int) - 3 * 2).natAbs = 2 := by decide

#assert_std_axioms isum_perm msum_perm runs_pow runs_error runs_bounded
#assert_std_axioms honest_gemm_not_convicted convicted_is_outside contract_example
  honest_scaled_kernel_not_convicted
#assert_std_axioms singleHop_completeness singleHop_sound chained_reference_diverges
  no_chained_tolerance
#assert_std_axioms countP_all_tuples grinding_bound Net.honest_accepts lineage_cost_detection_bound
  zero_operand_passes tooth_zero_operand_trivialization
#assert_std_axioms requant_nearest hiddenScale_requant_sound hiddenScale_requant_complete
  hiddenScale_binding normalize_den tooth_unchecked_remainder_forges
  tooth_binary_remainder_overflow tooth_tie_needs_parity

end Dsig.Infer.SingleHop
