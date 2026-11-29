import Dsig.Piop.TwistZeroCheck

/-! # `Dsig.Spine.Wiring` — the random weighting of copy and constant constraints

`crates/dsig-spine/src/wiring.rs` checks a public list of constraints on the committed table
`m`: "positions `p` and `q` hold the same bit" and "position `p` holds `c`". Constraint `i` has
the defect `d_i = m(p) - m(q)` or `m(p) - c`, and the verifier tests the single equation
`Σ_i eq(r, i) d_i = 0` at a point `r` drawn after the commitment.

* `wiring_zero_test`: if some constraint fails, that equation holds for at most `n · |S|^(n-1)`
  of the points `r ∈ S^n`, where `2^n` bounds the number of constraints.
* teeth: summing the defects without weights accepts two failing constraints whose defects
  cancel, and the weighted test rejects them.

Not proved here: that the left side equals `Σ_x W_r(x) m(x)` minus the constants' target (the
rearrangement the verifier computes `W_r` from), and the sumcheck that reduces that sum to one
claim on `m`. -/

namespace Dsig.Spine.Wiring

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false

variable {R : Type}

inductive Constraint (R : Type) where
  | equal (p q : Nat)
  | fixed (p : Nat) (c : R)

def Constraint.Holds (m : Nat → R) : Constraint R → Prop
  | .equal p q => m p = m q
  | .fixed p c => m p = c

def Constraint.defect [CommRingOps R] (m : Nat → R) : Constraint R → R
  | .equal p q => sub (m p) (m q)
  | .fixed p c => sub (m p) c

/-- The defects as a table: entry `i` is the defect of constraint `i`, and zero past the list. -/
def defects [CommRingOps R] (m : Nat → R) (cs : List (Constraint R)) : Nat → R :=
  fun i => ((cs.map (Constraint.defect m))[i]?).getD zero

theorem length_of_mem_tuples {α : Type} (S : List α) : ∀ (n : Nat) (rs : List α),
    rs ∈ tuples S n → rs.length = n
  | 0, rs, h => by
    simp only [tuples, List.mem_singleton] at h
    rw [h]; rfl
  | n + 1, rs, h => by
    simp only [tuples, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, _, tl, htl, rfl⟩ := h
    simp [length_of_mem_tuples S n tl htl]

section Domain
variable [LawfulIntegralDomain R] [DecidableEq R]

omit [DecidableEq R] in
theorem defect_ne_zero {m : Nat → R} {c : Constraint R} (h : ¬ c.Holds m) : c.defect m ≠ zero := by
  cases c with
  | equal p q => exact fun h0 => h (eq_of_sub_eq_zero h0)
  | fixed p v => exact fun h0 => h (eq_of_sub_eq_zero h0)

/-- **The zero test.** If a constraint fails, the weighted sum of the defects vanishes at no
more than an `n / |S|` fraction of the points. -/
theorem wiring_zero_test (S : List R) (hS : S.Nodup) (m : Nat → R) (cs : List (Constraint R))
    (n : Nat) (hn : cs.length ≤ 2 ^ n) (hbad : ∃ c ∈ cs, ¬ c.Holds m) :
    ((tuples S n).filter fun r => decide (mle (defects m cs) r = zero)).length * S.length
      ≤ n * S.length ^ n := by
  obtain ⟨c, hc, hfail⟩ := hbad
  obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hc
  have hne : ∃ v, v ∈ [defects m cs] ∧ ∃ x, x < 2 ^ n ∧ v x ≠ zero := by
    refine ⟨defects m cs, List.mem_singleton.mpr rfl, i, Nat.lt_of_lt_of_le hi hn, ?_⟩
    have : defects m cs i = c.defect m := by
      simp [defects, hi, hci]
    rw [this]
    exact defect_ne_zero hfail
  have h := batched_zero_count S hS (defects m cs) [] n hne
  have hcongr : ((tuples S n).filter fun r => decide (mle (defects m cs) r = zero)) =
      (tuples S (n + ([] : List (Nat → R)).length)).filter (fun rs => decide
        (linComb (mle (defects m cs) (rs.take n))
          (([] : List (Nat → R)).map (fun v => mle v (rs.take n))) (rs.drop n) = zero)) := by
    show ((tuples S n).filter _) = (tuples S n).filter _
    apply List.filter_congr
    intro rs hrs
    have hlen := length_of_mem_tuples S n rs hrs
    rw [List.take_of_length_le (Nat.le_of_eq hlen)]
    rfl
  rw [hcongr]
  exact h

end Domain

/-! ## Teeth

The table `m = 0` on two positions, and the constraints "position 0 holds 1" and "position 1
holds -1". Both fail, with defects `-1` and `1`. -/

def toothTable : Nat → Int := fun _ => 0
def toothConstraints : List (Constraint Int) := [.fixed 0 1, .fixed 1 (-1)]

/-- A verifier that adds the defects without weights accepts: they cancel. -/
theorem tooth_unweighted_sum_accepts :
    toothTable 0 ≠ 1 ∧ toothTable 1 ≠ -1 ∧
      add (defects toothTable toothConstraints 0) (defects toothTable toothConstraints 1) = 0 := by
  decide

/-- The weighted test rejects them at the point `r = 2`. -/
theorem tooth_weighted_test_rejects : mle (defects toothTable toothConstraints) [2] ≠ 0 := by
  decide

end Dsig.Spine.Wiring
