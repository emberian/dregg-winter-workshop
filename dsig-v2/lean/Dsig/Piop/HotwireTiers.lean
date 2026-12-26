-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.HotwireLink

/-!
# Completeness of the tier counts

A permutation may list the cycles in any order. If each cycle belongs to
the half-open interval allocated to its row, the public tier checks hold
at every active cycle. Empty intermediate intervals are allowed.
-/

namespace Dsig.Piop.HotwireLink

open Dsig.Piop.Twist Dsig.Piop.PointerLink
open CommRingOps LawfulCommRing
set_option autoImplicit false
variable {T : Nat} {R : Type} [LawfulIntegralDomain R]

theorem tierCoverage_of_intervals (σ tier : Fin T → Nat) (bounds : Nat → Nat)
    (mono : ∀ i j, i ≤ j → bounds i ≤ bounds j) (perm : Permutes σ)
    (placed : ∀ g, bounds (tier g) ≤ σ g ∧ σ g < bounds (tier g + 1)) :
    TierCoverage (R := R) σ tier bounds := by
  intro g j
  let k := tier g
  have le := mono k (k + 1) (Nat.le_succ _)
  by_cases inside : bounds k ≤ j.val ∧ j.val < bounds (k + 1)
  · have same : tierCount σ tier k j.val = (countAt σ j.val : R) := by
      apply sumTo_congr
      intro i hi
      simp only [active, dite_eq_left hi]
      let r : Fin T := ⟨i, hi⟩
      by_cases hit : j.val = σ r
      · have eq : tier r = k := by
          have h := placed r
          rcases Nat.lt_trichotomy (tier r) k with lt | eq | gt
          · have := mono (tier r + 1) k lt
            omega
          · exact eq
          · have := mono (k + 1) (tier r) gt
            omega
        exact ite_eq_left eq
      · simp [ind, bitVal, show j.val ≠ σ ⟨i, hi⟩ from hit]
    change tierCount σ tier k j.val = (interval bounds k j.val : R)
    rw [same, countAt_permutes σ perm]
    simp [interval, prefixTable, bitVal, j.isLt, inside.2, Nat.not_lt.mpr inside.1, sub_zero]
  · have empty : tierCount σ tier k j.val = (zero : R) := by
      apply sumTo_eq_zero
      intro i hi
      simp only [active, dite_eq_left hi]
      split
      · rename_i e
        have h := placed ⟨i, hi⟩
        rw [e] at h
        have miss : j.val ≠ σ ⟨i, hi⟩ := fun he => inside (he.symm ▸ h)
        simp [ind, bitVal, miss]
      · rfl
    change tierCount σ tier k j.val = (interval bounds k j.val : R)
    rw [empty]
    by_cases low : j.val < bounds k
    · simp [interval, prefixTable, bitVal, low, Nat.lt_of_lt_of_le low le, sub_self]
    · have high : ¬ j.val < bounds (k + 1) := by omega
      simp [interval, prefixTable, bitVal, low, high, sub_self]

theorem tierCoverage_iff_placed (σ tier : Fin T → Nat) (bounds : Nat → Nat)
    (mono : ∀ i j, i ≤ j → bounds i ≤ bounds j) (perm : Permutes σ) :
    TierCoverage (R := R) σ tier bounds ↔
      ∀ g, bounds (tier g) ≤ σ g ∧ σ g < bounds (tier g + 1) := by
  have cover : Coverage (R := R) σ := by
    intro j
    rw [countAt_permutes σ perm]
    simp [prefixTable, bitVal, j.isLt]
  exact ⟨tier_interval σ tier bounds mono cover, tierCoverage_of_intervals σ tier bounds mono perm⟩

attribute [local instance] boolRing

/-- The same permutation passes or fails solely according to whether its
two rows are assigned the correct ranks. -/
#tooth swapped_ranks_fail :
    TierCoverage (T := 2) (R := Bool) (fun g => 1 - g.val) (fun g => 1 - g.val) id ∧
    ¬ TierCoverage (T := 2) (R := Bool) (fun g => 1 - g.val) Fin.val id := by
  unfold TierCoverage
  decide

#assert_std_axioms tierCoverage_of_intervals tierCoverage_iff_placed swapped_ranks_fail

end Dsig.Piop.HotwireLink
