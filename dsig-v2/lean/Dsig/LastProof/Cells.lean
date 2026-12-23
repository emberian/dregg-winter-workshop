-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.LastProof.Arith
import Dsig.Piop.TwistSharedAlg
import Dsig.Tactics.FieldAlg

/-!
# `Dsig.LastProof.Cells` — a committed table of digits below five

The last proof commits to one table `T` over a prime field. A cell holds a digit below five, and one sum-check says so of every cell:
`Σ_x eq(τ, x) Z(T(x)) = 0` for `Z(t) = t (t - 1) (t - 2) (t - 3) (t - 4)`.

* `cells_point`: a table that is not of digits is hidden by at most `n / |S|` of the points `τ`.
* `cells_sumcheck`: at a point that does not hide the fault, the sum-check passes on at most `6 n / |S|` of its challenges, whatever the prover
  sends, its last claim read off the true multilinear extension.
* `dig`, `natToRing_dig`: the digit a cell holds; `evN_range`: a polynomial given by its coefficients, as a sum.
* `combination_points`: values that differ from the truth somewhere combine to the same, by powers of a point, at fewer points than there are values.
-/

namespace Dsig.LastProof

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.Twist.Shared Dsig.BinField Dsig.Crypto.DovetailBitLift
open CommRingOps LawfulCommRing

section Cells

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

/-- `t (t - 1) (t - 2) (t - 3) (t - 4)`: zero on the digits below five, and in a field of more than four elements nowhere else. -/
def z5 (t : E) : E :=
  mul t (mul (sub t one) (mul (sub t (natToRing 2)) (mul (sub t (natToRing 3)) (sub t (natToRing 4)))))

/-- What the first check sums, less its `eq`. -/
def cellDefect (T : Nat → E) (x : Nat) : E := z5 (T x)

/-- A table of digits below five. -/
def Cells (T : Nat → E) (n : Nat) : Prop := ∀ x, x < 2 ^ n → ∃ d, d ≤ 4 ∧ T x = natToRing d

theorem digit_of_z5 {t : E} (h : z5 t = zero) : ∃ d, d ≤ 4 ∧ t = natToRing d := by
  unfold z5 at h
  rcases LawfulIntegralDomain.mul_eq_zero _ _ h with h | h
  · exact ⟨0, by omega, h⟩
  rcases LawfulIntegralDomain.mul_eq_zero _ _ h with h | h
  · exact ⟨1, by omega, by rw [natToRing_one']; exact LawfulCommRing.eq_of_sub_eq_zero h⟩
  rcases LawfulIntegralDomain.mul_eq_zero _ _ h with h | h
  · exact ⟨2, by omega, LawfulCommRing.eq_of_sub_eq_zero h⟩
  rcases LawfulIntegralDomain.mul_eq_zero _ _ h with h | h
  · exact ⟨3, by omega, LawfulCommRing.eq_of_sub_eq_zero h⟩
  · exact ⟨4, by omega, LawfulCommRing.eq_of_sub_eq_zero h⟩

theorem cells_of_defect (T : Nat → E) (n : Nat) (h : ∀ x, x < 2 ^ n → cellDefect T x = zero) : Cells T n :=
  fun x hx => digit_of_z5 (h x hx)

/-- **Cells, the point.** A table that is not of digits is hidden by at most `n / |S|` of the points `τ`. -/
theorem cells_point (S : List E) (hS : S.Nodup) (T : Nat → E) (n : Nat) (hbad : ¬ Cells T n) :
    ((tuples S n).filter fun τ => decide (mle (cellDefect T) τ = zero)).length * S.length ≤ n * S.length ^ n := by
  apply mle_zero_count S hS
  apply Classical.byContradiction
  intro hno
  exact hbad (cells_of_defect T n fun x hx => Classical.byContradiction fun h => hno ⟨x, hx, h⟩)

/-- The summand of the first check: `eq · Z(T)`, by the powers of `T`. -/
def cellTerms (T : Nat → E) (τ : List E) : List (Term E) :=
  [(one, [.full (eqTab τ), .full T, .full T, .full T, .full T, .full T]),
   (neg (natToRing 10), [.full (eqTab τ), .full T, .full T, .full T, .full T]),
   (natToRing 35, [.full (eqTab τ), .full T, .full T, .full T]),
   (neg (natToRing 50), [.full (eqTab τ), .full T, .full T]),
   (natToRing 24, [.full (eqTab τ), .full T])]

theorem full_valid_terms (ts : List (E × List (Nat → E))) :
    TermsValid (ts.map fun t => (t.1, t.2.map Factor.full)) := by
  intro t ht f hf
  simp only [List.mem_map] at ht
  obtain ⟨t', _, rfl⟩ := ht
  simp only [List.mem_map] at hf
  obtain ⟨g, _, rfl⟩ := hf
  exact Factor.full_valid g

/-- `Z` by its coefficients. -/
theorem z5_expand (e t : E) :
    add (mul one (mul e (mul t (mul t (mul t (mul t (mul t one)))))))
      (add (mul (neg (natToRing 10)) (mul e (mul t (mul t (mul t (mul t one))))))
        (add (mul (natToRing 35) (mul e (mul t (mul t (mul t one)))))
          (add (mul (neg (natToRing 50)) (mul e (mul t (mul t one)))) (add (mul (natToRing 24) (mul e (mul t one))) zero))))
    = mul e (z5 t) := by
  simp only [z5, natToRing]
  field_alg

theorem cellTerms_sum (T : Nat → E) (τ : List E) :
    cubeSum (cellTerms T τ) τ.length = mle (cellDefect T) τ := by
  rw [← sum_eq_mul_eq_mle]
  unfold cubeSum
  apply sumTo_congr
  intro x _
  exact z5_expand (eqTab τ x) (T x)

/-- **Cells, the sum-check.** At a point that does not hide the fault, the rounds and the last check, against the true extensions, pass
on at most `6 n / |S|` of the challenges, whatever the prover sends. -/
theorem cells_sumcheck (S : List E) (hS : S.Nodup) (T : Nat → E) (τ : List E) (hτ : mle (cellDefect T) τ ≠ zero)
    (P : List E → UniPoly E) :
    ((tuples S τ.length).filter fun rs => decide
        (scRun P (fun _ => 6) [] zero rs = some (evalMle (cellTerms T τ) rs))).length * S.length
      ≤ degSum (fun _ => 6) 0 τ.length * S.length ^ τ.length := by
  refine sumcheck_sound_terms S hS τ.length (cellTerms T τ) ?_ (fun _ => 6) ?_ P zero ?_
  · exact full_valid_terms [(one, [eqTab τ, T, T, T, T, T]), (neg (natToRing 10), [eqTab τ, T, T, T, T]),
      (natToRing 35, [eqTab τ, T, T, T]), (neg (natToRing 50), [eqTab τ, T, T]), (natToRing 24, [eqTab τ, T])]
  · intro t ht i
    simp only [cellTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [termDeg, Factor.full]
  · rw [cellTerms_sum]; exact fun h => hτ h.symm


/-- The digit a cell holds. -/
def dig (t : E) : Nat :=
  if t = zero then 0 else if t = one then 1 else if t = natToRing 2 then 2 else if t = natToRing 3 then 3 else 4

theorem dig_le (t : E) : dig t ≤ 4 := by
  unfold dig
  split
  · omega
  split
  · omega
  split
  · omega
  split <;> omega

theorem natToRing_dig {t : E} (h : ∃ d, d ≤ 4 ∧ t = natToRing d) : natToRing (dig t) = t := by
  unfold dig
  by_cases h0 : t = zero
  · rw [ite_eq_left h0]; exact h0.symm
  rw [ite_eq_right h0]
  by_cases h1 : t = one
  · rw [ite_eq_left h1, natToRing_one']; exact h1.symm
  rw [ite_eq_right h1]
  by_cases h2 : t = natToRing 2
  · rw [ite_eq_left h2]; exact h2.symm
  rw [ite_eq_right h2]
  by_cases h3 : t = natToRing 3
  · rw [ite_eq_left h3]; exact h3.symm
  rw [ite_eq_right h3]
  obtain ⟨d, hd, rfl⟩ := h
  have h4 : d = 4 := by
    rcases d with _ | _ | _ | _ | _ | d
    · exact absurd rfl h0
    · exact absurd natToRing_one' h1
    · exact absurd rfl h2
    · exact absurd rfl h3
    · rfl
    · omega
  rw [h4]
/-- A polynomial given by its coefficients, as a sum. -/
theorem evN_range (β : E) (f : Nat → Nat) : ∀ n, evN β ((List.range n).map f) =
    sumTo (fun i => mul (ringPow β i) (natToRing (f i))) n
  | 0 => rfl
  | n + 1 => by
    have key : ∀ (l : List Nat) (x : Nat), evN β (l ++ [x]) = add (evN β l) (mul (ringPow β l.length) (natToRing x)) := by
      intro l x
      induction l with
      | nil =>
        show add (natToRing x) (mul β (evN β [])) = add zero (mul one (natToRing x))
        rw [evN_nil, mul_zero, add_zero, zero_add, one_mul]
      | cons a l ih =>
        show add (natToRing a) (mul β (evN β (l ++ [x]))) = add (add (natToRing a) (mul β (evN β l))) (mul (mul β (ringPow β l.length)) _)
        rw [ih, left_distrib, mul_assoc, add_assoc]
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, key, evN_range β f n]
    simp only [List.length_map, List.length_range]
    rfl

/-- `Σ_j γ^j v_j`. -/
def combine (γ : E) (v : List E) : E := UniPoly.evalCoeffs v γ

/-- **One claim from many.** Values that differ from the truth somewhere combine to the same at fewer than `v.length` points. -/
theorem combination_points (S : List E) (hS : S.Nodup) (v w : List E) (hlen : v.length = w.length) (hne : v ≠ w) :
    (S.filter fun γ => decide (combine γ v = combine γ w)).length ≤ v.length - 1 := by
  have hpos : 0 < v.length := by
    rcases v with _ | ⟨a, v⟩
    · exact absurd (List.length_eq_zero_iff.mp hlen.symm).symm hne
    · simp
  let R : UniPoly E := ⟨UniPoly.subCoeffs v w⟩
  have hR : R.coeffs.length ≤ v.length - 1 + 1 := by
    refine Nat.le_trans (UniPoly.subCoeffs_length_le _ _) ?_
    omega
  have hf : (S.filter fun γ => decide (combine γ v = combine γ w)) = S.filter fun γ => decide (R.eval γ = zero) := by
    apply List.filter_congr
    intro γ _
    show decide (UniPoly.evalCoeffs v γ = UniPoly.evalCoeffs w γ) = decide (UniPoly.evalCoeffs (UniPoly.subCoeffs v w) γ = zero)
    rw [UniPoly.evalCoeffs_sub]
    exact decide_eq_decide.mpr ⟨fun h => by rw [h, sub_self], fun h => LawfulCommRing.eq_of_sub_eq_zero h⟩
  rw [hf]
  apply Nat.le_of_not_lt
  intro hgt
  have hco := getD_eq_of_subCoeffs_zero _ _ (all_zero_of_roots_gt_deg _ R S hS hR hgt)
  apply hne
  apply List.ext_getElem hlen
  intro i h1 h2
  have h := hco i
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at h
end Cells

#assert_std_axioms cells_point cells_sumcheck combination_points

end Dsig.LastProof
