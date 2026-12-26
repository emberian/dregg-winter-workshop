-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.LiftWhirSound

/-!
# Independent samples for a BEEP zero evader

The sample space is the Cartesian power of a list. Its size is
`S.length ^ m` by `LiftWhir.length_tuples`. Repeated points in a tuple are allowed.
The count of successful tuples is exactly the m-th power of the one-point count.
-/

namespace Dsig.Crypto.Beep

open Classical Dsig.Piop CommRingOps Dsig.Crypto.LiftWhir

set_option autoImplicit false

theorem sample_length {F : Type} {S z : List F} {m : Nat} (hz : z ∈ tuples S m) :
    z.length = m := by
  induction m generalizing z with
  | zero => simp [tuples] at hz; simp [hz]
  | succ m ih =>
    simp only [tuples, List.mem_flatMap, List.mem_map] at hz
    obtain ⟨t, ht, a, _, rfl⟩ := hz
    rw [List.length_cons, ih ht]

theorem samples_count {F : Type} (S : List F) (m : Nat) (P : F → Prop) [DecidablePred P] :
    (tuples S m).countP (fun z => decide (∀ x ∈ z, P x)) =
      (S.countP (fun x => decide (P x))) ^ m := by
  induction m with
  | zero => simp [tuples]
  | succ m ih =>
    rw [countP_tuples_succ, Nat.pow_succ, ← ih, ← sum_map_ite]
    congr 1
    apply List.map_congr_left
    intro t _
    by_cases ht : ∀ x ∈ t, P x
    · simp only [List.forall_mem_cons, show (∀ x ∈ t, P x) = True from eq_true ht, and_true, decide_true, ↓reduceIte]
    · simp [ht]

theorem samples_bound {F : Type} (S : List F) (m : Nat) (P : F → Prop) [DecidablePred P] {D : Nat}
    (h : S.countP (fun x => decide (P x)) ≤ D) :
    (tuples S m).countP (fun z => decide (∀ x ∈ z, P x)) ≤ D ^ m := by
  rw [samples_count]
  exact Nat.pow_le_pow_left h _

/-- Univariate evaluation, BEEP Lemma 2.5. The tuple vanishes only if
every draw is a root of the same fixed nonzero polynomial. -/
theorem polynomial_samples {F : Type} [LawfulIntegralDomain F] [DecidableEq F]
    (S : List F) (hS : S.Nodup) (m D : Nat) (p : UniPoly F)
    (hlen : p.coeffs.length ≤ D + 1) (hnz : ∃ c ∈ p.coeffs, c ≠ zero) :
    (tuples S m).countP (fun z => decide (∀ x ∈ z, p.eval x = zero)) ≤ D ^ m := by
  apply samples_bound S m (fun x => p.eval x = zero)
  rw [List.countP_eq_length_filter]
  exact schwartzZippel_roots_le_deg D p S hS hlen hnz

/-- Choosing the replies separately for each sample recovers the event
that *some* reply passes a given threshold. This also works when the
space of replies is infinite. -/
theorem adaptive_replies {Z B : Type} [Nonempty B] (bad : Z → B → B → Prop) :
    ∃ b₁ b₂ : Z → B, ∀ z, (∃ x y, bad z x y) ↔ bad z (b₁ z) (b₂ z) := by
  have h : ∀ z, ∃ p : B × B, (∃ x y, bad z x y) ↔ bad z p.1 p.2 := by
    intro z
    by_cases hz : ∃ x y, bad z x y
    · obtain ⟨x, y, hxy⟩ := hz
      exact ⟨(x,y), fun _ => hxy, fun hy => ⟨x,y,hy⟩⟩
    · exact ⟨Classical.ofNonempty, fun h => False.elim (hz h), fun h => ⟨_,_,h⟩⟩
  exact ⟨fun z => (h z).choose.1, fun z => (h z).choose.2, fun z => (h z).choose_spec⟩

#assert_std_axioms samples_count samples_bound polynomial_samples adaptive_replies

end Dsig.Crypto.Beep
