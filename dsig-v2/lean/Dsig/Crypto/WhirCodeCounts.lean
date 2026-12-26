-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.WhirShippedSound
import Dsig.Crypto.WhirProxInstance

/-! # Concrete code counts for the WHIR calculator

Interpret its list size as the maximum number of coefficient tuples
inside the relative radius, and its line error as the maximum number
of bad challenges divided by the extension field size. Both maxima
range over the verifier's own powers-of-a-generator codes. No bounds
on either maximum are built into the interpretation. -/

namespace Dsig.Crypto.Whir.CodeCounts

open Dsig.Piop CommRingOps Dsig.ConcreteSecurity Dsig.ConcreteSecurity.Whir
open Dsig.Crypto.LiftWhir (tuples length_tuples)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F : Type} [LawfulField F] [DecidableEq F]

open Classical in
noncomputable def peak (cap : Nat) (p : Nat → Prop) : Nat :=
  (0 :: (List.range (cap + 1)).filter (fun i => decide (p i))).max (by simp)

theorem le_peak {cap n : Nat} {p : Nat → Prop} (le : n ≤ cap) (h : p n) : n ≤ peak cap p := by
  classical
  unfold peak
  exact List.le_max_of_mem (List.mem_cons_of_mem _ (List.mem_filter.2
    ⟨List.mem_range.2 (by omega), decide_eq_true h⟩))

def closeWords (S : List F) (w : F) (n D : Nat) (theta : Frac) (f : Nat → F) :=
  (tuples S D).filter fun u => theta.num * n ≤ agree w n f u * theta.den

noncomputable def listSize (S : List F) (d : Nat) (rho theta : Frac) : Nat :=
  peak ((S.length + 1) ^ (rho.num * 2^d)) fun k =>
    ∃ (w : F) (D : Nat) (f : Nat → F), IsGen w d ∧ D * rho.den ≤ rho.num * 2^d ∧
      (closeWords S w (2^d) D theta f).length = k

/-- Least integer agreement meeting the calculator's fractional threshold. -/
def threshold (theta : Frac) (n : Nat) := ceilDiv (theta.num * n) theta.den

open Classical in
noncomputable def exceptions (S : List F) (d D : Nat) (theta : Frac) : Nat :=
  peak S.length fun k =>
    ∃ (w : F) (g₀ g₁ : Nat → F), IsGen w d ∧
      S.countP (fun z => decide (¬ LineMut w (2^d) D (threshold theta (2^d)) g₀ g₁ z)) = k

noncomputable def model (S : List F) (U : Unmodelled) : Unmodelled :=
  { U with list := listSize S, mca := fun d D theta => overE (exceptions S d D theta) }

theorem code_list {S : List F} (full : ∀ a, a ∈ S) {w : F} {d D A L : Nat}
    (gen : IsGen w d) {rho theta : Frac}
    (dim : D * rho.den ≤ rho.num * 2^d) (ag : theta.num * 2^d ≤ A * theta.den)
    (bound : listSize S d rho theta ≤ L) : ListBound w (2^d) D A L := by
  intro f
  refine ⟨closeWords S w (2^d) D theta f, Nat.le_trans ?_ bound, ?_⟩
  · apply le_peak _ ⟨w, D, f, gen, dim, rfl⟩
    have le := Nat.le_trans (Nat.le_mul_of_pos_right D rho.pos) dim
    unfold closeWords
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    rw [length_tuples]
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
      (Nat.pow_le_pow_right (by omega) le)
  · intro u hu ha
    apply List.mem_filter.2
    exact ⟨hu ▸ Instance.mem_tuples S u (fun a _ => full a),
      decide_eq_true (Nat.le_trans ag (Nat.mul_le_mul_right _ ha))⟩

theorem meets_ceil {theta : Frac} {n A : Nat} (h : theta.num * n ≤ A * theta.den) :
    threshold theta n ≤ A := by
  unfold threshold ceilDiv
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul theta.pos).2
  rw [Nat.succ_mul]
  have := theta.pos
  omega

theorem code_line {S : List F} {w : F} {d D A : Nat} {theta err : Frac}
    (gen : IsGen w d) (ag : theta.num * 2^d ≤ A * theta.den)
    (bound : overE (exceptions S d D theta) ≤ err) :
    LineMcaBound S w (2^d) D A (err.num * fieldE / err.den) := by
  classical
  intro g₀ g₁
  have le := (Frac.le_def _ _).1 bound
  refine Nat.le_trans ?_ ((Nat.le_div_iff_mul_le err.pos).2
    (show exceptions S d D theta * err.den ≤ err.num * fieldE from le))
  let a := threshold theta (2^d)
  have cut : a ≤ A := meets_ceil ag
  have count : S.countP (fun z => decide (¬ LineMut w (2^d) D a g₀ g₁ z)) ≤
      exceptions S d D theta := le_peak List.countP_le_length ⟨w, g₀, g₁, gen, rfl⟩
  refine Nat.le_trans (List.countP_mono_left ?_) count
  intro z _ hz
  apply decide_eq_true
  intro ok
  exact of_decide_eq_true hz fun u hu h => ok u hu (Nat.le_trans cut h)

theorem scaled_agreement (theta : Frac) (d k : Nat) :
    theta.num * 2 ^ (d+k) ≤ agreeOf theta (2^d) * 2^k * theta.den := by
  have one : theta.num * 2^d < (theta.num * 2^d / theta.den + 1) * theta.den :=
    (Nat.div_lt_iff_lt_mul theta.pos).1 (Nat.lt_succ_self _)
  rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_right_comm (agreeOf _ _) _ _]
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt one)

/-- Project the diagonal of a pair list to one component. -/
theorem diagonal {w : F} {n D A L : Nat} (h : PairListBound w n D A L) :
    ListBound w n D A L := by
  intro f
  obtain ⟨J, le, mem⟩ := h f f
  refine ⟨J.map Prod.fst, by simpa using le, fun u hu ha => List.mem_map.2 ⟨(u,u), ?_, rfl⟩⟩
  exact mem u u hu hu (by simpa [agree, agree2] using ha)

/-- Repeatedly lift to the two halves of the preceding code. At the
last step keep both components, as required for the mask. -/
theorem folded_pair {w : F} {d D A L : Nat} (h2 : (add one one : F) ≠ zero)
    (k : Nat) (gen : IsGen w (d + (k + 1)))
    (h : ListBound w (2 ^ (d + (k + 1))) (D * 2^(k+1)) (A * 2^(k+1)) L) :
    PairListBound (ringPow w (2^(k+1))) (2^d) D A (L + 1) := by
  induction k generalizing w with
  | zero =>
    rw [show 2 ^ (0 + 1) = 1 + 1 by decide, ringPow_add]
    simp only [ringPow, LawfulCommRing.mul_one]
    rw [Nat.mul_comm D, Nat.mul_comm A] at h
    intro g₀ g₁
    obtain ⟨J, le, mem⟩ := pairList_of_list gen h2 D A L h g₀ g₁
    exact ⟨J, by omega, mem⟩
  | succ k ih =>
    have gen' : IsGen (mul w w) (d + (k+1)) := by
      exact isGen_sq (d := d + k) gen
    rw [← ringPow_sq_pow]
    apply ih gen'
    apply diagonal
    apply pairList_of_list gen h2
    rw [show 2 ^ (k+1+1) = 2 * 2 ^ (k+1) by rw [Nat.pow_succ'], ← Nat.mul_assoc D, ← Nat.mul_assoc A,
      Nat.mul_comm D, Nat.mul_comm A, Nat.mul_assoc 2 D, Nat.mul_assoc 2 A] at h
    exact h

#assert_std_axioms code_list code_line folded_pair
end Dsig.Crypto.Whir.CodeCounts
