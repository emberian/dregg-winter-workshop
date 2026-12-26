import Dsig.Crypto.BeepJohnson
import Dsig.Tactics.StdAxioms

/-!
# From finite incidence sets to the opening's list bound

The core counting argument is shared with BEEP. Give a candidate a private
symbol outside its incidence set. Then the places where two distinct
candidates agree are exactly their intersection. The reference word is
the common symbol everywhere. This also works for an infinite candidate
type, so no enumeration of packed tables is needed.
-/

namespace Dsig.Spine.OpeningJohnson

open Classical Dsig.ConcreteSecurity.BinPcsAffine

set_option autoImplicit false

/-- CWYZ26 Lemma 3.2 with the exact floor used by the parameter calculator.
The result covers the whole family, even when represented by an arbitrary type. -/
theorem setSystem {X : Type} {n a b L : Nat} (sets : X → Nat → Bool)
    (large : ∀ x, a ≤ (List.range n).countP (sets x))
    (pair : ∀ x y, x ≠ y →
      (List.range n).countP (fun i => sets x i && sets y i) ≤ b)
    (bound : johnsonList n a b = some L) :
    ∃ xs : List X, xs.length ≤ L ∧ ∀ x, x ∈ xs := by
  by_cases ha : a ≤ n
  · let read := fun x i => if sets x i then none else some x
    obtain ⟨xs, hl, hc⟩ := Dsig.Crypto.Beep.johnsonCover (List.range n) read
      (fun _ => none) (r := n - a) (b := b) (L := L) List.nodup_range
      (fun x y ne => by
        refine Nat.le_trans (List.countP_mono_left ?_) (pair x y ne)
        intro i _ h
        simp only [decide_eq_true_eq] at h
        cases hx : sets x i <;> cases hy : sets y i <;> simp [read, hx, hy, ne] at h ⊢)
      (by rw [List.length_range, Nat.sub_sub_self ha]; exact bound)
    refine ⟨xs, hl, fun x => hc x ?_⟩
    have h := List.length_eq_countP_add_countP (sets x) (l := List.range n)
    rw [List.length_range] at h
    have hx := large x
    refine Nat.le_trans (List.countP_mono_left (q := fun i => decide (¬ sets x i = true)) ?_) (by omega)
    intro i _ hi
    cases he : sets x i <;> simp [read, he] at hi ⊢
  · exact ⟨[], Nat.zero_le _, fun x =>
      False.elim (ha (Nat.le_trans (large x) (by simpa using
        (List.countP_le_length (p := sets x) (l := List.range n)))))⟩

/-- Each matching fiber contributes all its positions to the point count. -/
theorem countFibers (width : Nat) (P : Nat → Bool) (n : Nat) :
    (List.range n).countP (fun q =>
      (List.range width).all fun j => P (q * width + j)) * width ≤
      (List.range (n * width)).countP P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, Nat.add_mul, Nat.succ_mul, List.range_add,
      List.countP_append]
    refine Nat.add_le_add ih ?_
    by_cases h : ((List.range width).all fun j => P (n * width + j)) = true
    · have hall : ∀ i ∈ (List.range width).map (fun j => n * width + j), P i = true := by
        intro i hi
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
        exact List.all_eq_true.mp h j hj
      rw [List.countP_eq_length.mpr hall]
      simp [h]
    · simp [h]

#assert_std_axioms setSystem countFibers
end Dsig.Spine.OpeningJohnson
