-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.BeepFold

/-!
# The two possible extractor results at the fold

An extracted pair agrees on every column where the single witness agrees
with the fold. The end-point sum still has to match the public value.
When extraction instead keeps the single witness, count only distinct
challenge indices for the same seed and the same vector replies.
-/

namespace Dsig.Crypto.Beep.Fold

open Classical Dsig.Piop CommRingOps LawfulCommRing
set_option autoImplicit false
noncomputable section

variable {F Z : Type} [LawfulField F] {n k m : Nat}
  (P : Setup F Z n k m) (x : PairClaim P.C k)

/-- Recover the relaxed relation from the actual erasure decoder,
the distance of its input, and the two ends of the recovered polynomial. -/
theorem pairNear_of_extraction {D : Nat} (e : Reply F m × Nat) (r : Reply F m)
    (j : Nat) (c p q : Bundle P.C k)
    (out : ext P x [e] r j (.one c) = .pair p q)
    (near : (errors (fun i => Columns.fold (weights F) (point P j) (x.u i) (x.v i))
      (Columns.read c)).length ≤ D)
    (ends : add (quad (sum₀ x p q) (sum₁ x p q) (sum₂ x p q) zero)
      (quad (sum₀ x p q) (sum₁ x p q) (sum₂ x p q) one) = x.μ) :
    PairNear D x (p, q) := by
  have dec : ∃ a b : Bundle P.C k, ∀ i,
      Columns.fold (weights F) (point P j) (x.u i) (x.v i) = Columns.read c i →
        x.u i = Columns.read a i ∧ x.v i = Columns.read b i := by
    rw [ext] at out
    split at out
    · assumption
    · contradiction
  obtain ⟨a, b, eq, agree⟩ := ext_pair P x e r j c dec
  rw [out] at eq
  cases eq
  rw [sum_ends] at ends
  refine ⟨Nat.le_trans (errors_mono _ _ _ _ ?_) near, ends⟩
  exact fun i bad same => bad (pair_eq (agree i same).1 (agree i same).2)

/-- A list of more than D+1 distinct challenge positions at which the
decoder returns the single witness certifies a heavy seed. Each occurrence
must have a near codeword and match all m vector coordinates of one reply. -/
theorem heavy_of_extractions {D : Nat} (e : Reply F m × Nat) (r : Reply F m)
    (idx : List (Fin P.S.length)) (distinct : idx.Nodup) (many : D + 1 < idx.length)
    (seen : ∀ j ∈ idx, ∃ c : Bundle P.C k,
      ext P x [e] r j.val (.one c) = .one c ∧
      (errors (fun i => Columns.fold (weights F) (point P j.val) (x.u i) (x.v i))
        (Columns.read c)).length ≤ D ∧
      ∀ t : Fin m, forms P x (seed P e.2) (point P j.val) c (some t) =
        targets r (point P j.val) (some t)) :
    Heavy P D x (seed P e.2) := by
  refine ⟨r.b₁, r.b₂, Nat.lt_of_lt_of_le many ?_⟩
  refine index_count zero P.S (Pret₂ P D x (seed P e.2) r) (Nat.le_refl _) idx distinct ?_
  intro j hj
  obtain ⟨c, kept, near, checked⟩ := seen j hj
  refine ⟨c, ⟨near, ?_⟩, fun t => checked t⟩
  intro dec
  obtain ⟨a, b, out, _⟩ := ext_pair P x e r j.val c dec
  rw [kept] at out
  contradiction

/-- With two actual codewords the pair has radius zero and there are no
heavy seeds at any radius. Their own columns witness every agreement. -/
theorem exact_pair (p q : Bundle P.C k) (v₁ v₂ : Functional (Columns.code P.C k)) :
    let exactClaim : PairClaim P.C k :=
      ⟨add (v₁.app p) (v₂.app q), v₁, v₂, Columns.read p, Columns.read q⟩
    PairNear 0 exactClaim (p, q) ∧ ∀ D z, ¬ Heavy P D exactClaim z := by
  intro exactClaim
  refine ⟨⟨Nat.le_of_eq (errors_eq _ _ fun _ => rfl), rfl⟩, ?_⟩
  rintro D z ⟨a, b, many⟩
  have count : Columns.foldCount P.C P.S (weights F) D exactClaim.u exactClaim.v P.φ z a b = 0 :=
    List.countP_eq_zero.mpr fun _ _ hit => by
      obtain ⟨c, pret, _⟩ := of_decide_eq_true hit
      exact pret.2 ⟨p, q, fun _ _ => ⟨rfl, rfl⟩⟩
  rw [count] at many
  exact Nat.not_lt_zero _ many

/-- The actual honest fold succeeds at every challenge. A different
public value fails the verifier's check with those same messages. -/
#tooth exact_pair_rejects_changed_value :
    ∀ (p q : Bundle P.C k) (v₁ v₂ : Functional (Columns.code P.C k))
      (m₁ m₃ : Reply F m) (i j l : Nat),
    let y : PairClaim P.C k :=
      ⟨add (v₁.app p) (v₂.app q), v₁, v₂, Columns.read p, Columns.read q⟩
    let tr := [(m₁, i), (honest P y p q (seed P i), j), (m₃, l)]
    (reduction P).check y tr = true ∧
      Near 0 ((reduction P).out y tr)
        (combine _ ((weights F).left (point P j)) ((weights F).right (point P j)) p q) ∧
      ∀ μ, μ ≠ y.μ → (reduction P).check { y with μ := μ } tr = false := by
  intro p q v₁ v₂ m₁ m₃ i j l y tr
  have ok := complete P y p q (exact_pair P p q v₁ v₂).1 m₁ m₃ i j l
  refine ⟨ok.1, ok.2, ?_⟩
  intro μ ne
  show decide (add (quad (sum₀ y p q) (sum₁ y p q) (sum₂ y p q) zero)
    (quad (sum₀ y p q) (sum₁ y p q) (sum₂ y p q) one) = μ) = false
  rw [sum_ends]
  exact decide_eq_false (Ne.symm ne)

#assert_std_axioms pairNear_of_extraction heavy_of_extractions exact_pair exact_pair_rejects_changed_value

end
end Dsig.Crypto.Beep.Fold
