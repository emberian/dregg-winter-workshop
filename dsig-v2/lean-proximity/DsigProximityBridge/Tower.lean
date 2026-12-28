-- SPDX-License-Identifier: AGPL-3.0-or-later
import DsigProximity.QuerySoundness
import Dsig.Tactics.StdAxioms

/-!
# A witness for the tower used in the custody query model

At these dimensions there is room to pick each new direction outside the
differences of all previous binary sums. This only constructs a domain of
the right size. Identifying a specific verifier domain is a separate question.
-/

namespace DsigProximityBridge

open DsigProximity

private def paired {d : ℕ} (i : Fin (2 ^ d)) (b : Bool) : Fin (2 ^ (d + 1)) :=
  ⟨2 * i.val + b.toNat, by cases b <;> (simp [Nat.pow_succ]; omega)⟩

private theorem unpair {d : ℕ} (r : Fin (2 ^ (d + 1))) :
    ∃ (i : Fin (2 ^ d)) (b : Bool), r = paired i b := by
  have h : r.val < 2 ^ d * 2 := lt_of_lt_of_eq r.isLt (Nat.pow_succ 2 d)
  refine ⟨⟨r.val / 2, by omega⟩, ?_⟩
  by_cases he : r.val % 2 = 0
  · exact ⟨false, Fin.ext (show r.val = 2 * (r.val / 2) + 0 by omega)⟩
  · exact ⟨true, Fin.ext (show r.val = 2 * (r.val / 2) + 1 by omega)⟩

variable {K : Type} [Field K] [Fintype K]

/-- Prepend a fresh direction and divide all coordinates by it to normalize the basis. -/
private theorem extend {d : ℕ} {v : Fin d → K} (hv : F2Independent v)
    (room : 2 ^ d * 2 ^ d < Fintype.card K) :
    ∃ w : Fin (d + 1) → K, F2Independent w ∧ w 0 = 1 := by
  classical
  let diff := fun ij : Fin (2 ^ d) × Fin (2 ^ d) => f2Sum v ij.1 - f2Sum v ij.2
  have hlt : (Finset.univ.image diff).card < (Finset.univ : Finset K).card := by
    refine lt_of_le_of_lt Finset.card_image_le ?_
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using room
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have fresh : ∀ i j, f2Sum v i - f2Sum v j ≠ x := fun i j h =>
    hx (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, h⟩)
  have nx : x ≠ 0 := by
    let i : Fin (2 ^ d) := ⟨0, Nat.two_pow_pos d⟩
    exact fun h => fresh i i ((sub_self _).trans h.symm)
  let w : Fin (d + 1) → K := Fin.cons 1 (fun i => v i / x)
  have scale (i : Fin (2 ^ d)) (b : Bool) :
      f2Sum w (paired i b) * x = (if b then x else 0) + f2Sum v i := by
    unfold paired
    rw [f2Sum_pair, add_mul]
    congr 1
    · cases b <;> simp [w]
    · unfold f2Sum
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : i.val.testBit k.val <;> simp [h, w, nx]
  refine ⟨w, ?_, rfl⟩
  intro r t e
  obtain ⟨i, b, rfl⟩ := unpair r
  obtain ⟨j, c, rfl⟩ := unpair t
  have h := congrArg (· * x) e
  rw [scale, scale] at h
  cases b <;> cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h
  · rw [hv h]
  · exact False.elim (fresh i j (sub_eq_iff_eq_add.mpr h))
  · exact False.elim (fresh j i (sub_eq_iff_eq_add.mpr h.symm))
  · rw [hv (add_left_cancel h)]

private theorem independent (d : ℕ) (room : 2 ^ d * 2 ^ d < Fintype.card K) :
    ∃ v : Fin (d + 1) → K, F2Independent v ∧ v 0 = 1 := by
  induction d with
  | zero =>
    have h : F2Independent (fun _ : Fin 0 => (0 : K)) := by
      intro i j _
      exact @Subsingleton.elim (Fin 1) _ i j
    exact extend h room
  | succ d ih =>
    have smaller : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨v, hv, _⟩ := ih (lt_of_le_of_lt (Nat.mul_le_mul smaller smaller) room)
    exact extend hv room

/-- Existence for the custody dimensions, over any field of the stated size. -/
theorem custody_tower_exists [CharP K 2] (h : Fintype.card K = 2 ^ 192) :
    ∃ T : HalvingTower K 16384 14, T.Consistent := by
  obtain ⟨v, hv, hv0⟩ := independent (K := K) 27 (by rw [h]; decide +kernel)
  obtain ⟨T, hT, _⟩ := cosetHalvingTower 14 13 0 v hv hv0
  exact ⟨T, hT⟩

#assert_std_axioms custody_tower_exists

end DsigProximityBridge
