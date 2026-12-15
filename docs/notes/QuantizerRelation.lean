import Std

/- Run from dreggference/lean with lean ../../docs/notes/QuantizerRelation.lean. -/
namespace Absmax511

/-- Exact nearest integer to 511*z/m, rounding halves away from zero.
The zero row has an explicit convention. -/
def quantize (z m : Int) : Int :=
  if m = 0 then 0
  else if z < 0 then -((1022 * -z + m) / (2 * m))
  else (1022 * z + m) / (2 * m)

def cell (z m x : Int) : Prop :=
  let r := 1022 * z - 2 * (x * m)
  if m = 0 then x = 0
  else if z < 0 then -m < r ∧ r ≤ m
  else -m ≤ r ∧ r < m

theorem cell_iff (z m x : Int) (hm : 0 ≤ m) :
    cell z m x ↔ quantize z m = x := by
  unfold cell quantize
  by_cases h : m = 0
  · simp [h, eq_comm]
  have hd : 0 < 2 * m := by omega
  by_cases hz : z < 0
  · simp only [h, hz, ite_false, ite_true]
    rw [show ∀ a : Int, -a = x ↔ a = -x from by intros; omega,
        Int.ediv_eq_iff_of_pos hd, Int.neg_mul, Int.mul_left_comm x 2 m]
    omega
  · simp only [h, hz, ite_false]
    rw [Int.ediv_eq_iff_of_pos hd, Int.mul_left_comm x 2 m]
    omega

def isAbsmax {k : Nat} (z : Fin k → Int) (m : Int) : Prop :=
  (∀ i, -m ≤ z i ∧ z i ≤ m) ∧ ∃ i, z i = m ∨ z i = -m

theorem row_iff {k : Nat} (z x : Fin k → Int) (m : Int) (h : isAbsmax z m) :
    (∀ i, cell (z i) m (x i)) ↔ (fun i => quantize (z i) m) = x := by
  obtain ⟨j, _⟩ := h.2
  have hm : 0 ≤ m := by have := h.1 j; omega
  simp only [cell_iff _ _ _ hm, funext_iff]

/-- Common positive integer factors cancel in the exact data. -/
theorem cancel (z m c : Int) (hm : 0 ≤ m) (hc : 0 < c) :
    quantize (c * z) (c * m) = quantize z m := by
  by_cases h : m = 0
  · simp [quantize, h]
  have hp : 0 < c * m := Int.mul_pos hc (by omega)
  rw [← cell_iff _ _ _ (Int.le_of_lt hp)]
  have a := (cell_iff z m (quantize z m) hm).mpr rfl
  unfold cell at *
  have step (u v : Int) (a : u ≤ v) := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt hc)
  have strict (u v : Int) (a : u < v) := Int.mul_lt_mul_of_pos_left a hc
  by_cases hz : z < 0
  · simp only [h, hz, Int.ne_of_gt hp, Int.mul_neg_of_pos_of_neg hc hz, ite_false, ite_true] at a ⊢
    rw [Int.mul_left_comm 1022 c, Int.mul_left_comm (quantize z m) c,
        Int.mul_left_comm 2 c, ← Int.mul_sub, ← Int.mul_neg]
    exact ⟨strict _ _ a.1, step _ _ a.2⟩
  · have hn : ¬ c * z < 0 := Int.not_lt.mpr (Int.mul_nonneg (by omega) (by omega))
    simp only [h, hz, Int.ne_of_gt hp, hn, ite_false] at a ⊢
    rw [Int.mul_left_comm 1022 c, Int.mul_left_comm (quantize z m) c,
        Int.mul_left_comm 2 c, ← Int.mul_sub, ← Int.mul_neg]
    exact ⟨step _ _ a.1, strict _ _ a.2⟩

-- Executable checks of selected finite floating-point operations only.
-- For h=(6,2,0,...) and all-positive signs, every nonzero butterfly
-- output is a sum or difference, followed by additions of zero.
private def probe (inv : Float) : Float32 :=
  let a := (6 * inv).toFloat32
  let b := (2 * inv).toFloat32
  let m := (a + b) / 32
  let v := (a - b) / 32
  v * (511 / m)

#guard quantize 41 82 == 256 && quantize (-41) 82 == -256
#guard ((41 : Float32) * (511 / 82)).round == 255
#guard (probe 1).round == 256
#guard (probe (1 / (40 / 5120 + 0.000001 : Float).sqrt)).round == 255

end Absmax511
