module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic

/-!
# A geometric strip as a scaled multilinear evaluation

The coefficient of row j is a^j. In characteristic two, every a other than
one gives a single point for all rows. Coordinates are ordered from the
least significant bit upward, as in `Dsig.Spine.Tiling.eqAt`. This proves an
identity for linear forms. It gives neither a protocol for authenticating
the evaluation nor an agreement or soundness bound.
-/

@[expose] public section

open Finset

namespace DsigProximity.GeometricStrip

variable {F : Type*} [Field F]

/-- The low-bit-first recursion from `Dsig.Spine.Tiling.eqAt`, over a Mathlib field. -/
def eqAt : List F → ℕ → F
  | [], j => if j = 0 then 1 else 0
  | u :: us, j => (if j % 2 = 1 then u else 1 - u) * eqAt us (j / 2)

def coord (a : F) : F := a / (1 + a)

def point : ℕ → F → List F
  | 0, _ => []
  | m + 1, a => coord a :: point m (a ^ 2)

def scale (m : ℕ) (a : F) : F := ∏ i ∈ range m, (1 + a ^ (2 ^ i))

@[simp] theorem point_length (m : ℕ) (a : F) : (point m a).length = m := by
  induction m generalizing a <;> simp_all [point]

theorem point_get (a : F) {m i : ℕ} (hi : i < m) :
    (point m a)[i]? = some (coord (a ^ (2 ^ i))) := by
  induction m generalizing i a with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero => simp [point]
    | succ i =>
      rw [point, List.getElem?_cons_succ, ih (a ^ 2) (by omega), pow_succ' 2 i, pow_mul]

theorem scale_succ (m : ℕ) (a : F) : scale (m + 1) a = (1 + a) * scale m (a ^ 2) := by
  rw [scale, prod_range_succ', mul_comm, scale]
  simp only [pow_succ' 2, pow_mul, pow_zero, pow_one]

variable [CharP F 2] {a : F}

/-- After the first division each successive coordinate needs only a square. -/
theorem coord_sq (a : F) : coord (a ^ 2) = coord a ^ 2 := by
  rw [coord, coord, div_pow, CharTwo.add_sq, one_pow]

/-- All coordinates lie on the same Frobenius orbit. -/
theorem point_frobenius (a : F) {m i : ℕ} (hi : i < m) :
    (point m a)[i]? = some ((coord a) ^ (2 ^ i)) := by
  rw [point_get a hi]
  have h (j : ℕ) : coord (a ^ (2 ^ j)) = coord a ^ (2 ^ j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, coord_sq, ih, pow_mul]
  rw [h]

private theorem denom_ne (ha : a ≠ 1) : 1 + a ≠ 0 := by
  intro h
  exact ha (add_left_cancel (h.trans (CharTwo.add_self_eq_zero (1 : F)).symm))

private theorem square_ne (ha : a ≠ 1) : a ^ 2 ≠ 1 := by
  simpa only [ne_eq, sq_eq_one_iff, CharTwo.neg_eq, or_self] using ha

theorem scale_ne_zero (m : ℕ) (ha : a ≠ 1) : scale m a ≠ 0 := by
  induction m generalizing a with
  | zero => simp [scale]
  | succ m ih =>
    rw [scale_succ]
    exact mul_ne_zero (denom_ne ha) (ih (square_ne ha))

theorem scale_closed (m : ℕ) (a : F) : scale m a = (1 + a) ^ (2 ^ m - 1 : ℕ) := by
  induction m generalizing a with
  | zero => simp [scale]
  | succ m ih =>
    have hp : 0 < 2 ^ m := Nat.pow_pos (by decide)
    have ex : 2 ^ (m + 1) - 1 = 1 + 2 * (2 ^ m - 1) := by rw [pow_succ]; omega
    rw [scale_succ, ih, ex, pow_add, pow_one, pow_mul, CharTwo.add_sq, one_pow]

private theorem low_weight (ha : a ≠ 1) (j : ℕ) :
    (1 + a) * (if j % 2 = 1 then coord a else 1 - coord a) = a ^ (j % 2) := by
  by_cases hj : j % 2 = 1
  · rw [ite_eq_left hj, coord, mul_div_cancel₀ _ (denom_ne ha), hj, pow_one]
  · rw [ite_eq_right hj, coord, mul_sub, mul_one, mul_div_cancel₀ _ (denom_ne ha),
      add_sub_cancel_right, show j % 2 = 0 by omega, pow_zero]

/-- A geometric coefficient is exactly the scaled equality weight. -/
theorem weight (ha : a ≠ 1) {m j : ℕ} (hj : j < 2 ^ m) :
    a ^ j = scale m a * eqAt (point m a) j := by
  induction m generalizing a j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [this, scale, point, eqAt]
  | succ m ih =>
    rw [pow_succ] at hj
    have half : j / 2 < 2 ^ m := by omega
    rw [scale_succ, point, eqAt, mul_mul_mul_comm, low_weight ha,
        ← ih (square_ne ha) half, ← pow_mul, ← pow_add, Nat.mod_add_div]

/-- A short strip corresponds to a table with a zero tail. The right-hand
sum is the multilinear evaluation of that table, scaled by a public unit. -/
theorem strip (ha : a ≠ 1) {m n : ℕ} (hn : n ≤ 2 ^ m) (row : ℕ → F) :
    (∑ j ∈ range n, a ^ j * row j) =
      scale m a * ∑ j ∈ range n, eqAt (point m a) j * row j := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [weight ha (lt_of_lt_of_le (mem_range.mp hj) hn), mul_assoc]


/-- Boolean-table multilinear extension in the equality basis. -/
def mle (z : List F) (row : ℕ → F) : F :=
  ∑ j ∈ range (2 ^ z.length), eqAt z j * row j

/-- One full multilinear opening at the geometric point suffices when the
committed table is the actual zero extension of the live rows. -/
theorem strip_mle (ha : a ≠ 1) {m n : ℕ} (hn : n ≤ 2 ^ m) (row : ℕ → F) :
    (∑ j ∈ range n, a ^ j * row j) =
      scale m a * mle (point m a) (fun j => if j < n then row j else 0) := by
  rw [strip ha hn, mle, point_length]
  congr 1
  refine Eq.trans ?_ (Finset.sum_subset (range_mono hn) ?_)
  · apply Finset.sum_congr rfl
    intro j hj
    rw [ite_eq_left (mem_range.mp hj)]
  · intro j _ hj
    rw [ite_eq_right (mt mem_range.mpr hj), mul_zero]

/-- For a = 1 even the first two geometric coefficients cannot both be
realized by a single scaled equality point. A one-row strip is exempt. -/
theorem one_impossible (z : List F) (D : F) :
    ¬ (D * eqAt z 0 = 1 ∧ D * eqAt z 1 = 1) := by
  rintro ⟨h₀, h₁⟩
  cases z with
  | nil => simp [eqAt] at h₁
  | cons u us =>
    have hsum : eqAt (u :: us) 0 + eqAt (u :: us) 1 = eqAt us 0 := by
      simp [eqAt, ← add_mul]
    have hzero : D * eqAt us 0 = 0 := by
      rw [← hsum, mul_add, h₀, h₁, CharTwo.add_self_eq_zero]
    have low : D * (u * eqAt us 0) = 1 := by simpa [eqAt] using h₁
    rw [mul_left_comm, hzero, mul_zero] at low
    exact zero_ne_one low

end DsigProximity.GeometricStrip
