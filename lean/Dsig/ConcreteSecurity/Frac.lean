/-!
# Exact nonnegative fractions

`Frac` is a numerator and a positive denominator, both `Nat`, compared by cross-multiplication.
Fractions are not normalised and `=` on `Frac` is structural; every statement of the
concrete-security development is an order statement `a ≤ b`, which unfolds to the `Nat`
inequality `a.num * b.den ≤ b.num * a.den` and is decided by the kernel's `Nat` arithmetic.
-/

namespace Dsig.ConcreteSecurity

structure Frac where
  num : Nat
  den : Nat
  pos : 0 < den := by decide

namespace Frac

instance : OfNat Frac n := ⟨⟨n, 1, Nat.one_pos⟩⟩
instance : Coe Nat Frac := ⟨fun n => ⟨n, 1, Nat.one_pos⟩⟩

/-- `n / d` with `d + 1` in the denominator position made explicit by the proof. -/
def mk' (n d : Nat) (h : 0 < d) : Frac := ⟨n, d, h⟩

instance : Add Frac := ⟨fun a b => ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.pos b.pos⟩⟩
instance : Mul Frac := ⟨fun a b => ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.pos b.pos⟩⟩
instance : HPow Frac Nat Frac := ⟨fun a k => ⟨a.num ^ k, a.den ^ k, Nat.pow_pos a.pos⟩⟩

/-- `a / (d + 1)`: division by a positive natural number. -/
def divNat (a : Frac) (d : Nat) (h : 0 < d := by decide) : Frac := ⟨a.num, a.den * d, Nat.mul_pos a.pos h⟩

/-- `2^(-k)`. -/
def twoNeg (k : Nat) : Frac := ⟨1, 2 ^ k, Nat.pow_pos (by decide)⟩

instance : LE Frac := ⟨fun a b => a.num * b.den ≤ b.num * a.den⟩
instance : LT Frac := ⟨fun a b => a.num * b.den < b.num * a.den⟩

theorem le_def (a b : Frac) : a ≤ b ↔ a.num * b.den ≤ b.num * a.den := Iff.rfl
theorem lt_def (a b : Frac) : a < b ↔ a.num * b.den < b.num * a.den := Iff.rfl

instance (a b : Frac) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance (a b : Frac) : Decidable (a < b) := inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

theorem le_refl (a : Frac) : a ≤ a := Nat.le_refl _

theorem le_trans {a b c : Frac} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  rw [le_def] at *
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den := Nat.mul_le_mul_right _ hab
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den := Nat.mul_le_mul_right _ hbc
  have h3 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    calc a.num * c.den * b.den = a.num * b.den * c.den := by ac_rfl
      _ ≤ b.num * a.den * c.den := h1
      _ = b.num * c.den * a.den := by ac_rfl
      _ ≤ c.num * b.den * a.den := h2
      _ = c.num * a.den * b.den := by ac_rfl
  exact Nat.le_of_mul_le_mul_right h3 b.pos

theorem not_le_of_lt {a b : Frac} (h : b < a) : ¬ a ≤ b := by
  rw [lt_def] at h; rw [le_def]; omega

theorem add_le_add {a b c d : Frac} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  rw [le_def] at *
  show (a.num * c.den + c.num * a.den) * (b.den * d.den) ≤ (b.num * d.den + d.num * b.den) * (a.den * c.den)
  have h1 : a.num * b.den * (c.den * d.den) ≤ b.num * a.den * (c.den * d.den) := Nat.mul_le_mul_right _ hab
  have h2 : c.num * d.den * (a.den * b.den) ≤ d.num * c.den * (a.den * b.den) := Nat.mul_le_mul_right _ hcd
  calc (a.num * c.den + c.num * a.den) * (b.den * d.den)
      = a.num * b.den * (c.den * d.den) + c.num * d.den * (a.den * b.den) := by
        rw [Nat.add_mul]; congr 1 <;> ac_rfl
    _ ≤ b.num * a.den * (c.den * d.den) + d.num * c.den * (a.den * b.den) := Nat.add_le_add h1 h2
    _ = (b.num * d.den + d.num * b.den) * (a.den * c.den) := by
        rw [Nat.add_mul]; congr 1 <;> ac_rfl

theorem zero_le (a : Frac) : (0 : Frac) ≤ a := by
  rw [le_def]; show 0 * a.den ≤ a.num * 1; omega

/-- `n / d`, or the trivial probability bound `1` when `d = 0`. -/
def ofDiv (n d : Nat) : Frac := if h : 0 < d then ⟨n, d, h⟩ else ⟨1, 1, Nat.one_pos⟩

/-- The larger of two fractions. -/
def max (a b : Frac) : Frac := if a ≤ b then b else a

/-- The statement `a ≤ 2^(-k)` as the `Nat` inequality `a.num * 2^k ≤ a.den`. -/
theorem le_twoNeg_iff (a : Frac) (k : Nat) : a ≤ twoNeg k ↔ a.num * 2 ^ k ≤ a.den := by
  rw [le_def]; simp [twoNeg]

end Frac

end Dsig.ConcreteSecurity
