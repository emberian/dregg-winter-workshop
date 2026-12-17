import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# `DsigReal.Complete` — complete projective addition on a short Weierstrass curve with no 2-torsion

A projective addition law `f` and doubling `g` on triples `(X : Y : Z)` over a field `F`
(`Pt F`) are *complete* on a curve `W : y² = x³ + a x + b` when, for any representatives of two
points of `W`, `f` returns a representative of their sum, never `(0 : 0 : 0)`, and `g` one of the
double. `Rep W A P` says the triple `A` represents `P`: `A = c • (x : y : 1)` for `P = (x, y)`, or
`A = c • (0 : 1 : 0)` for `P = 0`, with `c ≠ 0`.

`Law a b f g` lists the polynomial identities a concrete law has to satisfy on affine
representatives: homogeneity of degree `(2, 2)` and `4`, the values at the identity, and, for
`P ≠ ±Q`, `P = Q` and `P = -Q`, the output in terms of Mathlib's chord-and-tangent coordinates
(`addX`, `addY`), with the `Z` (or `Y`) coordinate expressed through the `y`-coordinate of
`P - Q` (or of `2 P`). Those identities hold over any field and are checked once per formula
family (`DsigReal.CompleteA0` for `a = 0`, `DsigReal.CompleteM3` for `a = -3`).

`rep_add` and `rep_dbl` are Renes–Costello–Batina 2016, Theorem 1, for such a law: if
`x³ + a x + b` has no root in `F` (no point of order two) and `2 ≠ 0`, then
`Rep W A P → Rep W B Q → Rep W (f A B) (P + Q)` and `Rep W A P → Rep W (g A) (P + P)`. The scalar
`c` of the output is nonzero because a vanishing output coordinate would make the `y`-coordinate of
`P - Q` (or of `2 P`) zero, and a point of the curve with `y = 0` is a root of the cubic.
-/

namespace DsigReal.Complete

open WeierstrassCurve WeierstrassCurve.Affine

set_option autoImplicit false

/-- A projective triple `(X : Y : Z)`. -/
@[ext] structure Pt (F : Type*) where
  X : F
  Y : F
  Z : F

section Triples

variable {F : Type*} [Field F]

instance : SMul F (Pt F) := ⟨fun c P => ⟨c * P.X, c * P.Y, c * P.Z⟩⟩

@[simp] theorem smul_X (c : F) (P : Pt F) : (c • P).X = c * P.X := rfl
@[simp] theorem smul_Y (c : F) (P : Pt F) : (c • P).Y = c * P.Y := rfl
@[simp] theorem smul_Z (c : F) (P : Pt F) : (c • P).Z = c * P.Z := rfl

theorem smul_smul' (c d : F) (P : Pt F) : c • d • P = (c * d) • P := by
  ext <;> simp [mul_assoc]

/-- The identity `(0 : 1 : 0)`. -/
def O : Pt F := ⟨0, 1, 0⟩

/-- The affine point `(x : y : 1)`. -/
def aff (x y : F) : Pt F := ⟨x, y, 1⟩

/-- **The identities a complete law satisfies** on `y² = x³ + a x + b`, over any field. `ne_*`:
`P ≠ ±Q` with `x₁ ≠ x₂`, chord slope `ℓ`; `ne_Z` writes `Z` through the slope `m` of the chord
from `P` to `-Q`. `db_*`: `P = Q`, tangent slope `ℓ`. `op_*`: `Q = -P`, with `Y` written through
the `y`-coordinate of `2 P`. -/
structure Law (a b : F) (f : Pt F → Pt F → Pt F) (g : Pt F → Pt F) : Prop where
  add_smul : ∀ (c d : F) (A B : Pt F), f (c • A) (d • B) = (c ^ 2 * d ^ 2) • f A B
  dbl_smul : ∀ (c : F) (A : Pt F), g (c • A) = c ^ 4 • g A
  oo : f O O = O
  oa : ∀ x y : F, f O (aff x y) = y • aff x y
  ao : ∀ x y : F, f (aff x y) O = y • aff x y
  ne_X : ∀ x1 y1 x2 y2 l : F, y1 ^ 2 = x1 ^ 3 + a * x1 + b → y2 ^ 2 = x2 ^ 3 + a * x2 + b →
    x1 ≠ x2 → l * (x1 - x2) = y1 - y2 →
    (f (aff x1 y1) (aff x2 y2)).X = (f (aff x1 y1) (aff x2 y2)).Z * (l ^ 2 - x1 - x2)
  ne_Y : ∀ x1 y1 x2 y2 l : F, y1 ^ 2 = x1 ^ 3 + a * x1 + b → y2 ^ 2 = x2 ^ 3 + a * x2 + b →
    x1 ≠ x2 → l * (x1 - x2) = y1 - y2 →
    (f (aff x1 y1) (aff x2 y2)).Y =
      (f (aff x1 y1) (aff x2 y2)).Z * -(l * (l ^ 2 - x1 - x2 - x1) + y1)
  ne_Z : ∀ x1 y1 x2 y2 m : F, y1 ^ 2 = x1 ^ 3 + a * x1 + b → y2 ^ 2 = x2 ^ 3 + a * x2 + b →
    m * (x1 - x2) = y1 + y2 →
    (f (aff x1 y1) (aff x2 y2)).Z = (x1 - x2) ^ 3 * (m * (m ^ 2 - x1 - x2 - x1) + y1)
  db_X : ∀ x y l : F, y ^ 2 = x ^ 3 + a * x + b → 2 * y ≠ 0 → l * (2 * y) = 3 * x ^ 2 + a →
    (f (aff x y) (aff x y)).X = (f (aff x y) (aff x y)).Z * (l ^ 2 - x - x)
  db_Y : ∀ x y l : F, y ^ 2 = x ^ 3 + a * x + b → 2 * y ≠ 0 → l * (2 * y) = 3 * x ^ 2 + a →
    (f (aff x y) (aff x y)).Y = (f (aff x y) (aff x y)).Z * -(l * (l ^ 2 - x - x - x) + y)
  db_Z : ∀ x y : F, y ^ 2 = x ^ 3 + a * x + b → (f (aff x y) (aff x y)).Z = (2 * y) ^ 3
  op_X : ∀ x y : F, (f (aff x y) (aff x (-y))).X = 0
  op_Z : ∀ x y : F, (f (aff x y) (aff x (-y))).Z = 0
  op_Y : ∀ x y l : F, y ^ 2 = x ^ 3 + a * x + b → l * (2 * y) = 3 * x ^ 2 + a →
    (f (aff x y) (aff x (-y))).Y = (2 * y) ^ 3 * -(l * (l ^ 2 - x - x - x) + y)
  dbl_O : g O = O
  dbl_aff : ∀ x y : F, y ^ 2 = x ^ 3 + a * x + b → g (aff x y) = f (aff x y) (aff x y)

end Triples

/-! ## Representatives of the points of a short Weierstrass curve -/

section Curve

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)

/-- The standard representative: `(x : y : 1)` for `(x, y)`, `(0 : 1 : 0)` for `0`. -/
def std : W.Point → Pt F
  | .zero => O
  | .some x y _ => aff x y

/-- `A` represents `P`: a nonzero multiple of its standard representative. -/
def Rep (A : Pt F) (P : W.Point) : Prop := ∃ c : F, c ≠ 0 ∧ A = c • std W P

@[simp] theorem std_zero : std W 0 = O := rfl

@[simp] theorem std_some {x y : F} (h : W.Nonsingular x y) : std W (.some x y h) = aff x y := rfl

variable {W}

theorem Rep.smul {A : Pt F} {P : W.Point} (h : Rep W A P) {k : F} (hk : k ≠ 0) :
    Rep W (k • A) P := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨k * c, mul_ne_zero hk hc, smul_smul' k c _⟩

theorem rep_std (P : W.Point) : Rep W (std W P) P := ⟨1, one_ne_zero, by ext <;> simp⟩

/-- **A representative with `Z = 0` is the identity.** -/
theorem Rep.eq_zero_of_Z {A : Pt F} {P : W.Point} (h : Rep W A P) (hZ : A.Z = 0) : P = 0 := by
  obtain ⟨c, hc, rfl⟩ := h
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · simp only [smul_Z, std, aff, mul_one] at hZ
    exact absurd hZ hc

variable (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
include ha₁ ha₂ ha₃

theorem eq_of {x y : F} (h : W.Equation x y) : y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ := by
  rw [equation_iff, ha₁, ha₂, ha₃] at h
  linear_combination h

omit ha₂ in
theorem negY_eq (x y : F) : W.negY x y = -y := by simp [negY, ha₁, ha₃]

omit ha₃ in
theorem addX_eq (x₁ x₂ l : F) : W.addX x₁ x₂ l = l ^ 2 - x₁ - x₂ := by simp [addX, ha₁, ha₂]

theorem addY_eq (x₁ x₂ y₁ l : F) :
    W.addY x₁ x₂ y₁ l = -(l * (l ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  simp only [addY, negAddY, negY, addX, ha₁, ha₂, ha₃]
  ring

/-- A point of the curve with `y = 0` is a root of `x³ + a x + b`. -/
theorem root_of {x y : F} (h : W.Equation x y) (hy : y = 0) : x ^ 3 + W.a₄ * x + W.a₆ = 0 := by
  have e := eq_of ha₁ ha₂ ha₃ h
  rw [hy] at e
  linear_combination -e

variable [DecidableEq F] {f : Pt F → Pt F → Pt F} {g : Pt F → Pt F} (hL : Law W.a₄ W.a₆ f g) (h2 : (2 : F) ≠ 0)
  (hroot : ∀ x : F, x ^ 3 + W.a₄ * x + W.a₆ ≠ 0)
include hL h2 hroot

/-- The law on two standard representatives represents the sum. -/
theorem std_add (P Q : W.Point) : Rep W (f (std W P) (std W Q)) (P + Q) := by
  have hy0 : ∀ {x y : F}, W.Equation x y → y ≠ 0 := fun h hy => hroot _ (root_of ha₁ ha₂ ha₃ h hy)
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩ <;> try rw [← Point.zero_def]
  · rw [add_zero]
    exact ⟨1, one_ne_zero, by rw [std_zero, hL.oo]; ext <;> simp [O]⟩
  · rw [zero_add]
    exact ⟨y₂, hy0 h₂.1, by simp only [std_zero, std_some, hL.oa]⟩
  · rw [add_zero]
    exact ⟨y₁, hy0 h₁.1, by simp only [std_zero, std_some, hL.ao]⟩
  · have e₁ := eq_of ha₁ ha₂ ha₃ h₁.1
    have e₂ := eq_of ha₁ ha₂ ha₃ h₂.1
    by_cases hx : x₁ = x₂
    · subst x₂
      by_cases hy : y₁ = W.negY x₁ y₂
      · rw [Point.add_of_Y_eq rfl hy]
        have hy' : y₂ = -y₁ := by rw [negY_eq ha₁ ha₃] at hy; linear_combination hy
        subst y₂
        simp only [std_some]
        refine ⟨(f (aff x₁ y₁) (aff x₁ (-y₁))).Y, ?_, ?_⟩
        · intro hY
          have hw : 2 * y₁ ≠ 0 := mul_ne_zero h2 (hy0 h₁.1)
          have hne : y₁ ≠ W.negY x₁ y₁ := by
            rw [negY_eq ha₁ ha₃]; intro h; exact hw (by linear_combination h)
          have hl : W.slope x₁ x₁ y₁ y₁ * (2 * y₁) = 3 * x₁ ^ 2 + W.a₄ := by
            rw [slope_of_Y_ne rfl hne, negY_eq ha₁ ha₃, ha₁, ha₂, show y₁ - -y₁ = 2 * y₁ by ring,
              div_mul_cancel₀ _ hw]
            ring
          have heq := equation_add h₁.1 h₁.1 fun h => hne h.2
          rw [hL.op_Y _ _ _ e₁ hl, mul_eq_zero] at hY
          rcases hY with hY | hY
          · exact pow_ne_zero 3 hw hY
          · exact hroot _ (root_of ha₁ ha₂ ha₃ heq (by rw [addY_eq ha₁ ha₂ ha₃]; exact hY))
        · ext <;> simp [O, hL.op_X, hL.op_Z]
      · have hyy : y₁ = y₂ := Y_eq_of_Y_ne h₁.1 h₂.1 rfl hy
        subst y₂
        rw [Point.add_of_Y_ne hy]
        have hw : 2 * y₁ ≠ 0 := by
          rw [negY_eq ha₁ ha₃] at hy; intro h; exact hy (by linear_combination h)
        have hl : W.slope x₁ x₁ y₁ y₁ * (2 * y₁) = 3 * x₁ ^ 2 + W.a₄ := by
          rw [slope_of_Y_ne rfl hy, negY_eq ha₁ ha₃, ha₁, ha₂, show y₁ - -y₁ = 2 * y₁ by ring,
            div_mul_cancel₀ _ hw]
          ring
        simp only [std_some]
        refine ⟨(f (aff x₁ y₁) (aff x₁ y₁)).Z, ?_, ?_⟩
        · rw [hL.db_Z _ _ e₁]; exact pow_ne_zero 3 hw
        · ext
          · simp only [smul_X, aff, addX_eq ha₁ ha₂]; exact hL.db_X _ _ _ e₁ hw hl
          · simp only [smul_Y, aff, addY_eq ha₁ ha₂ ha₃]; exact hL.db_Y _ _ _ e₁ hw hl
          · simp [aff]
    · rw [Point.add_of_X_ne hx]
      have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
      have hl : W.slope x₁ x₂ y₁ y₂ * (x₁ - x₂) = y₁ - y₂ := by
        rw [slope_of_X_ne hx, div_mul_cancel₀ _ hd]
      simp only [std_some]
      refine ⟨(f (aff x₁ y₁) (aff x₂ y₂)).Z, ?_, ?_⟩
      · intro hZ
        have hm : W.slope x₁ x₂ y₁ (W.negY x₂ y₂) * (x₁ - x₂) = y₁ + y₂ := by
          rw [slope_of_X_ne hx, div_mul_cancel₀ _ hd, negY_eq ha₁ ha₃]
          ring
        have heq := equation_add h₁.1 ((equation_neg _ _).2 h₂.1) fun h => hx h.1
        rw [hL.ne_Z _ _ _ _ _ e₁ e₂ hm, mul_eq_zero] at hZ
        rcases hZ with hZ | hZ
        · exact pow_ne_zero 3 hd hZ
        · exact hroot _ (root_of ha₁ ha₂ ha₃ heq
            (by rw [addY_eq ha₁ ha₂ ha₃]; linear_combination -hZ))
      · ext
        · simp only [smul_X, aff, addX_eq ha₁ ha₂]; exact hL.ne_X _ _ _ _ _ e₁ e₂ hx hl
        · simp only [smul_Y, aff, addY_eq ha₁ ha₂ ha₃]; exact hL.ne_Y _ _ _ _ _ e₁ e₂ hx hl
        · simp [aff]

/-- **Completeness of the addition** (RCB16 Theorem 1): any representatives of `P` and `Q` give a
representative of `P + Q`. -/
theorem rep_add {A B : Pt F} {P Q : W.Point} (hA : Rep W A P) (hB : Rep W B Q) :
    Rep W (f A B) (P + Q) := by
  obtain ⟨c, hc, rfl⟩ := hA
  obtain ⟨d, hd, rfl⟩ := hB
  rw [hL.add_smul]
  exact (std_add ha₁ ha₂ ha₃ hL h2 hroot P Q).smul (mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hd))

/-- **Completeness of the doubling**: any representative of `P` gives one of `P + P`. -/
theorem rep_dbl {A : Pt F} {P : W.Point} (hA : Rep W A P) : Rep W (g A) (P + P) := by
  obtain ⟨c, hc, rfl⟩ := hA
  rw [hL.dbl_smul]
  have e : g (std W P) = f (std W P) (std W P) := by
    rcases P with _ | ⟨x, y, h⟩
    · rw [← Point.zero_def, std_zero, hL.dbl_O, hL.oo]
    · exact hL.dbl_aff x y (eq_of ha₁ ha₂ ha₃ h.1)
  rw [e]
  exact (std_add ha₁ ha₂ ha₃ hL h2 hroot P P).smul (pow_ne_zero 4 hc)

end Curve

end DsigReal.Complete
