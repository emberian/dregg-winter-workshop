import DsigReal.Ed.Cert
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# `DsigReal.Ed.Alg` — the twisted Edwards curve `-x² + y² = 1 + d x² y²` over a field

`OnE d x y` is the curve and `eAdd d` its affine addition law. `Params d` collects what the
group law needs of `d`: `2 ≠ 0`, `d` is not a square, and `-1` is a square (`a = -1` is then a
square, the hypothesis of Bernstein–Lange's completeness theorem).

* `complete`: on the curve both denominators `1 ± d x₁ x₂ y₁ y₂` are nonzero;
* `eAdd_on`: the sum of two curve points is on the curve;
* `eAdd_comm`, `eAdd_zero_left`, `eAdd_neg_left`: commutativity, `(0, 1)` is neutral and
  `(-x, y)` is the inverse of `(x, y)`;
* `lc_ne`: `1 + d y² ≠ 0` on the curve, and `x = 0 ↔ y² = 1` (`x_eq_zero_iff`).
-/

namespace DsigReal.Ed

variable {K : Type*} [Field K]

/-- `(x, y)` is on `-x² + y² = 1 + d x² y²`. -/
def OnE (d x y : K) : Prop := -x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2

/-- The affine addition law, written as `Dsig.Curves.EdGroup.add` writes it. -/
def eAdd (d : K) (a b : K × K) : K × K :=
  ((a.1 * b.2 + a.2 * b.1) / (1 + d * a.1 * b.1 * a.2 * b.2),
    (a.2 * b.2 + a.1 * b.1) / (1 - d * a.1 * b.1 * a.2 * b.2))

/-- What the group law uses of `d`: `2 ≠ 0`, `d` not a square, `-1` a square. -/
structure Params (d : K) : Prop where
  two : (2 : K) ≠ 0
  nsq : ∀ s : K, s * s ≠ d
  sqrtm1 : ∃ s : K, s * s = -1

variable {d : K}

theorem Params.d_ne_zero (h : Params d) : d ≠ 0 := fun hd => h.nsq 0 (by rw [hd]; ring)

theorem Params.e_ne_zero (h : Params d) : 1 + d ≠ 0 := by
  obtain ⟨s, hs⟩ := h.sqrtm1
  intro he
  exact h.nsq s (by linear_combination hs - he)

theorem lc_ne (h : Params d) {x y : K} (c : OnE d x y) : d * y ^ 2 + 1 ≠ 0 := by
  intro h0
  apply h.e_ne_zero
  unfold OnE at c
  linear_combination (1 - d * x ^ 2) * h0 - d * c

theorem lc_ne' (h : Params d) {x y : K} (c : OnE d x y) : 1 + d * y ^ 2 ≠ 0 := by
  rw [add_comm]; exact lc_ne h c

theorem x_eq_zero_iff (h : Params d) {x y : K} (c : OnE d x y) : x = 0 ↔ y ^ 2 = 1 := by
  unfold OnE at c
  constructor
  · rintro rfl; linear_combination c
  · intro hy
    have : x ^ 2 * (d * y ^ 2 + 1) = 0 := by linear_combination hy - c
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      ((mul_eq_zero.1 this).resolve_right (lc_ne h c))

theorem y_eq_one_or (h : Params d) {x y : K} (c : OnE d x y) (hx : x = 0) : y = 1 ∨ y = -1 := by
  have hy := (x_eq_zero_iff h c).1 hx
  have : (y - 1) * (y + 1) = 0 := by linear_combination hy
  rcases mul_eq_zero.1 this with h1 | h1
  · left; linear_combination h1
  · right; linear_combination h1

theorem x_ne_zero (h : Params d) {x y : K} (c : OnE d x y) (h1 : y ≠ 1) (h2 : y ≠ -1) : x ≠ 0 :=
  fun hx => (y_eq_one_or h c hx).elim h1 h2

/-- **Completeness** (Bernstein–Lange): on the curve, `1 ± d x₁ x₂ y₁ y₂ ≠ 0`. If
`t = d x₁ x₂ y₁ y₂` had `t² = 1`, then `(σ x₁ + t y₁)² = d (x₁ y₁ (σ x₂ + y₂))²` for both square
roots `σ` of `-1`; `d` is not a square, so `σ x₂ + y₂ = 0` for both, `y₂ = 0` and `t = 0`. -/
theorem complete (h : Params d) {x1 y1 x2 y2 : K} (c1 : OnE d x1 y1) (c2 : OnE d x2 y2) :
    1 + d * x1 * x2 * y1 * y2 ≠ 0 ∧ 1 - d * x1 * x2 * y1 * y2 ≠ 0 := by
  suffices ht : (d * x1 * x2 * y1 * y2) ^ 2 ≠ 1 by
    constructor
    · intro h0; exact ht (by linear_combination (d * x1 * x2 * y1 * y2 - 1) * h0)
    · intro h0; exact ht (by linear_combination (-1 - d * x1 * x2 * y1 * y2) * h0)
  intro ht2
  unfold OnE at c1 c2
  obtain ⟨s, hs⟩ := h.sqrtm1
  have hx1y1 : x1 * y1 ≠ 0 := by
    intro h0
    exact one_ne_zero (by linear_combination -ht2 + (d * x2 * y2) ^ 2 * (x1 * y1) * h0)
  have key : ∀ σ : K, σ * σ = -1 → σ * x2 + y2 = 0 := by
    intro σ hσ
    by_contra hne
    have k : (σ * x1 + d * x1 * x2 * y1 * y2 * y1) ^ 2 = d * (x1 * y1 * (σ * x2 + y2)) ^ 2 := by
      linear_combination (x1 ^ 2 - d * x1 ^ 2 * y1 ^ 2 * x2 ^ 2) * hσ + (y1 ^ 2 - 1) * ht2 + c1 -
        d * x1 ^ 2 * y1 ^ 2 * c2
    have hz : x1 * y1 * (σ * x2 + y2) ≠ 0 := mul_ne_zero hx1y1 hne
    apply h.nsq ((σ * x1 + d * x1 * x2 * y1 * y2 * y1) / (x1 * y1 * (σ * x2 + y2)))
    have hx1 : x1 ≠ 0 := left_ne_zero_of_mul hx1y1
    have hy1 : y1 ≠ 0 := right_ne_zero_of_mul hx1y1
    rw [← sq, div_pow, k]
    field_simp
  have k1 := key s hs
  have k2 := key (-s) (by linear_combination hs)
  have hy2 : y2 = 0 := by
    have : (2 : K) * y2 = 0 := by linear_combination k1 + k2
    exact (mul_eq_zero.1 this).resolve_left h.two
  rw [hy2] at ht2
  exact one_ne_zero (by linear_combination -ht2)

theorem eAdd_comm (a b : K × K) : eAdd d a b = eAdd d b a := by
  unfold eAdd
  congr 1 <;> congr 1 <;> ring

theorem eAdd_zero_left (a : K × K) : eAdd d (0, 1) a = a := by
  simp [eAdd]

theorem eAdd_neg_left (h : Params d) {a : K × K} (c : OnE d a.1 a.2) : eAdd d (-a.1, a.2) a = (0, 1) := by
  have hc := (complete h (show OnE d (-a.1) a.2 by unfold OnE at c ⊢; linear_combination c) c).2
  unfold eAdd
  simp only [Prod.mk.injEq]
  constructor
  · rw [div_eq_zero_iff]; left; ring
  · rw [div_eq_one_iff_eq hc]
    unfold OnE at c
    linear_combination c

/-- **Closure**: the sum of two curve points is on the curve. -/
theorem eAdd_on (h : Params d) {a b : K × K} (ca : OnE d a.1 a.2) (cb : OnE d b.1 b.2) :
    OnE d (eAdd d a b).1 (eAdd d a b).2 := by
  obtain ⟨x1, y1⟩ := a
  obtain ⟨x2, y2⟩ := b
  obtain ⟨hp, hm⟩ := complete h ca cb
  have hk := Cert.closure d x1 y1 x2 y2 ca cb
  have hP := (mul_eq_zero.1 hk).resolve_left
    (mul_ne_zero (pow_ne_zero _ (lc_ne h ca)) (pow_ne_zero _ (lc_ne h cb)))
  have hu := mul_inv_cancel₀ hp
  have hv := mul_inv_cancel₀ hm
  unfold OnE eAdd
  dsimp only
  simp only [div_eq_mul_inv]
  set u := (1 + d * x1 * x2 * y1 * y2)⁻¹
  set v := (1 - d * x1 * x2 * y1 * y2)⁻¹
  set Dp := 1 + d * x1 * x2 * y1 * y2
  set Dm := 1 - d * x1 * x2 * y1 * y2
  linear_combination u ^ 2 * v ^ 2 * hP +
    ((x1 * y2 + y1 * x2) ^ 2 * u ^ 2 * (Dm * v + 1) + (Dp * u) ^ 2 * (Dm * v + 1)) * hv +
    (-((y1 * y2 + x1 * x2) ^ 2 * v ^ 2) * (Dp * u + 1) + (Dp * u + 1)) * hu

end DsigReal.Ed
