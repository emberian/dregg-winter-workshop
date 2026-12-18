import DsigReal.Ed.Alg
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# `DsigReal.Ed.Weier` — the twisted Edwards curve maps homomorphically into a Weierstrass group

For `d` with `Params d`, `W d` is `Y² = X³ + 2 (d - 1) X² + (1 + d)² X` (elliptic: `Δ = -256 d (1 + d)⁴`),
and `phi h (x, y) = (X, Y) = (-(1 + d)(1 + y)/(1 - y), 2 (1 + d)(1 + y)/((1 - y) x))` (the birational map
through the Montgomery form `u = (1 + y)/(1 - y)`, `v = u / x`), with `(0, 1) ↦ 0`; at `(0, -1)` the
formula gives the point `(0, 0)` of order two.

* `phi_add`: for curve points `a`, `b`, `phi (eAdd d a b) = phi a + phi b` in Mathlib's group;
* `phi_injective`: `phi` is injective on curve points.

The Edwards sum is matched with the chord (`chord`), the tangent (`tangent`), the sum with the
point of order two (`add_two_torsion`) and the sum with the opposite point; the polynomial identities
are `DsigReal.Ed.Cert`.
-/

namespace DsigReal.Ed

open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] {d : K}

/-- `Y² = X³ + 2 (d - 1) X² + (1 + d)² X`. -/
def W (d : K) : WeierstrassCurve.Affine K := ⟨0, 2 * (d - 1), 0, (1 + d) ^ 2, 0⟩

@[simp] theorem W_a₁ : (W d).a₁ = 0 := rfl
@[simp] theorem W_a₂ : (W d).a₂ = 2 * (d - 1) := rfl
@[simp] theorem W_a₃ : (W d).a₃ = 0 := rfl
@[simp] theorem W_a₄ : (W d).a₄ = (1 + d) ^ 2 := rfl
@[simp] theorem W_a₆ : (W d).a₆ = 0 := rfl

theorem W_Δ : (W d).Δ = -256 * d * (1 + d) ^ 4 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, W_a₁, W_a₂, W_a₃, W_a₄, W_a₆]
  ring

theorem W_isElliptic (h : Params d) : (W d).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.2 ?_⟩
  rw [W_Δ]
  have h256 : (-256 : K) ≠ 0 := by
    have := pow_ne_zero 8 h.two
    intro h0; apply this; linear_combination -h0
  exact mul_ne_zero (mul_ne_zero h256 h.d_ne_zero) (pow_ne_zero 4 h.e_ne_zero)

/-- `X = -(1 + d)(1 + y)/(1 - y)`. -/
def Xf (d y : K) : K := -(1 + d) * (1 + y) / (1 - y)

/-- `Y = 2 (1 + d)(1 + y)/((1 - y) x)`. -/
def Yf (d x y : K) : K := 2 * (1 + d) * (1 + y) / ((1 - y) * x)

theorem one_sub_ne {y : K} (hy : y ≠ 1) : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy)

theorem one_add_ne {y : K} (hy : y ≠ -1) : 1 + y ≠ 0 := fun h0 => hy (by linear_combination h0)

theorem Xf_neg_one : Xf d (-1) = 0 := by simp [Xf]

theorem Yf_neg_one (x : K) : Yf d x (-1) = 0 := by simp [Yf]

theorem equation_XY (h : Params d) {x y : K} (c : OnE d x y) (hy : y ≠ 1) :
    (W d).Equation (Xf d y) (Yf d x y) := by
  rw [equation_iff]
  simp only [W_a₁, W_a₂, W_a₃, W_a₄, W_a₆, zero_mul, add_zero]
  by_cases hx : x = 0
  · have hy' : y = -1 := (y_eq_one_or h c hx).resolve_left hy
    rw [hy', Xf_neg_one, Yf_neg_one]
    ring
  · have h1 := one_sub_ne hy
    unfold Xf Yf
    field_simp
    unfold OnE at c
    linear_combination (-4 * (d + 1) ^ 2 * (y + 1)) * c

theorem nonsingular_XY (h : Params d) {x y : K} (c : OnE d x y) (hy : y ≠ 1) :
    (W d).Nonsingular (Xf d y) (Yf d x y) :=
  haveI := W_isElliptic h
  equation_iff_nonsingular.1 (equation_XY h c hy)

theorem Y_zero_of {X Y : K} (hE : (W d).Equation X Y) (hX : X = 0) : Y = 0 := by
  rw [equation_iff] at hE
  simp only [W_a₁, W_a₂, W_a₃, W_a₄, W_a₆, hX] at hE
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linear_combination hE)

theorem cancel {κ P : K} (hκ : κ ≠ 0) (h : κ * P = 0) : P = 0 := (mul_eq_zero.1 h).resolve_left hκ

variable [DecidableEq K]

/-- The map onto Mathlib's group of `W d`: `(0, 1) ↦ 0`, otherwise `(Xf, Yf)`. -/
noncomputable def phi (h : Params d) (a : K × K) : (W d).Point := by
  classical
  exact if hc : OnE d a.1 a.2 ∧ a.2 ≠ 1 then .some _ _ (nonsingular_XY h hc.1 hc.2) else 0

theorem phi_of (h : Params d) {a : K × K} (c : OnE d a.1 a.2) (hy : a.2 ≠ 1) :
    phi h a = .some _ _ (nonsingular_XY h c hy) := by
  unfold phi
  split_ifs with hc
  · rfl
  · exact absurd ⟨c, hy⟩ hc

theorem phi_one (h : Params d) {a : K × K} (hy : a.2 = 1) : phi h a = 0 := by
  unfold phi
  split_ifs with hc
  · exact absurd hy hc.2
  · rfl

theorem some_eq_add {X1 Y1 X2 Y2 X3 Y3 : K} {h1 : (W d).Nonsingular X1 Y1}
    {h2 : (W d).Nonsingular X2 Y2} {h3 : (W d).Nonsingular X3 Y3}
    (hxy : ¬(X1 = X2 ∧ Y1 = (W d).negY X2 Y2))
    (hX : X3 = (W d).addX X1 X2 ((W d).slope X1 X2 Y1 Y2))
    (hY : Y3 = (W d).addY X1 X2 Y1 ((W d).slope X1 X2 Y1 Y2)) :
    Point.some X3 Y3 h3 = .some X1 Y1 h1 + .some X2 Y2 h2 := by
  rw [Point.add_some hxy]; subst hX hY; rfl

/-- A curve point `P3` with `y ≠ 1` goes to the sum when its `X` is the chord-and-tangent `X` and,
for `x ≠ 0`, its `Y` the chord-and-tangent `Y` (at `x = 0` both `Y` are `0`). -/
theorem phi_eq_add (h : Params d) {P3 : K × K} (c3 : OnE d P3.1 P3.2) (hy3 : P3.2 ≠ 1)
    {X1 Y1 X2 Y2 : K} {h1 : (W d).Nonsingular X1 Y1} {h2 : (W d).Nonsingular X2 Y2}
    (hxy : ¬(X1 = X2 ∧ Y1 = (W d).negY X2 Y2))
    (hX : Xf d P3.2 = (W d).addX X1 X2 ((W d).slope X1 X2 Y1 Y2))
    (hY : P3.1 ≠ 0 → Yf d P3.1 P3.2 = (W d).addY X1 X2 Y1 ((W d).slope X1 X2 Y1 Y2)) :
    phi h P3 = .some X1 Y1 h1 + .some X2 Y2 h2 := by
  rw [phi_of h c3 hy3]
  refine some_eq_add hxy hX ?_
  by_cases hx3 : P3.1 = 0
  · have hy3' : P3.2 = -1 := (y_eq_one_or h c3 hx3).resolve_left hy3
    have hE := equation_add h1.1 h2.1 hxy
    rw [← hX] at hE
    rw [Y_zero_of hE (by rw [hy3', Xf_neg_one]), hy3', Yf_neg_one]
  · exact hY hx3

/-! ## Cleared numerators and denominators of the chord and the tangent -/

section Formulas

variable (d : K)

/-- The chord's slope is `gL / gLd`. -/
def gL (x1 y1 x2 y2 : K) : K := (1 + y2) * (1 - y1) * x1 - (1 + y1) * (1 - y2) * x2
def gLd (x1 y1 x2 y2 : K) : K := x1 * x2 * (y1 - y2)
/-- `Xf` of the Edwards sum is `gA / gB`. -/
def gA (x1 y1 x2 y2 : K) : K := -(1 + d) * (1 - d * x1 * x2 * y1 * y2 + (y1 * y2 + x1 * x2))
def gB (x1 y1 x2 y2 : K) : K := 1 - d * x1 * x2 * y1 * y2 - (y1 * y2 + x1 * x2)
/-- The chord's `X₃` is `gC / gD`. -/
def gC (x1 y1 x2 y2 : K) : K :=
  gL x1 y1 x2 y2 ^ 2 * (1 - y1) * (1 - y2) - 2 * (d - 1) * gLd x1 y1 x2 y2 ^ 2 * (1 - y1) * (1 - y2) +
    (1 + d) * (1 + y1) * (1 - y2) * gLd x1 y1 x2 y2 ^ 2 + (1 + d) * (1 + y2) * (1 - y1) * gLd x1 y1 x2 y2 ^ 2
def gD (x1 y1 x2 y2 : K) : K := gLd x1 y1 x2 y2 ^ 2 * (1 - y1) * (1 - y2)
/-- `Yf` of the Edwards sum is `gA' / gB'`. -/
def gA' (x1 y1 x2 y2 : K) : K :=
  2 * (1 + d) * (1 - d * x1 * x2 * y1 * y2 + (y1 * y2 + x1 * x2)) * (1 + d * x1 * x2 * y1 * y2)
def gB' (x1 y1 x2 y2 : K) : K := gB d x1 y1 x2 y2 * (x1 * y2 + y1 * x2)
/-- The chord's `Y₃`, from the sum's `X₃`, is `gE / gF`. -/
def gE (x1 y1 x2 y2 : K) : K :=
  -(gL x1 y1 x2 y2 * (gA d x1 y1 x2 y2 * (1 - y1) + (1 + d) * (1 + y1) * gB d x1 y1 x2 y2) * x1 +
    2 * (1 + d) * (1 + y1) * gLd x1 y1 x2 y2 * gB d x1 y1 x2 y2)
def gF (x1 y1 x2 y2 : K) : K := gLd x1 y1 x2 y2 * gB d x1 y1 x2 y2 * (1 - y1) * x1

/-- The tangent's slope is `x tQ / (4 (1 + y)(1 - y))`. -/
def tQ (y : K) : K := 3 * (1 + d) * (1 + y) ^ 2 - 4 * (d - 1) * (1 + y) * (1 - y) + (1 + d) * (1 - y) ^ 2
def tC (x y : K) : K :=
  x ^ 2 * tQ d y ^ 2 * (1 - y) - 32 * (d - 1) * (1 + y) ^ 2 * (1 - y) ^ 3 +
    32 * (1 + d) * (1 + y) ^ 3 * (1 - y) ^ 2
def tD (y : K) : K := 16 * (1 + y) ^ 2 * (1 - y) ^ 3
def tE (x y : K) : K :=
  -(x ^ 2 * tQ d y * (gA d x y x y * (1 - y) + (1 + d) * (1 + y) * gB d x y x y) +
    8 * (1 + d) * (1 + y) ^ 2 * (1 - y) * gB d x y x y)
def tF (x y : K) : K := 4 * (1 + y) * (1 - y) ^ 2 * gB d x y x y * x

end Formulas

omit [DecidableEq K] in
theorem gB_ne (h : Params d) {x1 y1 x2 y2 : K} (hm : 1 - d * x1 * x2 * y1 * y2 ≠ 0) {D C : K}
    (hD : D ≠ 0) (hP : gA d x1 y1 x2 y2 * D = C * gB d x1 y1 x2 y2) : gB d x1 y1 x2 y2 ≠ 0 := by
  intro hB0
  have : (-(1 + d) * (2 * (1 - d * x1 * x2 * y1 * y2))) * D = 0 := by
    unfold gB at hB0; unfold gA gB at hP
    linear_combination hP - ((1 + d) * D - C) * hB0
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 h.e_ne_zero) (mul_ne_zero h.two hm)) hD this

omit [DecidableEq K] in
/-- `Xf` and `Yf` of the Edwards sum as cleared fractions. -/
theorem Xf_sum (x1 y1 x2 y2 : K) (hm : 1 - d * x1 * x2 * y1 * y2 ≠ 0) (hB : gB d x1 y1 x2 y2 ≠ 0) :
    Xf d ((y1 * y2 + x1 * x2) / (1 - d * x1 * x2 * y1 * y2)) = gA d x1 y1 x2 y2 / gB d x1 y1 x2 y2 := by
  unfold Xf gA gB at *
  generalize 1 - d * x1 * x2 * y1 * y2 = Dm at *
  generalize y1 * y2 + x1 * x2 = M at *
  have hB' : 1 - M / Dm ≠ 0 := by rw [one_sub_div hm]; exact div_ne_zero hB hm
  field_simp

omit [DecidableEq K] in
theorem Yf_sum (x1 y1 x2 y2 : K) (hp : 1 + d * x1 * x2 * y1 * y2 ≠ 0)
    (hm : 1 - d * x1 * x2 * y1 * y2 ≠ 0) (hB : gB d x1 y1 x2 y2 ≠ 0) (hN : x1 * y2 + y1 * x2 ≠ 0) :
    Yf d ((x1 * y2 + y1 * x2) / (1 + d * x1 * x2 * y1 * y2)) ((y1 * y2 + x1 * x2) / (1 - d * x1 * x2 * y1 * y2)) =
      gA' d x1 y1 x2 y2 / gB' d x1 y1 x2 y2 := by
  unfold Yf gA' gB' gB at *
  generalize 1 - d * x1 * x2 * y1 * y2 = Dm at *
  generalize 1 + d * x1 * x2 * y1 * y2 = Dp at *
  generalize y1 * y2 + x1 * x2 = M at *
  generalize x1 * y2 + y1 * x2 = N at *
  have hB' : 1 - M / Dm ≠ 0 := by rw [one_sub_div hm]; exact div_ne_zero hB hm
  field_simp

/-- **The chord.** For curve points with `x ≠ 0`, `y ≠ 1` and different `y`, `phi` of the Edwards
sum is Mathlib's sum. -/
theorem chord (h : Params d) {x1 y1 x2 y2 : K} (c1 : OnE d x1 y1) (c2 : OnE d x2 y2)
    (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) (h1 : y1 ≠ 1) (h2 : y2 ≠ 1) (hyy : y1 ≠ y2) :
    phi h (eAdd d (x1, y1) (x2, y2)) = phi h (x1, y1) + phi h (x2, y2) := by
  have c3 := eAdd_on h (a := (x1, y1)) (b := (x2, y2)) c1 c2
  obtain ⟨hp, hm⟩ := complete h c1 c2
  rw [phi_of h (a := (x1, y1)) c1 h1, phi_of h (a := (x2, y2)) c2 h2]
  have e1 := one_sub_ne h1
  have e2 := one_sub_ne h2
  have he := h.e_ne_zero
  have hyy' : y1 - y2 ≠ 0 := sub_ne_zero.2 hyy
  have hLd : gLd x1 y1 x2 y2 ≠ 0 := mul_ne_zero (mul_ne_zero hx1 hx2) hyy'
  have hD : gD x1 y1 x2 y2 ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hLd) e1) e2
  have hXd : Xf d y1 - Xf d y2 = -2 * (1 + d) * (y1 - y2) / ((1 - y1) * (1 - y2)) := by
    unfold Xf; field_simp; ring
  have hX12 : Xf d y1 ≠ Xf d y2 := by
    intro h0
    rw [← sub_eq_zero, hXd] at h0
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 h.two) he) hyy') (mul_ne_zero e1 e2) h0
  have hsl : (W d).slope (Xf d y1) (Xf d y2) (Yf d x1 y1) (Yf d x2 y2) =
      gL x1 y1 x2 y2 / gLd x1 y1 x2 y2 := by
    rw [slope_of_X_ne hX12, hXd]
    have := h.two
    unfold Yf gL gLd
    field_simp
    ring
  have hP : gA d x1 y1 x2 y2 * gD x1 y1 x2 y2 = gC d x1 y1 x2 y2 * gB d x1 y1 x2 y2 := by
    have := cancel (mul_ne_zero (pow_ne_zero _ (lc_ne h c1)) (pow_ne_zero _ (lc_ne h c2)))
      (Cert.gx_gen d x1 y1 x2 y2 c1 c2)
    unfold gA gB gC gD gL gLd
    linear_combination this
  have hB := gB_ne h hm hD hP
  have hy3 : (eAdd d (x1, y1) (x2, y2)).2 ≠ 1 := by
    intro h0
    simp only [eAdd] at h0
    rw [div_eq_one_iff_eq hm] at h0
    exact hB (by unfold gB; linear_combination -h0)
  have hX : Xf d (eAdd d (x1, y1) (x2, y2)).2 =
      (W d).addX (Xf d y1) (Xf d y2) ((W d).slope (Xf d y1) (Xf d y2) (Yf d x1 y1) (Yf d x2 y2)) := by
    simp only [eAdd]
    rw [Xf_sum x1 y1 x2 y2 hm hB, hsl, addX, W_a₁, W_a₂]
    have hr : (gL x1 y1 x2 y2 / gLd x1 y1 x2 y2) ^ 2 + 0 * (gL x1 y1 x2 y2 / gLd x1 y1 x2 y2) -
        2 * (d - 1) - Xf d y1 - Xf d y2 = gC d x1 y1 x2 y2 / gD x1 y1 x2 y2 := by
      unfold Xf gC gD
      field_simp
      ring
    rw [hr, div_eq_div_iff hB hD]
    exact hP
  refine phi_eq_add h c3 hy3 (fun hxy => hX12 hxy.1) hX ?_
  intro hx3
  have hN : x1 * y2 + y1 * x2 ≠ 0 := by
    intro h0; apply hx3; simp only [eAdd]; rw [h0, zero_div]
  simp only [addY, negY, negAddY, W_a₁, W_a₃, zero_mul, sub_zero]
  rw [← hX]
  simp only [eAdd]
  rw [Yf_sum x1 y1 x2 y2 hp hm hB hN, Xf_sum x1 y1 x2 y2 hm hB, hsl]
  have hF : gF d x1 y1 x2 y2 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hLd hB) e1) hx1
  have hB' : gB' d x1 y1 x2 y2 ≠ 0 := mul_ne_zero hB hN
  have hr : -(gL x1 y1 x2 y2 / gLd x1 y1 x2 y2 * (gA d x1 y1 x2 y2 / gB d x1 y1 x2 y2 - Xf d y1) +
      Yf d x1 y1) = gE d x1 y1 x2 y2 / gF d x1 y1 x2 y2 := by
    unfold Xf Yf gE gF
    field_simp
    ring
  rw [hr, div_eq_div_iff hB' hF]
  have := cancel (mul_ne_zero (pow_ne_zero _ (lc_ne h c1)) (pow_ne_zero _ (lc_ne h c2)))
    (Cert.gy_gen d x1 y1 x2 y2 c1 c2)
  unfold gA' gB' gE gF gA gB gL gLd
  linear_combination (-2 * (y1 - 1) * (1 + d) * x1 *
    (d * x1 * x2 * y1 * y2 + (y1 * y2 + x1 * x2) - 1)) * this

omit [DecidableEq K] in
theorem Yf_ne (h : Params d) {x y : K} (hx : x ≠ 0) (h1 : y ≠ 1) (h2 : y ≠ -1) : Yf d x y ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero h.two h.e_ne_zero) (one_add_ne h2))
    (mul_ne_zero (one_sub_ne h1) hx)

omit [DecidableEq K] in
theorem Xf_ne (h : Params d) {y : K} (h1 : y ≠ 1) (h2 : y ≠ -1) : Xf d y ≠ 0 :=
  div_ne_zero (mul_ne_zero (neg_ne_zero.2 h.e_ne_zero) (one_add_ne h2)) (one_sub_ne h1)

/-- **The tangent.** For a curve point with `x ≠ 0` and `y ≠ ±1`, `phi` of its Edwards double is
Mathlib's double. -/
theorem tangent (h : Params d) {x y : K} (c : OnE d x y) (hx : x ≠ 0) (h1 : y ≠ 1) (h2 : y ≠ -1) :
    phi h (eAdd d (x, y) (x, y)) = phi h (x, y) + phi h (x, y) := by
  have c3 := eAdd_on h (a := (x, y)) (b := (x, y)) c c
  obtain ⟨hp, hm⟩ := complete h c c
  rw [phi_of h (a := (x, y)) c h1]
  have e1 := one_sub_ne h1
  have e2 := one_add_ne h2
  have he := h.e_ne_zero
  have two := h.two
  have four : (4 : K) ≠ 0 := by
    have := mul_ne_zero two two; norm_num at this; exact this
  have sixteen : (16 : K) ≠ 0 := by
    have := mul_ne_zero four four; norm_num at this; exact this
  have hYne : Yf d x y ≠ (W d).negY (Xf d y) (Yf d x y) := by
    simp only [negY, W_a₁, W_a₃, zero_mul, sub_zero]
    intro h0
    exact Yf_ne h hx h1 h2 ((mul_eq_zero.1 (show (2 : K) * Yf d x y = 0 by linear_combination h0)).resolve_left two)
  have hsl : (W d).slope (Xf d y) (Xf d y) (Yf d x y) (Yf d x y) = x * tQ d y / (4 * (1 + y) * (1 - y)) := by
    rw [slope_of_Y_ne rfl hYne]
    simp only [negY, W_a₁, W_a₂, W_a₃, W_a₄, zero_mul, sub_zero]
    unfold Xf Yf tQ
    field_simp
    linear_combination (8 * y * d + 8 * y + 16 * y ^ 2 * d + 16) * mul_inv_cancel₀ two
  have hD : tD y ≠ 0 := by
    unfold tD
    refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero 2 e2)) (pow_ne_zero 3 e1)
    have := pow_ne_zero 4 two
    intro h0; apply this; linear_combination h0
  have hP : gA d x y x y * tD y = tC d x y * gB d x y x y := by
    have := cancel (neg_ne_zero.2 (pow_ne_zero _ (lc_ne h c))) (Cert.gx_dbl d x y c)
    unfold gA gB tC tD tQ
    linear_combination this
  have hB := gB_ne h hm hD hP
  have hy3 : (eAdd d (x, y) (x, y)).2 ≠ 1 := by
    intro h0
    simp only [eAdd] at h0
    rw [div_eq_one_iff_eq hm] at h0
    exact hB (by unfold gB; linear_combination -h0)
  have hX : Xf d (eAdd d (x, y) (x, y)).2 =
      (W d).addX (Xf d y) (Xf d y) ((W d).slope (Xf d y) (Xf d y) (Yf d x y) (Yf d x y)) := by
    simp only [eAdd]
    rw [Xf_sum x y x y hm hB, hsl, addX, W_a₁, W_a₂]
    have hr : (x * tQ d y / (4 * (1 + y) * (1 - y))) ^ 2 + 0 * (x * tQ d y / (4 * (1 + y) * (1 - y))) -
        2 * (d - 1) - Xf d y - Xf d y = tC d x y / tD y := by
      unfold Xf tC tD
      field_simp
      ring
    rw [hr, div_eq_div_iff hB hD]
    exact hP
  refine phi_eq_add h c3 hy3 (fun hxy => hYne hxy.2) hX ?_
  intro hx3
  have hN : x * y + y * x ≠ 0 := by
    intro h0; apply hx3; simp only [eAdd]; rw [h0, zero_div]
  simp only [addY, negY, negAddY, W_a₁, W_a₃, zero_mul, sub_zero]
  rw [← hX]
  simp only [eAdd]
  rw [Yf_sum x y x y hp hm hB hN, Xf_sum x y x y hm hB, hsl]
  have hF : tF d x y ≠ 0 := by
    unfold tF
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by
      intro h0; apply pow_ne_zero 2 two; linear_combination h0) e2) (pow_ne_zero 2 e1)) hB) hx
  have hB' : gB' d x y x y ≠ 0 := mul_ne_zero hB hN
  have hr : -(x * tQ d y / (4 * (1 + y) * (1 - y)) * (gA d x y x y / gB d x y x y - Xf d y) +
      Yf d x y) = tE d x y / tF d x y := by
    unfold Xf Yf tE tF
    field_simp
    ring
  rw [hr, div_eq_div_iff hB' hF]
  have := cancel (neg_ne_zero.2 (pow_ne_zero _ (lc_ne h c))) (Cert.gy_dbl d x y c)
  unfold gA' gB' tE tF gA gB tQ
  linear_combination (8 * x * (d + 1) * (d * x ^ 2 * y ^ 2 + x ^ 2 + y ^ 2 - 1)) * this

omit [DecidableEq K] in
theorem on_zero_neg_one : OnE d (0 : K) (-1) := by unfold OnE; ring

omit [DecidableEq K] in
theorem neg_one_ne_one (h : Params d) : (-1 : K) ≠ 1 := by
  intro h0; apply h.two; linear_combination -h0

/-- **Adding the point of order two** `(0, -1)`, whose image is `(0, 0)`. -/
theorem add_two_torsion (h : Params d) {x y : K} (c : OnE d x y) (hx : x ≠ 0) (h1 : y ≠ 1)
    (h2 : y ≠ -1) : phi h (eAdd d (0, -1) (x, y)) = phi h (0, -1) + phi h (x, y) := by
  have hsum : eAdd d (0, -1) (x, y) = (-x, -y) := by simp [eAdd]
  have c' : OnE d (-x) (-y) := by unfold OnE at c ⊢; linear_combination c
  have h1' : -y ≠ 1 := fun h0 => h2 (by linear_combination -h0)
  have e1 := one_sub_ne h1
  have e2 := one_add_ne h2
  have he := h.e_ne_zero
  have two := h.two
  rw [hsum, phi_of h (a := (0, -1)) on_zero_neg_one (neg_one_ne_one h), phi_of h (a := (x, y)) c h1]
  have hX12 : Xf d (-1) ≠ Xf d y := by rw [Xf_neg_one]; exact (Xf_ne h h1 h2).symm
  have hsl : (W d).slope (Xf d (-1)) (Xf d y) (Yf d 0 (-1)) (Yf d x y) = -2 / x := by
    rw [slope_of_X_ne hX12, Xf_neg_one, Yf_neg_one]
    unfold Xf Yf
    field_simp
    ring
  have hX : Xf d (-x, -y).2 =
      (W d).addX (Xf d (-1)) (Xf d y) ((W d).slope (Xf d (-1)) (Xf d y) (Yf d 0 (-1)) (Yf d x y)) := by
    rw [hsl, addX, W_a₁, W_a₂, Xf_neg_one]
    unfold Xf
    dsimp only
    field_simp
    unfold OnE at c
    linear_combination 4 * c
  refine phi_eq_add h c' h1' (fun hxy => hX12 hxy.1) hX ?_
  intro _
  simp only [addY, negY, negAddY, W_a₁, W_a₃, zero_mul, sub_zero]
  rw [← hX, hsl, Xf_neg_one, Yf_neg_one]
  unfold Xf Yf
  dsimp only
  field_simp
  ring

/-- **Adding the opposite point** `(-x, y)`: both sides are `0`. -/
theorem add_opp (h : Params d) {x y : K} (c : OnE d x y) (h1 : y ≠ 1) :
    phi h (eAdd d (x, y) (-x, y)) = phi h (x, y) + phi h (-x, y) := by
  have c' : OnE d (-x) y := by unfold OnE at c ⊢; linear_combination c
  have hm := (complete h c c').2
  have hy3 : (eAdd d (x, y) (-x, y)).2 = 1 := by
    simp only [eAdd]
    rw [div_eq_one_iff_eq hm]
    unfold OnE at c
    linear_combination c
  rw [phi_one h hy3, phi_of h (a := (x, y)) c h1, phi_of h (a := (-x, y)) c' h1]
  refine (Point.add_of_Y_eq rfl ?_).symm
  simp only [negY, W_a₁, W_a₃, zero_mul, sub_zero]
  unfold Yf
  rw [mul_neg, div_neg, neg_neg]

/-- **`phi` is a homomorphism** on curve points. -/
theorem phi_add (h : Params d) {a b : K × K} (ca : OnE d a.1 a.2) (cb : OnE d b.1 b.2) :
    phi h (eAdd d a b) = phi h a + phi h b := by
  obtain ⟨x1, y1⟩ := a
  obtain ⟨x2, y2⟩ := b
  dsimp only at ca cb
  by_cases ha1 : y1 = 1
  · have hx : x1 = 0 := (x_eq_zero_iff h ca).2 (by rw [ha1]; ring)
    subst hx ha1
    rw [eAdd_zero_left, phi_one h (a := (0, 1)) rfl, zero_add]
  by_cases hb1 : y2 = 1
  · have hx : x2 = 0 := (x_eq_zero_iff h cb).2 (by rw [hb1]; ring)
    subst hx hb1
    rw [eAdd_comm, eAdd_zero_left, phi_one h (a := (0, 1)) rfl, add_zero]
  by_cases ha2 : y1 = -1
  · have hx : x1 = 0 := (x_eq_zero_iff h ca).2 (by rw [ha2]; ring)
    subst hx ha2
    by_cases hb2 : y2 = -1
    · have hx : x2 = 0 := (x_eq_zero_iff h cb).2 (by rw [hb2]; ring)
      subst hx hb2
      have hs : eAdd d ((0 : K), (-1 : K)) (0, -1) = (0, 1) := by simp [eAdd]
      rw [hs, phi_one h (a := (0, 1)) rfl, phi_of h (a := (0, -1)) on_zero_neg_one (neg_one_ne_one h)]
      refine (Point.add_of_Y_eq rfl ?_).symm
      simp only [negY, W_a₁, W_a₃, zero_mul, sub_zero, Yf_neg_one, neg_zero]
    · exact add_two_torsion h cb (x_ne_zero h cb hb1 hb2) hb1 hb2
  by_cases hb2 : y2 = -1
  · have hx : x2 = 0 := (x_eq_zero_iff h cb).2 (by rw [hb2]; ring)
    subst hx hb2
    rw [eAdd_comm, add_comm]
    exact add_two_torsion h ca (x_ne_zero h ca ha1 ha2) ha1 ha2
  have hx1 := x_ne_zero h ca ha1 ha2
  have hx2 := x_ne_zero h cb hb1 hb2
  by_cases hyy : y1 = y2
  · subst hyy
    have hsq : (x1 - x2) * (x1 + x2) = 0 := by
      have : (x1 ^ 2 - x2 ^ 2) * (d * y1 ^ 2 + 1) = 0 := by
        unfold OnE at ca cb; linear_combination cb - ca
      have := (mul_eq_zero.1 this).resolve_right (lc_ne h ca)
      linear_combination this
    rcases mul_eq_zero.1 hsq with h0 | h0
    · have : x2 = x1 := by linear_combination -h0
      subst this
      exact tangent h ca hx1 ha1 ha2
    · have : x2 = -x1 := by linear_combination h0
      subst this
      exact add_opp h ca ha1
  · exact chord h ca cb hx1 hx2 ha1 hb1 hyy

/-- **`phi` is injective** on curve points. -/
theorem phi_injective (h : Params d) {a b : K × K} (ca : OnE d a.1 a.2) (cb : OnE d b.1 b.2)
    (hab : phi h a = phi h b) : a = b := by
  obtain ⟨x1, y1⟩ := a
  obtain ⟨x2, y2⟩ := b
  dsimp only at ca cb
  by_cases ha : y1 = 1
  · have hx : x1 = 0 := (x_eq_zero_iff h ca).2 (by rw [ha]; ring)
    by_cases hb : y2 = 1
    · have hx' : x2 = 0 := (x_eq_zero_iff h cb).2 (by rw [hb]; ring)
      rw [hx, hx', ha, hb]
    · rw [phi_one h (a := (x1, y1)) ha, phi_of h (a := (x2, y2)) cb hb] at hab
      exact absurd hab.symm (Point.some_ne_zero _)
  by_cases hb : y2 = 1
  · rw [phi_one h (a := (x2, y2)) hb, phi_of h (a := (x1, y1)) ca ha] at hab
    exact absurd hab (Point.some_ne_zero _)
  rw [phi_of h (a := (x1, y1)) ca ha, phi_of h (a := (x2, y2)) cb hb] at hab
  simp only [Point.some.injEq] at hab
  obtain ⟨hX, hY⟩ := hab
  have e1 := one_sub_ne ha
  have e2 := one_sub_ne hb
  have he := h.e_ne_zero
  unfold Xf at hX
  rw [div_eq_div_iff e1 e2] at hX
  have hyy : y1 = y2 := by
    have : (2 * (1 + d)) * (y1 - y2) = 0 := by linear_combination -hX
    linear_combination (mul_eq_zero.1 this).resolve_left (mul_ne_zero h.two he)
  subst hyy
  by_cases hm : y1 = -1
  · rw [(x_eq_zero_iff h ca).2 (by rw [hm]; ring), (x_eq_zero_iff h cb).2 (by rw [hm]; ring)]
  have hx1 := x_ne_zero h ca ha hm
  have hx2 := x_ne_zero h cb ha hm
  unfold Yf at hY
  rw [div_eq_div_iff (mul_ne_zero e1 hx1) (mul_ne_zero e1 hx2)] at hY
  have : (2 * (1 + d) * (1 + y1) * (1 - y1)) * (x1 - x2) = 0 := by linear_combination -hY
  have := (mul_eq_zero.1 this).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero h.two he) (one_add_ne hm)) e1)
  rw [show x1 = x2 by linear_combination this]

end DsigReal.Ed
