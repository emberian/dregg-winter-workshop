import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.FieldTheory.Finite.Basic
import Dsig.Curves.Weierstrass
import Dsig.Curves.OrderCert

/-!
# `DsigReal.Weierstrass` — the affine model `Dsig.Emit.P256.Curve` is Mathlib's elliptic curve group

`Dsig.Emit.P256.Curve` is a short Weierstrass curve `y² = x³ + a x + b` over `ℤ/p` on canonical
residues (`Nat`), with the affine law `pointAdd` (inverses by `invMod`) and the two-scalar
double-and-add `shamir` that ECDSA verification evaluates. For a curve with `p` prime and
`4 a³ + 27 b² ≢ 0`, `W C` is the same curve over `ZMod p` as a Mathlib Weierstrass curve, and
`toPt` maps its points (`(W C).Point`, an `AddCommGroup`) to the model's:

* `pointAdd_toPt : C.pointAdd (toPt C P) (toPt C Q) = toPt C (P + Q)`;
* `shamir_toPt`: `C.shamir K` from `G`, `Q`, `G + Q` over the bits of `u1`, `u2` is
  `toPt C (u1 • G + u2 • Q)` (`shamir_eq` for `u1, u2 < 2^K`);
* `exists_toPt`: every point the model calls on the curve (`onCurve`) is a Mathlib point.

`nsmul_eq_zero`: if `G` is a point of prime order `n`, `2 p + 1 < 3 n` and `x³ + a x + b` has no root
(`no_root`, from `Dsig.Curves.OrderCert.NoRootCert`), then `n • X = 0` for every point `X`:
`#E ≤ 2 p + 1` (`card_le`: a point is `x` and the parity of `y`), `n ∣ #E`, and `#E = 2 n` would
give a point of order two, whose `y` is `0`.

`MsmSound C F` is the soundness of the 3-MSM of complete projective formulas `F`
(`Dsig.Curves.Weierstrass.Formulas`): for `G`, `Q`, `R` on the curve and `e, r, s < 2^256`, if the
`Z` of `msm3 F G Q R e r s` is zero then `e • G + r • Q = s • R` in the group
(`DsigReal.WeierstrassMsm.msmSound_of_law` proves it from a complete law). `sig_eq` and
`recover_eq` turn that relation into the double-and-add results the ECDSA specifications evaluate.
-/

namespace DsigReal.Weierstrass

open Dsig.Emit.P256 WeierstrassCurve WeierstrassCurve.Affine

/-! ## The curve over `ZMod p` -/

section Curve

variable (C : Curve)

/-- `y² = x³ + a x + b` over `ZMod p`. -/
def W : WeierstrassCurve.Affine (ZMod C.p) := ⟨0, 0, 0, (C.a : ZMod C.p), (C.b : ZMod C.p)⟩

@[simp] theorem W_a₁ : (W C).a₁ = 0 := rfl
@[simp] theorem W_a₂ : (W C).a₂ = 0 := rfl
@[simp] theorem W_a₃ : (W C).a₃ = 0 := rfl
@[simp] theorem W_a₄ : (W C).a₄ = (C.a : ZMod C.p) := rfl
@[simp] theorem W_a₆ : (W C).a₆ = (C.b : ZMod C.p) := rfl

/-- `Δ = -16 (4 a³ + 27 b²)`, nonzero when `p ∤ 16 (4 a³ + 27 b²)`. -/
theorem Δ_ne_zero (h : ¬ C.p ∣ 16 * (4 * C.a ^ 3 + 27 * C.b ^ 2)) : (W C).Δ ≠ 0 := by
  have e : (W C).Δ = -(((16 * (4 * C.a ^ 3 + 27 * C.b ^ 2) : ℕ) : ZMod C.p)) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, W_a₁, W_a₂, W_a₃, W_a₄, W_a₆]
    push_cast
    ring
  rw [e, neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
  exact h

/-- A point of `W C` as the model's point: canonical residues. -/
def toPt : (W C).Point → Point
  | .zero => none
  | .some x y _ => some (x.val, y.val)

theorem toPt_zero : toPt C 0 = none := rfl

variable [Fact (Nat.Prime C.p)]

theorem toPt_injective : Function.Injective (toPt C) := by
  rintro (_ | ⟨x1, y1, h1⟩) (_ | ⟨x2, y2, h2⟩) h
  · rfl
  · cases h
  · cases h
  · simp only [toPt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hx, hy⟩ := h
    cases ZMod.val_injective _ hx
    cases ZMod.val_injective _ hy
    rfl

end Curve

/-! ## Residues -/

section Residues

variable {C : Curve} [Fact (Nat.Prime C.p)]

theorem p_pos : 0 < C.p := (Fact.out : Nat.Prime C.p).pos

theorem cast_mulP (x y : ℕ) : ((C.mulP x y : ℕ) : ZMod C.p) = x * y := by
  simp [Curve.mulP, ZMod.natCast_mod]

theorem cast_subP (x y : ℕ) : ((C.subP x y : ℕ) : ZMod C.p) = x - y := by
  have h : y % C.p ≤ x + C.p := (Nat.mod_lt _ p_pos).le.trans (Nat.le_add_left _ _)
  simp only [Curve.subP, ZMod.natCast_mod, Nat.cast_sub h, Nat.cast_add, ZMod.natCast_self]
  ring

theorem subP_lt (x y : ℕ) : C.subP x y < C.p := Nat.mod_lt _ p_pos

theorem cast_invMod (x : ℕ) : ((invMod x C.p : ℕ) : ZMod C.p) = (x : ZMod C.p)⁻¹ := by
  by_cases hx : (x : ZMod C.p) = 0
  · have h0 : x % C.p = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff x C.p).1 hx)
    rw [hx, inv_zero, invMod, h0]
    unfold xgcd
    simp
  · have hp1 : 1 < C.p := (Fact.out : Nat.Prime C.p).one_lt
    have hi : x * ((x : ZMod C.p)⁻¹).val % C.p = 1 := by
      have e : ((x * ((x : ZMod C.p)⁻¹).val : ℕ) : ZMod C.p) = ((1 : ℕ) : ZMod C.p) := by
        push_cast
        rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ hx]
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp1] at e
      exact e
    have hs := invMod_spec hp1 hi
    have e : ((x * invMod x C.p : ℕ) : ZMod C.p) = ((1 : ℕ) : ZMod C.p) := by
      rw [ZMod.natCast_eq_natCast_iff', hs, Nat.mod_eq_of_lt hp1]
    push_cast at e
    exact (eq_inv_of_mul_eq_one_right e)

/-- A canonical residue is the value of its class. -/
theorem eq_val {n : ℕ} {z : ZMod C.p} (hn : n < C.p) (h : (n : ZMod C.p) = z) : n = z.val := by
  rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt hn]

theorem val_cast_eq {z : ZMod C.p} : ((z.val : ℕ) : ZMod C.p) = z := ZMod.natCast_zmod_val z

end Residues

/-! ## Points on the curve -/

section OnCurve

variable {C : Curve} [Fact (Nat.Prime C.p)]

theorem onCurve_iff (x y : ℕ) :
    C.onCurve x y = true ↔ x < C.p ∧ y < C.p ∧ (W C).Equation (x : ZMod C.p) (y : ZMod C.p) := by
  simp only [Curve.onCurve, decide_eq_true_eq, equation_iff, W_a₁, W_a₂, W_a₃, W_a₄, W_a₆]
  apply and_congr_right; intro _; apply and_congr_right; intro _
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast [cast_mulP]
  constructor <;> intro h <;> linear_combination h

variable [(W C).IsElliptic]

/-- The model's point on the curve as a point of `W C`. -/
def ofAff (x y : ℕ) (h : C.onCurve x y = true) : (W C).Point :=
  .some (x : ZMod C.p) (y : ZMod C.p) (equation_iff_nonsingular.1 ((onCurve_iff x y).1 h).2.2)

theorem toPt_ofAff (x y : ℕ) (h : C.onCurve x y = true) : toPt C (ofAff x y h) = some (x, y) := by
  obtain ⟨hx, hy, -⟩ := (onCurve_iff x y).1 h
  simp only [ofAff, toPt, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem exists_toPt {x y : ℕ} (h : C.onCurve x y = true) : ∃ P : (W C).Point, toPt C P = some (x, y) :=
  ⟨ofAff x y h, toPt_ofAff x y h⟩

end OnCurve

/-! ## The affine law -/

section Add

variable {C : Curve} [Fact (Nat.Prime C.p)]

theorem two_ne_zero_of_odd (hp2 : C.p ≠ 2) : (2 : ZMod C.p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod C.p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)

/-- **Addition.** The model's affine law on the images of two points is the image of their sum. -/
theorem pointAdd_toPt (P Q : (W C).Point) : C.pointAdd (toPt C P) (toPt C Q) = toPt C (P + Q) := by
  rcases P with _ | ⟨x1, y1, h1⟩ <;> rcases Q with _ | ⟨x2, y2, h2⟩
  · rfl
  · rfl
  · rfl
  · simp only [toPt, Curve.pointAdd]
    by_cases hx : x1 = x2
    · subst hx
      simp only [↓reduceIte]
      have hcy : ((y1.val + y2.val : ℕ) : ZMod C.p) = y1 + y2 := by push_cast [val_cast_eq]; rfl
      by_cases hy : y1 + y2 = 0
      · have hm : (y1.val + y2.val) % C.p = 0 := by
          rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, hcy, hy]
        have hy' : y1 = (W C).negY x1 y2 := by simp only [negY, W_a₁, W_a₃]; linear_combination hy
        rw [Point.add_of_Y_eq rfl hy']
        simp only [hm, ↓reduceIte]
      · have hm : ¬ (y1.val + y2.val) % C.p = 0 := by
          rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, hcy]; exact hy
        have hy' : y1 ≠ (W C).negY x1 y2 := fun e => hy (by
          simp only [negY, W_a₁, W_a₃] at e; linear_combination e)
        rw [Point.add_of_Y_ne hy']
        simp only [hm, ↓reduceIte, Curve.lineThird, Option.some.injEq, Prod.mk.injEq]
        rw [slope_of_Y_ne rfl hy']
        constructor
        · refine eq_val (subP_lt _ _) ?_
          simp only [cast_subP, cast_mulP, cast_invMod, ZMod.natCast_mod, Nat.cast_add,
            Nat.cast_mul, Nat.cast_ofNat, val_cast_eq, addX, negY, W_a₁, W_a₂, W_a₃, W_a₄,
            div_eq_mul_inv]
          rw [show y1 - (-y1 - 0 * x1 - 0) = 2 * y1 by ring]
          ring
        · refine eq_val (subP_lt _ _) ?_
          simp only [cast_subP, cast_mulP, cast_invMod, ZMod.natCast_mod, Nat.cast_add,
            Nat.cast_mul, Nat.cast_ofNat, val_cast_eq, addX, addY, negAddY, negY, W_a₁, W_a₂,
            W_a₃, W_a₄, div_eq_mul_inv]
          rw [show y1 - (-y1 - 0 * x1 - 0) = 2 * y1 by ring]
          ring
    · have hxv : ¬ x1.val = x2.val := fun e => hx (ZMod.val_injective _ e)
      rw [Point.add_of_X_ne hx]
      simp only [hxv, ↓reduceIte, Curve.lineThird, Option.some.injEq, Prod.mk.injEq]
      rw [slope_of_X_ne hx]
      have e : (x1 - x2)⁻¹ = -(x2 - x1)⁻¹ := by rw [← inv_neg, neg_sub]
      constructor
      · refine eq_val (subP_lt _ _) ?_
        simp only [cast_subP, cast_mulP, cast_invMod, val_cast_eq, addX, W_a₁, W_a₂,
          div_eq_mul_inv, e]
        ring
      · refine eq_val (subP_lt _ _) ?_
        simp only [cast_subP, cast_mulP, cast_invMod, val_cast_eq, addX, addY, negAddY, negY,
          W_a₁, W_a₂, W_a₃, div_eq_mul_inv, e]
        ring

/-! ## The two-scalar double-and-add -/

/-- The scalar the first `k` of `K` bit positions of `b` spell, most significant first. -/
def bv (b : ℕ → Bool) (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * bv b K k + if b (K - 1 - k) then 1 else 0

theorem bv_testBit {u K : ℕ} (hu : u < 2 ^ K) : ∀ k, k ≤ K → bv u.testBit K k = u / 2 ^ (K - k)
  | 0, _ => by simp [bv, Nat.div_eq_of_lt hu]
  | k + 1, hk => by
    rw [bv, bv_testBit hu k (by omega), Nat.testBit_eq_decide_div_mod_eq]
    rw [show K - k = (K - 1 - k) + 1 by omega, show K - (k + 1) = K - 1 - k by omega, Nat.pow_succ,
      ← Nat.div_div_eq_div_mul]
    generalize u / 2 ^ (K - 1 - k) = t
    split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

/-- **The two-scalar double-and-add.** `C.shamir K` from the images of `G`, `Q`, `G + Q` after `k`
bit positions of `b1`, `b2` is the image of `bv b1 K k • G + bv b2 K k • Q`. -/
theorem shamir_toPt (K : ℕ) (G Q : (W C).Point) (b1 b2 : ℕ → Bool) :
    ∀ k, C.shamir K (toPt C G) (toPt C Q) (toPt C (G + Q)) b1 b2 k =
      toPt C (bv b1 K k • G + bv b2 K k • Q)
  | 0 => by simp [Curve.shamir, bv, toPt_zero]
  | k + 1 => by
    rw [Curve.shamir]
    dsimp only
    rw [shamir_toPt K G Q b1 b2 k, pointAdd_toPt]
    have hsel : Curve.shamirSel (toPt C G) (toPt C Q) (toPt C (G + Q)) (b1 (K - 1 - k))
        (b2 (K - 1 - k)) = toPt C ((if b1 (K - 1 - k) then 1 else 0) • G +
          (if b2 (K - 1 - k) then 1 else 0) • Q) := by
      cases b1 (K - 1 - k) <;> cases b2 (K - 1 - k) <;> simp [Curve.shamirSel, toPt_zero]
    rw [hsel, pointAdd_toPt]
    congr 1
    simp only [bv, add_nsmul, two_mul]
    abel

theorem shamir_eq (K : ℕ) (G Q : (W C).Point) {u1 u2 : ℕ} (h1 : u1 < 2 ^ K) (h2 : u2 < 2 ^ K) :
    C.shamir K (toPt C G) (toPt C Q) (toPt C (G + Q)) u1.testBit u2.testBit K =
      toPt C (u1 • G + u2 • Q) := by
  rw [shamir_toPt, bv_testBit h1 K le_rfl, bv_testBit h2 K le_rfl, Nat.sub_self, Nat.pow_zero,
    Nat.div_one, Nat.div_one]

end Add

/-! ## The order of the group -/

section Order

variable {C : Curve} [Fact (Nat.Prime C.p)]

/-- Every point of `W C` with both coordinates, as a pair. -/
def keyXY : (W C).Point → Option (ZMod C.p × ZMod C.p)
  | .zero => none
  | .some x y _ => some (x, y)

omit [Fact (Nat.Prime C.p)] in
theorem keyXY_injective : Function.Injective (keyXY (C := C)) := by
  rintro (_ | ⟨x1, y1, h1⟩) (_ | ⟨x2, y2, h2⟩) h
  · rfl
  · cases h
  · cases h
  · simp only [keyXY, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

instance : Finite (W C).Point := Finite.of_injective _ keyXY_injective

/-- A point as its `x` and the parity of its `y`. -/
def key : (W C).Point → Option (ZMod C.p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val % 2 = 1))

theorem key_injective (hp2 : C.p ≠ 2) : Function.Injective (key (C := C)) := by
  rintro (_ | ⟨x1, y1, h1⟩) (_ | ⟨x2, y2, h2⟩) h
  · rfl
  · cases h
  · cases h
  · simp only [key, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, hs⟩ := h
    have e1 := (equation_iff _ _).1 h1.1
    have e2 := (equation_iff _ _).1 h2.1
    simp only [W_a₁, W_a₂, W_a₃, W_a₄, W_a₆] at e1 e2
    have hm : (y1 - y2) * (y1 + y2) = 0 := by linear_combination e1 - e2
    have hy : y1 = y2 := by
      rcases mul_eq_zero.1 hm with h0 | h0
      · linear_combination h0
      · by_cases hy2 : y2 = 0
        · rw [hy2] at h0 ⊢; linear_combination h0
        · exfalso
          have hneg : y1 = -y2 := by linear_combination h0
          have : NeZero y2 := ⟨hy2⟩
          rw [hneg, ZMod.val_neg_of_ne_zero] at hs
          have hv : 0 < y2.val := ZMod.val_pos.2 hy2
          have hlt := ZMod.val_lt y2
          have hodd : C.p % 2 = 1 :=
            Nat.odd_iff.1 ((Fact.out : Nat.Prime C.p).odd_of_ne_two hp2)
          by_cases hpar : y2.val % 2 = 1 <;> simp only [hpar, decide_true, decide_false,
            decide_eq_true_eq, decide_eq_false_iff_not] at hs <;> omega
    subst hy
    rfl

/-- **`#E(F_p) ≤ 2 p + 1`.** -/
theorem card_le (hp2 : C.p ≠ 2) : Nat.card (W C).Point ≤ 2 * C.p + 1 := by
  have h := Nat.card_le_card_of_injective key (key_injective hp2)
  rw [Nat.card_congr (Equiv.optionEquivSumPUnit.{0} (ZMod C.p × Bool)), Nat.card_sum, Nat.card_prod,
    Nat.card_zmod, Nat.card_unique (α := PUnit.{1}), Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool] at h
  omega

open Dsig.Curves.OrderCert

/-- A residue `c0 + c1 X + c2 X²` evaluated at `x`. -/
def evalRes (x : ZMod C.p) (A : Res) : ZMod C.p := A.1 + A.2.1 * x + A.2.2 * x ^ 2

theorem cast_neg_mod (a : ℕ) : ((C.p - a % C.p : ℕ) : ZMod C.p) = -a := by
  rw [Nat.cast_sub (Nat.mod_lt _ p_pos).le, ZMod.natCast_self, ZMod.natCast_mod]
  ring

theorem eval_qmul {x : ZMod C.p} (hx : x ^ 3 + C.a * x + C.b = 0) (A B : Res) :
    evalRes x (qmul C A B) = evalRes x A * evalRes x B := by
  simp only [evalRes, qmul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, cast_neg_mod]
  linear_combination (-(((A.2.1 : ZMod C.p) * B.2.2 + (A.2.2 : ZMod C.p) * B.2.1) +
    (A.2.2 : ZMod C.p) * B.2.2 * x)) * hx

theorem eval_qpow {x : ZMod C.p} (hx : x ^ 3 + C.a * x + C.b = 0) :
    ∀ fuel e base acc, e < 2 ^ fuel →
      evalRes x (qpow C fuel e base acc) = evalRes x acc * evalRes x base ^ e
  | 0, e, _, _, he => by
    rw [Nat.pow_zero, Nat.lt_one_iff] at he
    subst he
    simp [qpow]
  | fuel + 1, e, base, acc, he => by
    rw [qpow]
    split
    · next h0 => subst h0; simp
    · rw [eval_qpow hx fuel (e / 2) _ _ (by rw [Nat.pow_succ] at he; omega), eval_qmul hx]
      have he2 := Nat.div_add_mod e 2
      rcases Nat.mod_two_eq_zero_or_one e with h | h
      · simp only [h, zero_ne_one, ↓reduceIte]
        conv_rhs => rw [← he2, h, Nat.add_zero, pow_mul]
        ring
      · simp only [h, ↓reduceIte, eval_qmul hx]
        conv_rhs => rw [← he2, h, pow_add, pow_mul]
        ring

/-- **A `NoRootCert` rules out a root of `x³ + a x + b`.** -/
theorem no_root (hp257 : C.p < 2 ^ 257) {u : Res} (hc : NoRootCert C u = true) (x : ZMod C.p) :
    x ^ 3 + C.a * x + C.b ≠ 0 := by
  intro hx
  unfold NoRootCert at hc
  have h := congrArg (evalRes x) (beq_iff_eq.1 hc)
  rw [eval_qmul hx] at h
  have hf : evalRes x (frob C) = x ^ C.p := by
    rw [frob, eval_qpow hx _ _ _ _ hp257]
    simp [evalRes]
  have hD : evalRes x ((frob C).1, ((frob C).2.1 + C.p - 1) % C.p, (frob C).2.2) =
      evalRes x (frob C) - x := by
    have h1 : 1 ≤ (frob C).2.1 + C.p := le_add_left (Nat.one_le_iff_ne_zero.2 p_pos.ne')
    simp only [evalRes, ZMod.natCast_mod, Nat.cast_sub h1, Nat.cast_add, ZMod.natCast_self,
      Nat.cast_one]
    ring
  rw [hD, hf, ZMod.pow_card, sub_self, mul_zero] at h
  simp [evalRes] at h

/-- **Every point is killed by `n`**, when `G` has prime order `n`, `2 p + 1 < 3 n` and
`x³ + a x + b` has no root: `n ∣ #E ≤ 2 p + 1 < 3 n`, and `#E = 2 n` would give a point of order
two, `(x, 0)` with `x³ + a x + b = 0`. -/
theorem nsmul_eq_zero (hp2 : C.p ≠ 2) {n : ℕ} (hn : Nat.Prime n) {G : (W C).Point}
    (hG : n • G = 0) (hG0 : G ≠ 0) (hcard : 2 * C.p + 1 < 3 * n)
    (hroot : ∀ x : ZMod C.p, x ^ 3 + C.a * x + C.b ≠ 0) (X : (W C).Point) : n • X = 0 := by
  have := Fact.mk hn
  have hdvd : n ∣ Nat.card (W C).Point := addOrderOf_eq_prime hG hG0 ▸ addOrderOf_dvd_natCard G
  have hle := card_le hp2
  have hpos : 0 < Nat.card (W C).Point := Nat.card_pos
  obtain ⟨m, hm⟩ := hdvd
  have hm3 : m < 3 := Nat.lt_of_mul_lt_mul_left (a := n) (by omega)
  have hm0 : m ≠ 0 := by rintro rfl; omega
  have hN : Nat.card (W C).Point = n := by
    rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
    · simpa using hm
    · exfalso
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨Y, hY⟩ := exists_prime_addOrderOf_dvd_card' 2 (hm ▸ dvd_mul_left 2 n)
      have hY2 : 2 • Y = 0 := hY ▸ addOrderOf_nsmul_eq_zero Y
      rcases Y with _ | ⟨x, y, h⟩
      · rw [Point.zero_def.symm, addOrderOf_zero] at hY; omega
      · have hy : y = (W C).negY x y := by
          by_contra hy
          rw [two_nsmul, Point.add_self_of_Y_ne hy] at hY2
          exact Point.some_ne_zero _ hY2
        simp only [negY, W_a₁, W_a₃] at hy
        have hy0 : y = 0 := by
          rcases mul_eq_zero.1 (show (2 : ZMod C.p) * y = 0 by linear_combination hy) with h2 | h2
          · exact absurd h2 (two_ne_zero_of_odd hp2)
          · exact h2
        have e := (equation_iff _ _).1 h.1
        simp only [W_a₁, W_a₂, W_a₃, W_a₄, W_a₆, hy0] at e
        exact hroot x (by linear_combination -e)
  have := addOrderOf_dvd_natCard X
  rw [hN] at this
  exact addOrderOf_dvd_iff_nsmul_eq_zero.1 this

end Order

/-! ## ECDSA from the group relation -/

section Ecdsa

variable {C : Curve} [Fact (Nat.Prime C.p)]

/-- **Soundness of the complete formulas' 3-MSM.** For points `G`, `Q`, `R` of the curve and
scalars below `2^256`, if the projective `e G + r Q - s R` the complete formulas `F` compute
(`Dsig.Curves.Weierstrass.msm3`) has `Z = 0`, then `e • G + r • Q = s • R` in the group.
`msmSound_of_law` (`DsigReal.WeierstrassMsm`) proves it when `F` is a complete law on a curve
with no point of order two (RCB16 Theorem 1); `DsigReal.P256Group.msmSound` and
`DsigReal.Secp256k1Group.msmSound` for the two ECDSA curves. -/
def MsmSound {q : ℕ} [NeZero q] (F : Dsig.Curves.Weierstrass.Formulas q) : Prop :=
  ∀ (G Q R : (W C).Point) (g q' r' : ℕ × ℕ) (e r s : ℕ), e < 2 ^ 256 → r < 2 ^ 256 → s < 2 ^ 256 →
    toPt C G = some g → toPt C Q = some q' → toPt C R = some r' →
    (Dsig.Curves.Weierstrass.msm3 F g q' r' e r s).Z = 0 → e • G + r • Q = s • R

theorem mod_nsmul {n : ℕ} {X : (W C).Point} (hX : n • X = 0) (k : ℕ) : (k % n) • X = k • X := by
  conv_rhs => rw [← Nat.mod_add_div k n, add_nsmul, mul_comm, mul_smul, hX, nsmul_zero, add_zero]

theorem invMod_mul {s n : ℕ} (hn : Nat.Prime n) (h1 : 1 ≤ s) (h2 : s < n) :
    s * invMod s n % n = 1 := by
  have := Fact.mk hn
  have hs0 : (s : ZMod n) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact absurd (Nat.le_of_dvd h1 hd) (by omega)
  have e : ((s * ((s : ZMod n)⁻¹).val : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ hs0]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hn.one_lt] at e
  exact invMod_spec hn.one_lt e

/-- **The signature's `R`**: from `e • G + r • Q = s • R`, `s ∈ [1, n)` and `n` killing every point,
`(e s⁻¹ mod n) • G + (r s⁻¹ mod n) • Q = R`. -/
theorem sig_eq {n : ℕ} (hn : Nat.Prime n) (hall : ∀ X : (W C).Point, n • X = 0)
    {G Q R : (W C).Point} {e r s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n) (h : e • G + r • Q = s • R) :
    (e * invMod s n % n) • G + (r * invMod s n % n) • Q = R := by
  have hw := invMod_mul hn hs1 hsn
  rw [mod_nsmul (hall G), mod_nsmul (hall Q), mul_comm e, mul_comm r, mul_smul, mul_smul, ← nsmul_add,
    h, smul_smul, mul_comm, ← mod_nsmul (hall R), hw, one_smul]

/-- **The recovered key**: from `e • G + r • Q = s • R`, `r ∈ [1, n)` and `n` killing every point,
`((n - e r⁻¹ mod n) mod n) • G + (s r⁻¹ mod n) • R = Q`. -/
theorem recover_eq {n : ℕ} (hn : Nat.Prime n) (hall : ∀ X : (W C).Point, n • X = 0)
    {G Q R : (W C).Point} {e r s : ℕ} (hr1 : 1 ≤ r) (hrn : r < n) (h : e • G + r • Q = s • R) :
    ((n - e * invMod r n % n) % n) • G + (s * invMod r n % n) • R = Q := by
  have hw := invMod_mul hn hr1 hrn
  have hQ : Q = (s * invMod r n % n) • R - (e * invMod r n % n) • G := by
    rw [mod_nsmul (hall R), mod_nsmul (hall G)]
    have hq : (r * invMod r n % n) • Q = Q := by rw [hw, one_smul]
    rw [← hq, mod_nsmul (hall Q), mul_comm r, mul_comm s, mul_comm e, mul_smul, mul_smul, mul_smul,
      ← nsmul_sub, ← h, add_sub_cancel_left]
  have hm : e * invMod r n % n < n := Nat.mod_lt _ hn.pos
  have hsum : ((n - e * invMod r n % n) % n) • G + (e * invMod r n % n) • G = 0 := by
    rw [← add_nsmul, ← mod_nsmul (hall G)]
    by_cases h0 : e * invMod r n % n = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod, zero_nsmul]
    · rw [Nat.mod_eq_of_lt (by omega : n - e * invMod r n % n < n), Nat.sub_add_cancel hm.le,
        Nat.mod_self, zero_nsmul]
  rw [eq_neg_of_add_eq_zero_left hsum, hQ]
  abel

end Ecdsa

end DsigReal.Weierstrass
