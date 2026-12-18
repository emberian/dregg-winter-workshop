import DsigReal.Ed.Group
import Dsig.Curves.EdOrder
import Dsig.Curves.EllPrime
import Mathlib.FieldTheory.Finite.Basic

/-!
# `DsigReal.EdGroup` — the group law of edwards25519, as the circuits use it

`groupLaw : Dsig.Curves.EdGroup.GroupLaw`. The affine law `Dsig.Curves.EdGroup.add` on `Fin p`
(inverses `x^(p-2)` by `Nat.powMod`) is read over `ZMod p` by `toZ`, a ring map injective on
`Fin p` (`tA_add`: `add` is `DsigReal.Ed.eAdd` for `d = dNat`). With `d` not a square (Euler,
`Dsig.Curves.EdOrder.d_euler`) and `-1` a square (`sqrtm1_sq`), `DsigReal.Ed` gives:

* the group axioms (`eAdd_on`, `eAdd_assoc`, `eAdd_comm`, `eAdd_zero_left`, `eAdd_neg_left`),
  through the injective homomorphism into Mathlib's Weierstrass group;
* `add_repr`, `dbl_repr`: the extended-coordinate formulas `Edwards.edAdd` and `Edwards.edDbl`
  (with `2 d` as `d2Nat`) of representatives represent the affine sum (`DsigReal.Ed.add_proj`,
  `dbl_proj`: the output `Z` is `4 Z₁² Z₂² (1 - t)(1 + t)`, nonzero by completeness);
* `base_ell`: `ℓ B = 0`, from the kernel-evaluated double-and-add `Dsig.Curves.EdOrder.base_ell`
  over the same formulas (`smulAux_repr`);
* `order`: every curve point is killed by `8 ℓ`: at most `2 p < 16 ℓ` points (`card_le`: a point is
  its `y` and the parity of its `x`), `B` of prime order `ℓ` (`Dsig.Curves.EllPrime.ell_prime`) and
  `T₈` of order `8` (`x₈² + y₈² = 0`).
-/

namespace DsigReal.EdGroup

open Dsig.Curves Dsig.Curves.Fp25519 Dsig.Curves.Edwards Dsig.Curves.Verify Dsig.Curves.EdGroup
  DsigReal.Ed

instance : Fact (Nat.Prime p) :=
  ⟨Nat.prime_def.2 ⟨Dsig.Sidecar.Prime.p25519_prime.1, Dsig.Sidecar.Prime.p25519_prime.2⟩⟩

/-- An element of `Fin p` as an element of `ZMod p`. -/
def toZ (x : F) : ZMod p := (x.val : ZMod p)

theorem toZ_add (a b : F) : toZ (a + b) = toZ a + toZ b := by
  simp [toZ, Fin.val_add, ZMod.natCast_mod]

theorem toZ_mul (a b : F) : toZ (a * b) = toZ a * toZ b := by
  simp [toZ, Fin.val_mul, ZMod.natCast_mod]

theorem toZ_sub (a b : F) : toZ (a - b) = toZ a - toZ b := by
  simp only [toZ, Fin.sub_def, ZMod.natCast_mod]
  rw [Nat.cast_add, Nat.cast_sub b.isLt.le, ZMod.natCast_self]
  ring

theorem toZ_neg (a : F) : toZ (-a) = -toZ a := by
  rw [show -a = 0 - a from (zero_sub a).symm, toZ_sub, show toZ (0 : F) = 0 by simp [toZ], zero_sub]

theorem toZ_ofNat (n : ℕ) : toZ (Fin.ofNat p n) = (n : ZMod p) := by
  simp [toZ, Fin.ofNat, ZMod.natCast_mod]

theorem toZ_zero : toZ (0 : F) = 0 := by simp [toZ]

theorem toZ_one : toZ (1 : F) = 1 := by
  rw [show (1 : F) = Fin.ofNat p 1 from rfl, toZ_ofNat, Nat.cast_one]

theorem toZ_inj {a b : F} (h : toZ a = toZ b) : a = b := by
  unfold toZ at h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h
  exact Fin.ext h

theorem toZ_eq_iff {a b : F} : a = b ↔ toZ a = toZ b := ⟨fun h => h ▸ rfl, toZ_inj⟩

theorem toZ_ne_zero {a : F} : a ≠ 0 ↔ toZ a ≠ 0 := by rw [Ne, Ne, toZ_eq_iff, toZ_zero]

theorem two_le_p : 2 < p := by decide

theorem pow_sub_two (a : ZMod p) : a ^ (p - 2) = a⁻¹ := by
  by_cases ha : a = 0
  · rw [ha, inv_zero, zero_pow (by have := two_le_p; omega)]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show p - 2 + 1 = p - 1 by have := two_le_p; omega]
    exact ZMod.pow_card_sub_one_eq_one ha

theorem toZ_finv (x : F) : toZ (finv x) = (toZ x)⁻¹ := by
  rw [finv, toZ_ofNat, Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow]
  exact pow_sub_two _

/-- `d` in `ZMod p`. -/
def dZ : ZMod p := (dNat : ZMod p)

theorem toZ_dF : toZ dF = dZ := toZ_ofNat _

theorem toZ_d2 : toZ (Fin.ofNat p d2Nat) = 2 * dZ := by
  rw [toZ_ofNat, dZ, show d2Nat = 2 * dNat % p by decide, ZMod.natCast_mod]
  push_cast; rfl

theorem natCast_sub_one : ((p - 1 : ℕ) : ZMod p) = -1 := by
  rw [Nat.cast_sub (by have := two_le_p; omega), ZMod.natCast_self]; ring

theorem two_ne : (2 : ZMod p) ≠ 0 := by
  intro h0
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
  rw [ZMod.natCast_eq_zero_iff] at this
  exact absurd (Nat.le_of_dvd (by norm_num) this) (by have := two_le_p; omega)

theorem d_pow {k : ℕ} (hk : Nat.powMod dNat k p = p - 1) : dZ ^ k = -1 := by
  rw [Nat.powMod_def] at hk
  have h2 : ((dNat ^ k % p : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by rw [hk]
  rw [ZMod.natCast_mod, Nat.cast_pow] at h2
  rw [dZ, h2, natCast_sub_one]

theorem half_ne : (p - 1) / 2 ≠ 0 := by decide

theorem two_half : 2 * ((p - 1) / 2) = p - 1 := by decide

theorem d_nsq (s : ZMod p) : s * s ≠ dZ := by
  intro hs
  have he := d_pow Dsig.Curves.EdOrder.d_euler
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hs
    rw [← hs, zero_pow half_ne] at he
    exact one_ne_zero (neg_eq_zero.1 he.symm)
  rw [← hs, ← sq, ← pow_mul, two_half, ZMod.pow_card_sub_one_eq_one hs0] at he
  exact two_ne (by linear_combination he)

theorem sqrtm1_ok : ∃ s : ZMod p, s * s = -1 := by
  refine ⟨(Dsig.Curves.EdOrder.sqrtm1 : ZMod p), ?_⟩
  have h2 : ((Dsig.Curves.EdOrder.sqrtm1 * Dsig.Curves.EdOrder.sqrtm1 % p : ℕ) : ZMod p) =
      ((p - 1 : ℕ) : ZMod p) := by rw [Dsig.Curves.EdOrder.sqrtm1_sq]
  rw [ZMod.natCast_mod, Nat.cast_mul] at h2
  rw [h2, natCast_sub_one]

/-- `d` is not a square and `-1` is one. -/
theorem params : Params dZ := ⟨two_ne, d_nsq, sqrtm1_ok⟩

/-- An affine point of `Fin p` as one of `ZMod p`. -/
def tA (a : Aff) : ZMod p × ZMod p := (toZ a.1, toZ a.2)

theorem tA_injective {a b : Aff} (h : tA a = tA b) : a = b := by
  simp only [tA, Prod.mk.injEq] at h
  exact Prod.ext (toZ_inj h.1) (toZ_inj h.2)

theorem onC_iff (a : Aff) : onC a ↔ OnE dZ (tA a).1 (tA a).2 := by
  unfold onC OnCurve OnE tA
  rw [toZ_eq_iff]
  simp only [toZ_sub, toZ_add, toZ_mul, toZ_one, toZ_zero, toZ_ofNat, dZ]
  constructor <;> intro h <;> linear_combination h

theorem tA_add (a b : Aff) : tA (add a b) = eAdd dZ (tA a) (tA b) := by
  simp only [add, tA, eAdd, dF, toZ_mul, toZ_add, toZ_sub, toZ_finv, toZ_one, toZ_ofNat, div_eq_mul_inv]
  rfl

theorem tA_zero : tA zero = (0, 1) := by simp [tA, zero, toZ_zero, toZ_one]

theorem tA_nsmul (a : Aff) : ∀ n, tA (nsmul n a) = eNsmul dZ n (tA a)
  | 0 => tA_zero
  | n + 1 => by rw [nsmul, tA_add, tA_nsmul a n, eNsmul]

theorem eq_zero_iff (a : Aff) : a = zero ↔ tA a = (0, 1) :=
  ⟨fun h => h ▸ tA_zero, fun h => tA_injective (h.trans tA_zero.symm)⟩

/-! ## The group axioms -/

theorem add_on (a b : Aff) (ha : onC a) (hb : onC b) : onC (add a b) := by
  rw [onC_iff] at *; rw [tA_add]; exact eAdd_on params ha hb

theorem add_assoc' (a b c : Aff) (ha : onC a) (hb : onC b) (hc : onC c) :
    add (add a b) c = add a (add b c) := by
  rw [onC_iff] at ha hb hc
  exact tA_injective (by simp only [tA_add]; exact eAdd_assoc params ha hb hc)

theorem add_comm' (a b : Aff) : add a b = add b a :=
  tA_injective (by rw [tA_add, tA_add, eAdd_comm])

theorem zero_add' (a : Aff) : add zero a = a :=
  tA_injective (by rw [tA_add, tA_zero, eAdd_zero_left])

theorem neg_add' (a : Aff) (ha : onC a) : add (neg a) a = zero := by
  rw [onC_iff] at ha
  refine tA_injective ?_
  rw [tA_add, tA_zero, show tA (neg a) = (-(tA a).1, (tA a).2) by
    simp only [tA, neg, zero_sub, toZ_neg]]
  exact eAdd_neg_left params ha

theorem nsmul_add (a : Aff) (ha : onC a) (m n : ℕ) : nsmul (m + n) a = add (nsmul m a) (nsmul n a) := by
  rw [onC_iff] at ha
  exact tA_injective (by rw [tA_add, tA_nsmul, tA_nsmul, tA_nsmul, eNsmul_add params ha])

theorem nsmul_on (a : Aff) (ha : onC a) (n : ℕ) : onC (nsmul n a) := by
  rw [onC_iff] at *; rw [tA_nsmul]; exact eNsmul_on params ha n

/-! ## Extended coordinates -/

section Proj

variable {K : Type*} [Field K] {d : K}

/-- **`edAdd` over a field**: for representatives of curve points, the output `(E F, G H, F G, E H)`
of RFC 8032's addition (`C = T₁ T₂ · 2 d`) represents the affine sum. -/
theorem add_proj (h : Params d) {x1 y1 x2 y2 X1 Y1 Z1 T1 X2 Y2 Z2 T2 : K} (c1 : OnE d x1 y1)
    (c2 : OnE d x2 y2) (hZ1 : Z1 ≠ 0) (hX1 : X1 = x1 * Z1) (hY1 : Y1 = y1 * Z1)
    (hT1 : T1 * Z1 = X1 * Y1) (hZ2 : Z2 ≠ 0) (hX2 : X2 = x2 * Z2) (hY2 : Y2 = y2 * Z2)
    (hT2 : T2 * Z2 = X2 * Y2) :
    let E := (Y1 + X1) * (Y2 + X2) - (Y1 - X1) * (Y2 - X2)
    let F := Z1 * Z2 + Z1 * Z2 - T1 * T2 * (2 * d)
    let G := Z1 * Z2 + Z1 * Z2 + T1 * T2 * (2 * d)
    let H := (Y1 + X1) * (Y2 + X2) + (Y1 - X1) * (Y2 - X2)
    F * G ≠ 0 ∧ E * F = (eAdd d (x1, y1) (x2, y2)).1 * (F * G) ∧
      G * H = (eAdd d (x1, y1) (x2, y2)).2 * (F * G) ∧ E * H * (F * G) = E * F * (G * H) := by
  intro E F G H
  obtain ⟨hp, hm⟩ := complete h c1 c2
  have t1 : T1 = x1 * y1 * Z1 := mul_right_cancel₀ hZ1 (by rw [hT1, hX1, hY1]; ring)
  have t2 : T2 = x2 * y2 * Z2 := mul_right_cancel₀ hZ2 (by rw [hT2, hX2, hY2]; ring)
  have hF : F = 2 * Z1 * Z2 * (1 - d * x1 * x2 * y1 * y2) := by
    simp only [F]; rw [t1, t2]; ring
  have hG : G = 2 * Z1 * Z2 * (1 + d * x1 * x2 * y1 * y2) := by
    simp only [G]; rw [t1, t2]; ring
  have hE : E = 2 * Z1 * Z2 * (x1 * y2 + y1 * x2) := by simp only [E]; rw [hX1, hY1, hX2, hY2]; ring
  have hH : H = 2 * Z1 * Z2 * (y1 * y2 + x1 * x2) := by simp only [H]; rw [hX1, hY1, hX2, hY2]; ring
  have two := h.two
  refine ⟨?_, ?_, ?_, by ring⟩
  · rw [hF, hG]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two hZ1) hZ2) hm)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two hZ1) hZ2) hp)
  · rw [hE, hF, hG]; simp only [eAdd]
    generalize d * x1 * x2 * y1 * y2 = t at hp hm ⊢
    field_simp
  · rw [hH, hF, hG]; simp only [eAdd]
    generalize d * x1 * x2 * y1 * y2 = t at hp hm ⊢
    field_simp

/-- **`edDbl` over a field**: for a representative of a curve point, the output of `dbl-2008-hwcd`
(`a = -1`) represents the affine double. -/
theorem dbl_proj (h : Params d) {x y X Y Z : K} (c : OnE d x y) (hZ : Z ≠ 0) (hX : X = x * Z)
    (hY : Y = y * Z) :
    let E := X * X + Y * Y - (X + Y) * (X + Y)
    let F := Z * Z + Z * Z + (X * X - Y * Y)
    let G := X * X - Y * Y
    let H := X * X + Y * Y
    F * G ≠ 0 ∧ E * F = (eAdd d (x, y) (x, y)).1 * (F * G) ∧
      G * H = (eAdd d (x, y) (x, y)).2 * (F * G) ∧ E * H * (F * G) = E * F * (G * H) := by
  intro E F G H
  obtain ⟨hp, hm⟩ := complete h c c
  unfold OnE at c
  have hF : F = Z ^ 2 * (1 - d * x * x * y * y) := by
    simp only [F]; rw [hX, hY]; linear_combination (-Z ^ 2) * c
  have hG : G = -(Z ^ 2 * (1 + d * x * x * y * y)) := by
    simp only [G]; rw [hX, hY]; linear_combination (-Z ^ 2) * c
  have hE : E = -(2 * x * y * Z ^ 2) := by simp only [E]; rw [hX, hY]; ring
  have hH : H = (x * x + y * y) * Z ^ 2 := by simp only [H]; rw [hX, hY]; ring
  refine ⟨?_, ?_, ?_, by ring⟩
  · rw [hF, hG]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hZ) hm) (neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 hZ) hp))
  · rw [hE, hF, hG]; simp only [eAdd]
    generalize d * x * x * y * y = t at hp hm ⊢
    field_simp
    ring
  · rw [hH, hF, hG]; simp only [eAdd]
    generalize d * x * x * y * y = t at hp hm ⊢
    field_simp
    ring

end Proj

theorem repr_iff (P : Pt) (a : Aff) : Dsig.Curves.EdGroup.Repr P a ↔ toZ P.Z ≠ 0 ∧ toZ P.X = (tA a).1 * toZ P.Z ∧
    toZ P.Y = (tA a).2 * toZ P.Z ∧ toZ P.T * toZ P.Z = toZ P.X * toZ P.Y := by
  unfold Dsig.Curves.EdGroup.Repr tA
  rw [toZ_ne_zero, toZ_eq_iff, toZ_eq_iff (a := P.Y), toZ_eq_iff (a := P.T * P.Z)]
  simp only [toZ_mul]

theorem add_repr (P Q : Pt) (a b : Aff) (ha : onC a) (hb : onC b) (hP : Dsig.Curves.EdGroup.Repr P a) (hQ : Dsig.Curves.EdGroup.Repr Q b) :
    Dsig.Curves.EdGroup.Repr (edAdd P Q) (add a b) := by
  rw [onC_iff] at ha hb
  rw [repr_iff] at hP hQ ⊢
  obtain ⟨z1, x1, y1, t1⟩ := hP
  obtain ⟨z2, x2, y2, t2⟩ := hQ
  obtain ⟨hz, hx, hy, ht⟩ := add_proj params ha hb z1 x1 y1 t1 z2 x2 y2 t2
  rw [tA_add]
  simp only [edAdd, toZ_mul, toZ_add, toZ_sub, toZ_d2]
  exact ⟨hz, hx, hy, ht⟩

theorem dbl_repr (P : Pt) (a : Aff) (ha : onC a) (hP : Dsig.Curves.EdGroup.Repr P a) : Dsig.Curves.EdGroup.Repr (edDbl P) (add a a) := by
  rw [onC_iff] at ha
  rw [repr_iff] at hP ⊢
  obtain ⟨z1, x1, y1, -⟩ := hP
  obtain ⟨hz, hx, hy, ht⟩ := dbl_proj params ha z1 x1 y1
  rw [tA_add]
  simp only [edDbl, toZ_mul, toZ_add, toZ_sub]
  exact ⟨hz, hx, hy, ht⟩

/-! ## The order -/

/-- The base point `B`. -/
def Baff : Aff := (Fin.ofNat p bxNat, Fin.ofNat p byNat)

theorem base_on : onC Baff := Dsig.Curves.EdOrder.base_onCurve

theorem repr_B : Dsig.Curves.EdGroup.Repr Bpt Baff := by
  refine ⟨by decide, by simp [Bpt, Baff], by simp [Bpt, Baff], ?_⟩
  simp only [Bpt, mul_one]
  decide +kernel

theorem repr_identity : Dsig.Curves.EdGroup.Repr Ladder.identity zero := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;> simp [Ladder.identity, zero]

/-- The double-and-add `smulAux` over the extended formulas represents `n B` for `n < 2^f`. -/
theorem smulAux_repr : ∀ (f n : ℕ), n < 2 ^ f →
    Dsig.Curves.EdGroup.Repr (Dsig.Curves.EdOrder.smulAux Bpt f n) (nsmul n Baff)
  | 0, n, hn => by
    rw [show n = 0 by simpa using hn]
    exact repr_identity
  | f + 1, n, hn => by
    obtain ⟨k, hk⟩ := Nat.even_or_odd' n
    have ih := smulAux_repr f k (by rcases hk with rfl | rfl <;> (rw [Nat.pow_succ] at hn; omega))
    have hd := dbl_repr _ _ (nsmul_on _ base_on _) ih
    rw [← nsmul_add _ base_on] at hd
    rcases hk with rfl | rfl
    · have h2 : 2 * k / 2 = k := by omega
      have h3 : ¬(2 * k % 2 = 1) := by omega
      simp only [Dsig.Curves.EdOrder.smulAux, h2, h3, ↓reduceIte]
      rwa [two_mul]
    · have h2 : (2 * k + 1) / 2 = k := by omega
      have h3 : (2 * k + 1) % 2 = 1 := by omega
      simp only [Dsig.Curves.EdOrder.smulAux, h2, h3, ↓reduceIte]
      rw [two_mul]
      exact add_repr _ _ _ _ (nsmul_on _ base_on _) base_on hd repr_B

theorem base_ell' : nsmul ellNat Baff = zero := by
  have hr := smulAux_repr 253 ellNat Dsig.Curves.EdOrder.ell_lt
  have hb := Dsig.Curves.EdOrder.base_ell
  generalize Dsig.Curves.EdOrder.smulAux Bpt 253 ellNat = P at hr hb
  simp only [Dsig.Curves.EdOrder.isIdent, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hb
  obtain ⟨⟨⟨hX, hY⟩, hZ⟩, -⟩ := hb
  obtain ⟨hz, hx, hy, -⟩ := hr
  have hZ' : P.Z ≠ 0 := fun h0 => hZ (by rw [h0]; rfl)
  have hX' : P.X = 0 := Fin.ext hX
  have hY' : P.Y = P.Z := Fin.ext hY
  rw [eq_zero_iff]
  rw [toZ_eq_iff, toZ_mul] at hx hy
  have hz' := toZ_ne_zero.1 hZ'
  rw [hX', toZ_zero] at hx
  rw [hY'] at hy
  simp only [tA, Prod.mk.injEq]
  constructor
  · exact ((mul_eq_zero.1 hx.symm).resolve_right hz')
  · exact mul_right_cancel₀ hz' (by rw [← hy, one_mul])

/-- The point `T₈` of order `8`. -/
def T8 : Aff := (Fin.ofNat p Dsig.Curves.EdOrder.x8, Fin.ofNat p Dsig.Curves.EdOrder.y8)

theorem ell_natPrime : Nat.Prime ellNat :=
  Nat.prime_def.2 ⟨Dsig.Curves.EllPrime.ell_prime.1, Dsig.Curves.EllPrime.ell_prime.2⟩

/-- **At most `2 p` curve points**: a point is its `y` and the parity of its `x`. -/
theorem card_le : Nat.card {a : ZMod p × ZMod p // OnE dZ a.1 a.2} ≤ 2 * p := by
  let key : {a : ZMod p × ZMod p // OnE dZ a.1 a.2} → ZMod p × Bool :=
    fun a => (a.1.2, decide (a.1.1.val % 2 = 1))
  have hinj : Function.Injective key := by
    rintro ⟨⟨x1, y1⟩, c1⟩ ⟨⟨x2, y2⟩, c2⟩ hk
    simp only [key, Prod.mk.injEq] at hk
    obtain ⟨hy, hs⟩ := hk
    subst hy
    change decide (x1.val % 2 = 1) = decide (x2.val % 2 = 1) at hs
    have hsq : (x1 - x2) * (x1 + x2) = 0 := by
      have : (x1 ^ 2 - x2 ^ 2) * (dZ * y1 ^ 2 + 1) = 0 := by
        unfold OnE at c1 c2; linear_combination c2 - c1
      linear_combination (mul_eq_zero.1 this).resolve_right (lc_ne params c1)
    rcases mul_eq_zero.1 hsq with h0 | h0
    · have : x1 = x2 := by linear_combination h0
      subst this; rfl
    · by_cases hx2 : x2 = 0
      · have : x1 = x2 := by linear_combination h0 - 2 * hx2
        subst this; rfl
      · exfalso
        have hneg : x1 = -x2 := by linear_combination h0
        have : NeZero x2 := ⟨hx2⟩
        rw [hneg, ZMod.val_neg_of_ne_zero] at hs
        have hv : 0 < x2.val := ZMod.val_pos.2 hx2
        have hlt := ZMod.val_lt x2
        have hodd : p % 2 = 1 := by decide
        by_cases hpar : x2.val % 2 = 1 <;> simp only [hpar, decide_true, decide_false,
          decide_eq_true_eq, decide_eq_false_iff_not] at hs <;> omega
  have h := Nat.card_le_card_of_injective key hinj
  rw [Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h
  omega

theorem order' (a : Aff) (ha : onC a) : nsmul (8 * ellNat) a = zero := by
  rw [onC_iff] at ha
  have cB := (onC_iff Baff).1 base_on
  have cT := (onC_iff T8).1 Dsig.Curves.EdOrder.t8_onCurve
  have hs : (tA T8).1 ^ 2 + (tA T8).2 ^ 2 = 0 := by
    have h2 : (((Dsig.Curves.EdOrder.x8 * Dsig.Curves.EdOrder.x8 + Dsig.Curves.EdOrder.y8 *
        Dsig.Curves.EdOrder.y8) % p : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by
      rw [Dsig.Curves.EdOrder.t8_sum]
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_zero] at h2
    simp only [tA, T8, toZ_ofNat]
    linear_combination h2
  obtain ⟨h4, h8⟩ := order_eight params cT hs
  have hB : eNsmul dZ ellNat (tA Baff) = (0, 1) := by
    rw [← tA_nsmul, base_ell', tA_zero]
  have hB1 : tA Baff ≠ (0, 1) := by
    intro h0
    have h1 := (Prod.mk.inj h0).1
    simp only [Baff, toZ_ofNat] at h1
    rw [ZMod.natCast_eq_zero_iff] at h1
    exact absurd (Nat.mod_eq_zero_of_dvd h1) (by decide)
  rw [eq_zero_iff, tA_nsmul]
  exact order_of_card params ell_natPrime (by decide) card_le Dsig.Curves.EdOrder.card_lt cB hB hB1
    cT h4 h8 ha

/-- **The group law of edwards25519** that batch verification of Ed25519 uses. -/
theorem groupLaw : GroupLaw where
  add_on := add_on
  add_assoc := add_assoc'
  add_comm a b _ _ := add_comm' a b
  zero_add a _ := zero_add' a
  neg_add := neg_add'
  add_repr := add_repr
  dbl_repr := dbl_repr
  order := order'
  base_ell := base_ell'

end DsigReal.EdGroup
