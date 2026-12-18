import DsigReal.Secp256k1Group
import DsigReal.JauneJacobian
import DsigReal.JauneMirror

/-!
# `DsigReal.Secp256k1Recover` — Jaune's `secp256k1.recover` agrees with Dsig's `ecrecover`

Jaune recovers a key by a joint double-and-add in Jacobian coordinates over its residues
`FieldElement p` (`Jaune.secp256k1.jointMul`), Dsig by the affine two-scalar ladder over `ℕ`
(`Dsig.Curves.Secp256k1.ecrecover`). Both are read in Mathlib's group of `y² = x³ + 7` over
`ZMod p` (`DsigReal.Weierstrass.W`):

* `ReprF A X`: the Jacobian triple of residues `A` is canonical and, read in `ZMod p`
  (`DsigReal.JauneMirror.mapJ`), represents the point `X` (`DsigReal.JauneJacobian.JRep`).
  `reprF_double`, `reprF_add`, `reprF_mixedAdd`, `reprF_ofAffine` carry it through Jaune's
  formulas (the mirror lemmas and RCB-free Jacobian identities of the two modules imported here).
* `reprF_loop`: after `f` steps, `jointMulLoop R G (R + G) f a b` represents
  `(a mod 2^f) • R + (b mod 2^f) • G`; `reprF_jointMul` for 256 steps.
-/

namespace DsigReal.Secp256k1Recover

open Jaune (FieldElement)
open Jaune.EllipticCurve (JacobianPoint Jacobian.double Jacobian.add Jacobian.mixedAdd
  Jacobian.ofAffine Jacobian.toAffine Jacobian.infinity Jacobian.isInfinity)
open DsigReal.JauneField DsigReal.JauneMirror DsigReal.JauneJacobian DsigReal.Weierstrass
open WeierstrassCurve WeierstrassCurve.Affine

set_option autoImplicit false

/-- secp256k1 over `ZMod p`, as `DsigReal.Secp256k1Group` uses it. -/
abbrev E : WeierstrassCurve.Affine (ZMod Dsig.Curves.Secp256k1.curve.p) := W Dsig.Curves.Secp256k1.curve

/-- Jaune's coordinate field. -/
abbrev Fp := FieldElement Jaune.secp256k1.prime

theorem hm : Jaune.secp256k1.prime = Dsig.Curves.Secp256k1.curve.p := by decide

instance : NeZero Jaune.secp256k1.prime := ⟨by decide⟩

theorem short : Short E :=
  ⟨rfl, rfl, rfl, Secp256k1Group.a₄_eq, two_ne_zero_of_odd (by decide), Secp256k1Group.noRoot⟩

/-- `A` is canonical and represents `X`. -/
def ReprF (A : JacobianPoint Fp) (X : E.Point) : Prop :=
  CanonJ A ∧ JRep E (mapJ Dsig.Curves.Secp256k1.curve.p A) X

/-- The affine point of residues `q` is canonical and is the finite point `X`. -/
def AffF (q : Jaune.secp256k1.Point) (X : E.Point) : Prop :=
  Canon q.x ∧ Canon q.y ∧ ∃ h : E.Nonsingular (fe Dsig.Curves.Secp256k1.curve.p q.x)
    (fe Dsig.Curves.Secp256k1.curve.p q.y), X = .some _ _ h

theorem reprF_congr {A : JacobianPoint Fp} {X Y : E.Point} (h : ReprF A X) (e : X = Y) :
    ReprF A Y := e ▸ h

theorem reprF_infinity : ReprF Jacobian.infinity 0 :=
  ⟨canonJ_infinity, by rw [map_infinity hm]; exact rep_infinity⟩

theorem reprF_double {A : JacobianPoint Fp} {X : E.Point} (h : ReprF A X) :
    ReprF (Jacobian.double A) (X + X) :=
  ⟨canonJ_double A, by rw [map_double hm h.1]; exact rep_double short h.2⟩

theorem reprF_add {A B : JacobianPoint Fp} {X Y : E.Point} (h : ReprF A X) (h' : ReprF B Y) :
    ReprF (Jacobian.add A B) (X + Y) :=
  ⟨canonJ_add h.1 h'.1, by rw [map_add hm h.1 h'.1]; exact rep_add short h.2 h'.2⟩

theorem reprF_mixedAdd {A : JacobianPoint Fp} {X : E.Point} (h : ReprF A X)
    {q : Jaune.secp256k1.Point} {Y : E.Point} (hq : AffF q Y) :
    ReprF (Jacobian.mixedAdd A q) (X + Y) := by
  obtain ⟨hx, hy, hns, rfl⟩ := hq
  exact ⟨canonJ_mixedAdd h.1 hx hy, by rw [map_mixedAdd hm h.1 hx hy]; exact rep_mixedAdd short h.2 hns⟩

theorem reprF_ofAffine {q : Jaune.secp256k1.Point} {Y : E.Point} (hq : AffF q Y) :
    ReprF (Jacobian.ofAffine q) Y := by
  obtain ⟨hx, hy, hns, rfl⟩ := hq
  exact ⟨canonJ_ofAffine hx hy, by rw [map_ofAffine hm hx hy]; exact rep_ofAffine short hns⟩

theorem mod_two_pow_succ (a f : ℕ) : a % 2 ^ (f + 1) = a % 2 + 2 * (a / 2 % 2 ^ f) := by
  rw [pow_succ', Nat.mod_mul]

/-- **The joint ladder.** After `f` steps from `R`, `G` and a representative of `R + G`, Jaune's
`jointMulLoop` holds a representative of `(a mod 2^f) • R + (b mod 2^f) • G`. -/
theorem reprF_loop {R G : Jaune.secp256k1.Point} {PR PG : E.Point} {rg : JacobianPoint Fp}
    (hR : AffF R PR) (hG : AffF G PG) (hrg : ReprF rg (PR + PG)) :
    ∀ f a b, ReprF (Jaune.secp256k1.jointMulLoop R G rg f a b)
      ((a % 2 ^ f) • PR + (b % 2 ^ f) • PG)
  | 0, a, b => by
    simp only [Jaune.secp256k1.jointMulLoop, pow_zero, Nat.mod_one]
    exact reprF_infinity
  | f + 1, a, b => by
    have hd := reprF_double (reprF_loop hR hG hrg f (a / 2) (b / 2))
    rw [Jaune.secp256k1.jointMulLoop, mod_two_pow_succ a f, mod_two_pow_succ b f]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      simp only [ha, hb, one_ne_zero, ↓reduceIte]
    · exact reprF_congr hd (by module)
    · exact reprF_congr (reprF_mixedAdd hd hG) (by module)
    · exact reprF_congr (reprF_mixedAdd hd hR) (by module)
    · exact reprF_congr (reprF_add hd hrg) (by module)

/-- **Jaune's joint multiplication** of `R` and `G` by scalars below `2^256` represents
`a • R + b • G`. -/
theorem reprF_jointMul {R G : Jaune.secp256k1.Point} {PR PG : E.Point} (hR : AffF R PR)
    (hG : AffF G PG) {a b : ℕ} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    ReprF (Jaune.secp256k1.jointMul R G a b) (a • PR + b • PG) := by
  have h := reprF_loop hR hG (reprF_add (reprF_ofAffine hR) (reprF_ofAffine hG)) 256 a b
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

/-! ## The scalars: Jaune's residues mod `n` are Dsig's `u₁`, `u₂` -/

theorem order_eq : Jaune.secp256k1.curveOrder = Dsig.Curves.Secp256k1.n := by decide

theorem order_prime : Nat.Prime Jaune.secp256k1.curveOrder := order_eq ▸ Secp256k1Group.n_natPrime

instance : NeZero Jaune.secp256k1.curveOrder := ⟨by decide⟩

theorem invMod_lt (a : ℕ) {m : ℕ} (hm : 0 < m) : Dsig.Emit.P256.invMod a m < m := by
  unfold Dsig.Emit.P256.invMod
  have h0 : (m : ℤ) ≠ 0 := by omega
  have := Int.emod_nonneg (Dsig.Emit.P256.xgcd m (a % m) 0 1).2 h0
  have := Int.emod_lt_of_pos (Dsig.Emit.P256.xgcd m (a % m) 0 1).2 (by omega : (0 : ℤ) < m)
  omega

/-- Jaune's inverse of `r` mod `n` is Dsig's `invMod r n`. -/
theorem inv_val {r : ℕ} (h1 : 0 < r) (h2 : r < Jaune.secp256k1.curveOrder) :
    (FieldElement.inv (FieldElement.ofNat r : FieldElement Jaune.secp256k1.curveOrder)).val =
      Dsig.Emit.P256.invMod r Jaune.secp256k1.curveOrder := by
  have hN := order_prime
  have hc : Canon (FieldElement.ofNat r : FieldElement Jaune.secp256k1.curveOrder) := canon_ofNat r
  have hi : Canon (FieldElement.inv (FieldElement.ofNat r : FieldElement Jaune.secp256k1.curveOrder)) :=
    canon_inv _
  have e1 : fe Jaune.secp256k1.curveOrder
      (FieldElement.inv (FieldElement.ofNat r : FieldElement Jaune.secp256k1.curveOrder)) =
        ((r : ℕ) : ZMod Jaune.secp256k1.curveOrder)⁻¹ := by
    rw [show FieldElement.inv (FieldElement.ofNat r) =
      (FieldElement.ofNat r : FieldElement Jaune.secp256k1.curveOrder)⁻¹ from rfl,
      fe_inv rfl hN hc, fe_ofNat rfl]
  have hw := invMod_mul hN h1 h2
  have e2 : ((Dsig.Emit.P256.invMod r Jaune.secp256k1.curveOrder : ℕ) :
      ZMod Jaune.secp256k1.curveOrder) = ((r : ℕ) : ZMod Jaune.secp256k1.curveOrder)⁻¹ := by
    have : ((r : ℕ) : ZMod Jaune.secp256k1.curveOrder) *
        (Dsig.Emit.P256.invMod r Jaune.secp256k1.curveOrder : ℕ) = 1 := by
      rw [← Nat.cast_mul, ← ZMod.natCast_mod, hw, Nat.cast_one]
    exact (ZMod.inv_eq_of_mul_eq_one _ _ _ this).symm
  rw [← e2, fe, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt (invMod_lt r hN.pos)] at e1
  exact e1

/-- Jaune's `r⁻¹ s mod n` is Dsig's `u₂ = s · invMod r n mod n`. -/
theorem rC_eq {r s : ℕ} (h1 : 0 < r) (h2 : r < Jaune.secp256k1.curveOrder)
    (hs : s < Jaune.secp256k1.curveOrder) :
    (FieldElement.inv (FieldElement.ofNat r : FieldElement Jaune.secp256k1.curveOrder) *
      (FieldElement.ofNat s : FieldElement Jaune.secp256k1.curveOrder) :
        FieldElement Jaune.secp256k1.curveOrder).val = s * Dsig.Emit.P256.invMod r Jaune.secp256k1.curveOrder %
        Jaune.secp256k1.curveOrder := by
  show ((FieldElement.inv (FieldElement.ofNat r : FieldElement Jaune.secp256k1.curveOrder)).val *
    (s % Jaune.secp256k1.curveOrder)) % Jaune.secp256k1.curveOrder = _
  rw [inv_val h1 h2, Nat.mod_eq_of_lt hs, Nat.mul_comm]

/-- Jaune's `-(r⁻¹ e) mod n` is Dsig's `u₁ = (n - e · invMod r n mod n) mod n`. -/
theorem gC_eq {r : ℕ} (e : ℕ) (h1 : 0 < r) (h2 : r < Jaune.secp256k1.curveOrder) :
    (FieldElement.neg (FieldElement.inv (FieldElement.ofNat r : FieldElement Jaune.secp256k1.curveOrder) *
      (FieldElement.ofNat e : FieldElement Jaune.secp256k1.curveOrder) :
        FieldElement Jaune.secp256k1.curveOrder)).val = (Jaune.secp256k1.curveOrder - e * Dsig.Emit.P256.invMod r
        Jaune.secp256k1.curveOrder % Jaune.secp256k1.curveOrder) % Jaune.secp256k1.curveOrder := by
  show (Jaune.secp256k1.curveOrder -
    ((FieldElement.inv (FieldElement.ofNat r : FieldElement Jaune.secp256k1.curveOrder)).val *
      (e % Jaune.secp256k1.curveOrder)) % Jaune.secp256k1.curveOrder) % Jaune.secp256k1.curveOrder = _
  rw [inv_val h1 h2, Nat.mul_mod_mod, Nat.mul_comm]

/-! ## The point `R`: Jaune's square root and parity are Dsig's `liftX` -/

/-- Jaune's `x³ + 7` at `x = r` is Dsig's `rhs r`. -/
theorem rhs_eq (r : ℕ) :
    (((FieldElement.ofNat r : Fp) * (FieldElement.ofNat r : Fp) * (FieldElement.ofNat r : Fp) + (7 : Fp) : Fp)).val =
      Dsig.Curves.Secp256k1.rhs r := by
  have h1 := canon_add ((FieldElement.ofNat r : Fp) * (FieldElement.ofNat r : Fp) *
    (FieldElement.ofNat r : Fp)) (7 : Fp)
  have h2 : Dsig.Curves.Secp256k1.rhs r < Jaune.secp256k1.prime := by
    rw [hm]; exact Nat.mod_lt _ (by decide)
  have e : fe Dsig.Curves.Secp256k1.curve.p
      ((FieldElement.ofNat r : Fp) * (FieldElement.ofNat r : Fp) * (FieldElement.ofNat r : Fp) + (7 : Fp)) =
        ((Dsig.Curves.Secp256k1.rhs r : ℕ) : ZMod Dsig.Curves.Secp256k1.curve.p) := by
    rw [fe_add hm, fe_mul hm, fe_mul hm, fe_ofNat hm, fe_lit hm]
    have ha : Dsig.Curves.Secp256k1.curve.a = 0 := rfl
    have hb : Dsig.Curves.Secp256k1.curve.b = 7 := rfl
    simp only [Dsig.Curves.Secp256k1.rhs, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, cast_mulP,
      ha, hb]
    push_cast; ring
  rw [fe, ZMod.natCast_eq_natCast_iff', ← hm, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at e
  exact e

/-- The `y` Jaune selects from the root `yFst` and the parity bit `v`, written as in
`Jaune.secp256k1.recover`. -/
def ysel (v : Bool) (yFst : Fp) : Fp :=
  if v = true then
    (if yFst.val % 2 = 0 then (FieldElement.neg yFst, yFst) else (yFst, FieldElement.neg yFst)).fst
  else (if yFst.val % 2 = 0 then (FieldElement.neg yFst, yFst) else (yFst, FieldElement.neg yFst)).snd

/-- **Jaune's lift of `r` is Dsig's.** When Dsig's `liftX r v` is `R₀`, Jaune's square root of
`r³ + 7` exists and the `y` it selects by `v` is `R₀`'s. -/
theorem lift_spec {r : ℕ} (v : Bool) {R₀ : ℕ × ℕ}
    (hl : Dsig.Curves.Secp256k1.liftX r v.toNat = some R₀) :
    ∃ yFst : Fp, Jaune.secp256k1.sqrt
        ((FieldElement.ofNat r : Fp) * (FieldElement.ofNat r : Fp) * (FieldElement.ofNat r : Fp) + (7 : Fp)) = some yFst ∧
      R₀ = (r, (ysel v yFst).val) := by
  have hp : Jaune.secp256k1.prime = Dsig.Curves.Secp256k1.p := by decide
  have hp1 : ¬ Jaune.secp256k1.prime ≤ 1 := by decide
  set c := Dsig.Curves.Secp256k1.rhs r with hc
  have hval := rhs_eq r
  rw [← hc] at hval
  set y := Nat.powMod c ((Dsig.Curves.Secp256k1.p + 1) / 4) Dsig.Curves.Secp256k1.p with hy
  have hylt : y < Jaune.secp256k1.prime := by
    rw [hy, Nat.powMod_def, hp]; exact Nat.mod_lt _ (by decide)
  have hyF : ((FieldElement.ofNat r : Fp) * (FieldElement.ofNat r : Fp) * (FieldElement.ofNat r : Fp) + (7 : Fp)) ^
      Jaune.secp256k1.sqrtExp = (⟨y⟩ : Fp) := by
    show (⟨Jaune.Nat.powMod _ _ _⟩ : Fp) = _
    rw [Jaune.Nat.powMod_eq, if_neg hp1, hval, hy, Nat.powMod_def, hp]
    rfl
  unfold Dsig.Curves.Secp256k1.liftX at hl
  simp only [← hc, ← hy] at hl
  by_cases hsq : y * y % Dsig.Curves.Secp256k1.p = c
  · rw [if_pos hsq] at hl
    have ext : ∀ a b : Fp, a.val = b.val → a = b := fun a b h => by cases a; cases b; simp_all
    refine ⟨⟨y⟩, ?_, ?_⟩
    · unfold Jaune.secp256k1.sqrt
      simp only [hyF]
      rw [if_pos (ext _ _ (by show y * y % Jaune.secp256k1.prime = _; rw [hval, hp, hsq]))]
    · have hpy : Dsig.Curves.Secp256k1.p = Jaune.secp256k1.prime := hp.symm
      have hneg : ∀ (h0 : y ≠ 0), (FieldElement.neg (⟨y⟩ : Fp)).val = Dsig.Curves.Secp256k1.p - y :=
        fun h0 => by
          show (Jaune.secp256k1.prime - y) % Jaune.secp256k1.prime = _
          rw [Nat.mod_eq_of_lt (by omega), hpy]
      cases v <;> rcases Nat.mod_two_eq_zero_or_one y with h2 | h2
      · rw [Bool.toNat_false, if_pos h2, Option.some.injEq] at hl
        rw [← hl]; simp only [ysel, h2, ↓reduceIte, Bool.false_eq_true]
      · have h0 : y ≠ 0 := by intro e; rw [e] at h2; simp at h2
        rw [Bool.toNat_false, if_neg (by omega), if_neg h0, Option.some.injEq] at hl
        rw [← hl]; simp only [ysel, h2, one_ne_zero, ↓reduceIte, Bool.false_eq_true]; rw [hneg h0]
      · rw [Bool.toNat_true, if_neg (by omega)] at hl
        by_cases h0 : y = 0
        · rw [if_pos h0] at hl; exact absurd hl (by simp)
        rw [if_neg h0, Option.some.injEq] at hl
        rw [← hl]; simp only [ysel, h2, ↓reduceIte]; rw [hneg h0]
      · rw [Bool.toNat_true, if_pos h2, Option.some.injEq] at hl
        rw [← hl]; simp only [ysel, h2, one_ne_zero, ↓reduceIte]
  · rw [if_neg hsq] at hl; exact absurd hl (by simp)

/-! ## The recovered key -/

/-- The address of an affine point of residues, as `Jaune.secp256k1.recover` hashes it. -/
def addr (P : Jaune.secp256k1.Point) : Option Jaune.Address :=
  Jaune.Bytes.toAddress? (List.drop 12
    (Jaune.Bytes.keccak ((Jaune.Nat.toU256 P.x.val).toBytes ++ (Jaune.Nat.toU256 P.y.val).toBytes)).toBytes)

theorem sqrt_spec {x y : Fp} (h : Jaune.secp256k1.sqrt x = some y) : y * y = x ∧ Canon y := by
  unfold Jaune.secp256k1.sqrt at h
  simp only at h
  split at h
  · cases h; exact ⟨‹_›, canon_pow _ _⟩
  · cases h

theorem fe_ysel_sq (v : Bool) {yF : Fp} (hc : Canon yF) :
    fe Dsig.Curves.Secp256k1.curve.p (ysel v yF) ^ 2 = fe Dsig.Curves.Secp256k1.curve.p yF ^ 2 := by
  unfold ysel
  cases v <;> by_cases h : yF.val % 2 = 0 <;>
    simp only [h, ↓reduceIte, Bool.false_eq_true] <;>
    (show fe _ (-yF) ^ 2 = _; rw [fe_neg hm hc, neg_sq])

theorem canon_ysel (v : Bool) {yF : Fp} (hc : Canon yF) : Canon (ysel v yF) := by
  unfold ysel
  cases v <;> by_cases h : yF.val % 2 = 0 <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;>
    first | exact hc | exact canon_neg yF

theorem affF_generator : AffF Jaune.secp256k1.generator Secp256k1Group.PG := by
  refine ⟨canon_ofNat _, canon_ofNat _, ?_⟩
  unfold Secp256k1Group.PG ofAff
  have ex : fe Dsig.Curves.Secp256k1.curve.p Jaune.secp256k1.generator.x =
      ((Dsig.Curves.Secp256k1.gx : ℕ) : ZMod _) := fe_ofNat hm _
  have ey : fe Dsig.Curves.Secp256k1.curve.p Jaune.secp256k1.generator.y =
      ((Dsig.Curves.Secp256k1.gy : ℕ) : ZMod _) := fe_ofNat hm _
  rw [ex, ey]
  exact ⟨_, rfl⟩

theorem canon_toAffine (A : JacobianPoint Fp) :
    Canon (Jacobian.toAffine A : Jaune.secp256k1.Point).x ∧
      Canon (Jacobian.toAffine A : Jaune.secp256k1.Point).y := by
  unfold Jacobian.toAffine
  split
  · exact ⟨canon_zero, canon_zero⟩
  · exact ⟨canon_mul _ _, canon_mul _ _⟩

theorem fe_val' {x : Fp} (hx : Canon x) : (fe Dsig.Curves.Secp256k1.curve.p x).val = x.val := by
  rw [fe, ZMod.val_natCast, ← hm, Nat.mod_eq_of_lt hx]

/-- The last step of `recover`: a representative of a finite point `(x, y)` is not at infinity and
normalizes to `(x, y)`, whose address is that of `Q = (x.val, y.val)`. -/
theorem finish {J : JacobianPoint Fp} {x y : ZMod Dsig.Curves.Secp256k1.curve.p}
    {hxy : E.Nonsingular x y} (hJ : ReprF J (.some x y hxy)) {Q : ℕ × ℕ} (hQ : (x.val, y.val) = Q) :
    (if Jacobian.isInfinity J = true then none else addr (Jacobian.toAffine J)) =
      Jaune.Bytes.toAddress? (List.drop 12
        (Jaune.Bytes.keccak ((Jaune.Nat.toU256 Q.1).toBytes ++ (Jaune.Nat.toU256 Q.2).toBytes)).toBytes) := by
  have hz : J.z ≠ 0 := fun e => hJ.2.1 ((zero_iff hm hJ.1.2.2).1 e)
  have hinf : Jacobian.isInfinity J = false := by
    unfold Jacobian.isInfinity; exact decide_eq_false hz
  have haff := map_toAffine (a := (0 : Fp)) (b := (7 : Fp)) hm hJ.1
  rw [toAffine_eq hJ.2] at haff
  obtain ⟨hcx, hcy⟩ := canon_toAffine J
  simp only [mapA, Jaune.EllipticCurve.mk.injEq] at haff
  rw [hinf, if_neg (by decide), ← hQ, ← haff.1, ← haff.2, fe_val' hcx, fe_val' hcy]
  rfl

/-- **Jaune's `secp256k1.recover` agrees with Dsig's `ecrecover`.** For `r, s ∈ [1, n)`, when
Dsig's `ecrecover e r s v` returns the key `Q`, Jaune's recovery from the digest `h`, `v`, `r`,
`s` returns the address of `Q`: the low 20 bytes of Keccak-256 of its 32-byte big-endian
coordinates. -/
theorem recoverAgrees (h r s : Jaune.U256) (v : Bool) (Q : ℕ × ℕ)
    (hr0 : 0 < r.toNat) (hrn : r.toNat < Jaune.secp256k1.curveOrder)
    (hs0 : 0 < s.toNat) (hsn : s.toNat < Jaune.secp256k1.curveOrder)
    (hQ : Dsig.Curves.Secp256k1.ecrecover h.toNat r.toNat s.toNat v.toNat = some Q) :
    Jaune.secp256k1.recover h v r s = Jaune.Bytes.toAddress? (List.drop 12
      (Jaune.Bytes.keccak ((Jaune.Nat.toU256 Q.1).toBytes ++ (Jaune.Nat.toU256 Q.2).toBytes)).toBytes) := by
  have hnN := order_eq
  have hnp : Jaune.secp256k1.curveOrder < Jaune.secp256k1.prime := by decide
  have hn256 : Jaune.secp256k1.curveOrder < 2 ^ 256 := by decide
  -- Dsig's side: `R₀ = liftX r v` and `Q = u₁ G + u₂ R₀`
  unfold Dsig.Curves.Secp256k1.ecrecover at hQ
  rw [if_pos ⟨hr0, hnN ▸ hrn, hs0, hnN ▸ hsn, Bool.toNat_lt v⟩] at hQ
  rcases hl : Dsig.Curves.Secp256k1.liftX r.toNat v.toNat with _ | R₀
  · rw [hl] at hQ; exact absurd hQ (by simp)
  rw [hl] at hQ
  simp only at hQ
  obtain ⟨yF, hsq, hR₀⟩ := lift_spec v hl
  obtain ⟨hyy, hcy⟩ := sqrt_spec hsq
  have hcs := canon_ysel v hcy
  -- `R` as a point of the curve
  have heq : E.Equation (fe Dsig.Curves.Secp256k1.curve.p (FieldElement.ofNat r.toNat : Fp))
      (fe Dsig.Curves.Secp256k1.curve.p (ysel v yF)) := by
    rw [equation_iff, fe_ysel_sq v hcy, sq, ← fe_mul hm, hyy, fe_add hm, fe_mul hm, fe_mul hm,
      fe_lit hm]
    have ha : Dsig.Curves.Secp256k1.curve.a = 0 := rfl
    have hb : Dsig.Curves.Secp256k1.curve.b = 7 := rfl
    simp only [E, W_a₁, W_a₂, W_a₃, W_a₄, W_a₆, ha, hb]
    push_cast; ring
  have hns := (equation_iff_nonsingular (W := E)).1 heq
  set PR : E.Point := .some _ _ hns with hPR
  have hRaff : AffF ⟨FieldElement.ofNat r.toNat, ysel v yF⟩ PR := ⟨canon_ofNat _, hcs, hns, rfl⟩
  have hrp : r.toNat < Jaune.secp256k1.prime := by omega
  have htoR : toPt Dsig.Curves.Secp256k1.curve PR = some R₀ := by
    rw [hR₀]
    simp only [hPR, toPt, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, fe_val' hcs⟩
    rw [fe_val' (canon_ofNat _)]
    exact Nat.mod_eq_of_lt hrp
  -- the scalars
  set w := Dsig.Emit.P256.invMod r.toNat Dsig.Curves.Secp256k1.n with hw
  set u₁ := (Dsig.Curves.Secp256k1.n - h.toNat * w % Dsig.Curves.Secp256k1.n) %
    Dsig.Curves.Secp256k1.n with hu₁
  set u₂ := s.toNat * w % Dsig.Curves.Secp256k1.n with hu₂
  have hu₁lt : u₁ < 2 ^ 256 := by
    rw [hu₁]; exact lt_trans (Nat.mod_lt _ (by rw [← hnN]; decide)) (hnN ▸ hn256)
  have hu₂lt : u₂ < 2 ^ 256 := by
    rw [hu₂]; exact lt_trans (Nat.mod_lt _ (by rw [← hnN]; decide)) (hnN ▸ hn256)
  -- Dsig's ladder gives `T = u₁ G + u₂ R`
  have hT : toPt Dsig.Curves.Secp256k1.curve (u₁ • Secp256k1Group.PG + u₂ • PR) = some Q := by
    rw [← hQ, ← Secp256k1Group.toPt_PG, ← htoR, pointAdd_toPt, shamir_eq 256 _ _ hu₁lt hu₂lt]
  -- Jaune's side
  unfold Jaune.secp256k1.recover
  rw [if_pos ⟨hr0, hrn⟩]
  simp only [bind, Option.bind]
  rw [hsq]
  dsimp only
  have hJ : ReprF (Jaune.secp256k1.jointMul ⟨FieldElement.ofNat r.toNat, ysel v yF⟩
      Jaune.secp256k1.generator
      (FieldElement.inv (FieldElement.ofNat r.toNat : FieldElement Jaune.secp256k1.curveOrder) *
        (FieldElement.ofNat s.toNat : FieldElement Jaune.secp256k1.curveOrder) :
          FieldElement Jaune.secp256k1.curveOrder).val
      (FieldElement.neg (FieldElement.inv
        (FieldElement.ofNat r.toNat : FieldElement Jaune.secp256k1.curveOrder) *
        (FieldElement.ofNat h.toNat : FieldElement Jaune.secp256k1.curveOrder) :
          FieldElement Jaune.secp256k1.curveOrder)).val)
      (u₁ • Secp256k1Group.PG + u₂ • PR) := by
    rw [rC_eq hr0 hrn hsn, gC_eq _ hr0 hrn, hnN, add_comm]
    exact reprF_jointMul hRaff affF_generator hu₂lt hu₁lt
  show (if Jacobian.isInfinity (Jaune.secp256k1.jointMul ⟨FieldElement.ofNat r.toNat, ysel v yF⟩
      Jaune.secp256k1.generator
      (FieldElement.inv (FieldElement.ofNat r.toNat : FieldElement Jaune.secp256k1.curveOrder) *
        (FieldElement.ofNat s.toNat : FieldElement Jaune.secp256k1.curveOrder) :
          FieldElement Jaune.secp256k1.curveOrder).val
      (FieldElement.neg (FieldElement.inv
        (FieldElement.ofNat r.toNat : FieldElement Jaune.secp256k1.curveOrder) *
        (FieldElement.ofNat h.toNat : FieldElement Jaune.secp256k1.curveOrder) :
          FieldElement Jaune.secp256k1.curveOrder)).val) = true then none
    else addr (Jacobian.toAffine (Jaune.secp256k1.jointMul ⟨FieldElement.ofNat r.toNat, ysel v yF⟩
      Jaune.secp256k1.generator
      (FieldElement.inv (FieldElement.ofNat r.toNat : FieldElement Jaune.secp256k1.curveOrder) *
        (FieldElement.ofNat s.toNat : FieldElement Jaune.secp256k1.curveOrder) :
          FieldElement Jaune.secp256k1.curveOrder).val
      (FieldElement.neg (FieldElement.inv
        (FieldElement.ofNat r.toNat : FieldElement Jaune.secp256k1.curveOrder) *
        (FieldElement.ofNat h.toNat : FieldElement Jaune.secp256k1.curveOrder) :
          FieldElement Jaune.secp256k1.curveOrder)).val))) = _
  generalize Jaune.secp256k1.jointMul _ _ _ _ = J at hJ ⊢
  -- `T` is a finite point
  generalize hTdef : u₁ • Secp256k1Group.PG + u₂ • PR = T at hJ hT
  rcases T with _ | ⟨x, y, hxy⟩
  · exact absurd hT (by simp [toPt])
  simp only [toPt, Option.some.injEq] at hT
  exact finish hJ hT

end DsigReal.Secp256k1Recover
