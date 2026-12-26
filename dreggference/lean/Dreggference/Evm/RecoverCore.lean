-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.RecoverLadder
import Dsig.Curves.ChordSecp

/-! # Jaune and Dsig recover the same public key

The two implementations select the same square root, form identical
coefficients and scan the same table. Normalizing the final Jacobian
coordinates gives the two integers that enter the address calculation. -/
namespace Dreggference.Evm.TxSig
open Jaune Jaune.EllipticCurve Dsig.Curves.Chord Dsig.Curves.Secp256k1
open Dsig.Bls12381 (Pt)
open Dsig.Bls12381.Pt (aff inf)
open Dsig.Emit.P256 (Curve invMod)
attribute [local instance] Dsig.Curves.Chord.finInv
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Coordinates

abbrev FP := secp256k1.CoordinateField

def pickY (v : Bool) (y : FP) : FP :=
  let pair := if y.val % 2 = 0 then (FieldElement.neg y, y) else (y, FieldElement.neg y)
  if v then pair.1 else pair.2

theorem pow_rhs (r : Nat) (hr : r < p) :
    let x : FP := .ofNat r
    (x*x*x+7 : FP) = ⟨rhs r⟩ := by
  change FieldElement.mk (p := secp256k1.prime) (((r%p * (r%p) % p) * (r%p) % p + 7%p) % p) =
    FieldElement.mk (((r*r%p)*r%p + 0*r + 7)%p)
  rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (show 7 < p by decide), Nat.zero_mul, Nat.add_zero]

theorem lift {r : Nat} (hr : r < p) (v : Bool) {R : Nat × Nat} (h : liftX r v.toNat = some R) :
    ∃ (y : FP) (P : XY),
      secp256k1.sqrt ((FieldElement.ofNat r : FP) * (FieldElement.ofNat r : FP) * (FieldElement.ofNat r : FP) + (7 : FP)) = some y ∧
      (⟨FieldElement.ofNat r, pickY v y⟩ : secp256k1.Point) = putA P ∧
      secp.On (xy P) ∧ toPt (xy P) = some R := by
  unfold liftX at h
  dsimp only at h
  generalize htDef : _root_.Nat.powMod (rhs r) ((p+1)/4) p = t at h
  have ht : t < p := by rw [← htDef, Nat.powMod_def]; exact Nat.mod_lt _ (by decide)
  have pow : ((⟨rhs r⟩ : FP) ^ secp256k1.sqrtExp) = (⟨t⟩ : FP) := by
    change FieldElement.mk (p := secp256k1.prime) (Jaune.Nat.powMod (rhs r) secp256k1.sqrtExp secp256k1.prime) = _
    rw [Jaune.Nat.powMod_eq, ite_eq_right (show ¬ secp256k1.prime ≤ 1 by decide)]
    rw [← htDef, Nat.powMod_def]
    rfl
  clear htDef
  change (if t*t%p = rhs r then
    if t%2 = v.toNat then some (r,t) else if t = 0 then none else some (r,p-t)
    else none) = some R at h
  split at h
  · rename_i hs
    let x : K := ⟨r,hr⟩
    let y : K := ⟨t,ht⟩
    have sq : y*y = x*x*x + 7 := by
      apply Fin.ext
      refine hs.trans ?_
      change (r*r%p*r%p + 0*r + 7)%p = (r*r%p*r%p + 7%p)%p
      rw [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt (show 7 < p by decide)]
    have yes : secp256k1.sqrt (⟨rhs r⟩ : FP) = some ⟨t⟩ := by
      have sqt : (⟨t⟩ : FP) * (⟨t⟩ : FP) = (⟨rhs r⟩ : FP) :=
        congrArg (FieldElement.mk (p := secp256k1.prime)) hs
      simp only [secp256k1.sqrt, pow, sqt, ↓reduceIte]
    rw [pow_rhs r hr]
    have hx : (FieldElement.ofNat r : FP) = put x := congrArg FieldElement.mk (Nat.mod_eq_of_lt hr)
    have neg : FieldElement.neg (⟨t⟩ : FP) = put (-y) := by
      rfl
    have keep : secp.On (aff x y) := by
      change y*y = x*x*x + 0*x + 7
      grind
    have flip : secp.On (aff x (-y)) := by
      change (-y)*(-y) = x*x*x + 0*x + 7
      grind
    have hy : t ≠ 0 := fun h0 => secp.y_ne keep (Fin.ext h0)
    have nv : (-y).val = p-t := by
      change (p-t)%p = _
      exact Nat.mod_eq_of_lt (by omega)
    cases v <;> rcases Nat.mod_two_eq_zero_or_one t with he | he
    · refine ⟨_, ⟨x,y⟩, yes, ?_, keep, ?_⟩
      · simp only [pickY, he, Bool.false_eq_true, ↓reduceIte, hx]; rfl
      · change some (r,t) = some R
        simpa only [Bool.toNat_false, he, ↓reduceIte] using h
    · refine ⟨_, ⟨x,-y⟩, yes, ?_, flip, ?_⟩
      · simp only [pickY, he, Bool.false_eq_true, Nat.one_ne_zero, ↓reduceIte, neg, hx]; rfl
      · change some (r,(-y).val) = some R
        rw [nv]
        simpa only [Bool.toNat_false, he, hy, Nat.one_ne_zero, ↓reduceIte] using h
    · refine ⟨_, ⟨x,-y⟩, yes, ?_, flip, ?_⟩
      · simp only [pickY, he, ↓reduceIte, neg, hx]; rfl
      · change some (r,(-y).val) = some R
        rw [nv]
        simpa only [Bool.toNat_true, he, hy, Nat.zero_ne_one, ↓reduceIte] using h
    · refine ⟨_, ⟨x,y⟩, yes, ?_, keep, ?_⟩
      · simp only [pickY, he, Nat.one_ne_zero, ↓reduceIte, hx]; rfl
      · change some (r,t) = some R
        simpa only [Bool.toNat_true, he, ↓reduceIte] using h
  · cases h

theorem normalize {A : JacobianPoint K} {x y : K} (h : Represents A (aff x y)) :
    Jacobian.isInfinity (putJ A) = false ∧
    (Jacobian.toAffine (putJ A) : EllipticCurve (FieldElement p) (put (0 : K)) (put (7 : K))) = putA (⟨x,y⟩ : XY) := by
  obtain ⟨hz, hx, hy⟩ := h
  have no : Jacobian.isInfinity (putJ A) = false := by
    rw [put_isInfinity]; simp [Jacobian.isInfinity, hz]
  refine ⟨no, ?_⟩
  rw [Jacobian.toAffine, ite_eq_right (show ¬ Jacobian.isInfinity (putJ A) = true by simp [no])]
  simp only [putJ, putA, put_three (m := p), put_two (m := p), put_sub]
  have div : (put (3-2 : K) / put A.z) = put ((3-2) * reciprocal A.z) := by
    change put (3-2 : K) * FieldElement.inv (put A.z) = _
    rw [put_inv, put_mul]
  simp only [div, put_mul]
  have hi := reciprocal_mul p_prime hz
  congr 2 <;> grind

abbrev FN := FieldElement secp256k1.curveOrder

theorem coefficient (r s : Nat) (hr : r < n) :
    (FieldElement.inv (FieldElement.ofNat r : FN) * (FieldElement.ofNat s : FN)).val =
      s * invMod r n % n := by
  change ((FieldElement.inv ((⟨r % n⟩ : FieldElement n))).val * (s % n)) % n = _
  rw [Nat.mod_eq_of_lt hr, inverse_val hr, Nat.mul_mod_mod, Nat.mul_comm]

theorem negative_coefficient (r e : Nat) (hr : r < n) :
    (FieldElement.neg (FieldElement.inv (FieldElement.ofNat r : FN) * (FieldElement.ofNat e : FN))).val =
      (n - e * invMod r n % n) % n := by
  change (n - (FieldElement.inv (FieldElement.ofNat r : FN) * (FieldElement.ofNat e : FN)).val) % n = _
  rw [coefficient r e hr]

def generator : XY := ⟨Fin.ofNat p gx, Fin.ofNat p gy⟩

theorem normalized_ladder {R : XY} (hr : secp.On (xy R)) (u v : Nat) {Q : Nat × Nat}
    (hq : curve.shamir 256 (some (gx,gy)) (toPt (xy R))
      (curve.pointAdd (some (gx,gy)) (toPt (xy R))) u.testBit v.testBit 256 = some Q) :
    let J := secp256k1.jointMul (putA R) secp256k1.generator v u
    Jacobian.isInfinity J = false ∧
      ((Jacobian.toAffine J : secp256k1.Point).x.val, (Jacobian.toAffine J : secp256k1.Point).y.val) = Q := by
  obtain ⟨A, P, _, rep, hj, hw⟩ :=
    joint_steps secp rfl R generator hr secp_generator u v 256 (by decide)
  have hg : toPt (xy generator) = some (gx,gy) := by decide
  rw [hg, hq] at hw
  have j : secp256k1.jointMul (putA R) secp256k1.generator v u = putJ A := by
    simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one] at hj
    exact hj
  dsimp only
  rw [j]
  cases P with
  | inf => cases hw
  | aff x y =>
    obtain ⟨hn, ht⟩ := normalize rep
    erw [ht]
    exact ⟨hn, (Option.some.inj hw).symm⟩

def addressOf (P : secp256k1.Point) : Option Address :=
  Bytes.toAddress? (List.drop 12 (Bytes.keccak (P.x.val.toU256.toBytes ++ P.y.val.toU256.toBytes)).toBytes)

theorem finish {J : JacobianPoint FP} {Q : Nat × Nat}
    (hn : Jacobian.isInfinity J = false)
    (hxy : ((Jacobian.toAffine J : secp256k1.Point).x.val,
      (Jacobian.toAffine J : secp256k1.Point).y.val) = Q) :
    (if Jacobian.isInfinity J then none else addressOf (Jacobian.toAffine J)) = keyAddress Q := by
  rw [hn, ite_eq_right (by decide), ← hxy]
  rfl

#assert_std_axioms lift normalize normalized_ladder coefficient negative_coefficient
end Coordinates

open Coordinates

/-- The two recovery programs agree for every signature in the transaction
range for which the affine calculation returns a public key. -/
theorem recoverAgrees : RecoverAgrees := by
  intro h r s v Q hr0 hrn hs0 hsn hQ
  have hr : r.toNat < n := hrn
  have hs : s.toNat < n := hsn
  unfold ecrecover at hQ
  rw [ite_eq_left ⟨hr0, hr, hs0, hs, Bool.toNat_lt v⟩] at hQ
  cases hl : liftX r.toNat v.toNat with
  | none => rw [hl] at hQ; cases hQ
  | some pt =>
    rw [hl] at hQ
    dsimp only at hQ
    obtain ⟨y, R, hroot, hR, hon, he⟩ := Coordinates.lift (Nat.lt_trans hr n_lt_p) v hl
    rw [← he] at hQ
    obtain ⟨hn, hxy⟩ := normalized_ladder hon
      ((n - h.toNat * invMod r.toNat n % n) % n)
      (s.toNat * invMod r.toNat n % n) (Q := Q) hQ
    unfold secp256k1.recover
    rw [ite_eq_left ⟨hr0, hrn⟩]
    simp only [bind, Option.bind]
    rw [hroot]
    dsimp only
    -- Abstract the Jacobian result as it occurs in Jaune, before unfolding
    -- either the normalization or the address computation.
    generalize hJ : secp256k1.jointMul _ _ _ _ = J
    have hj : J = secp256k1.jointMul (putA R) secp256k1.generator
        (s.toNat * invMod r.toNat n % n) ((n - h.toNat * invMod r.toNat n % n) % n) := by
      rw [← hJ, ← hR, coefficient _ _ hr, negative_coefficient _ _ hr] <;> rfl
    have hn' : Jacobian.isInfinity J = false := hj.symm ▸ hn
    have hxy' : ((Jacobian.toAffine J : secp256k1.Point).x.val,
        (Jacobian.toAffine J : secp256k1.Point).y.val) = Q := hj.symm ▸ hxy
    exact finish hn' hxy'

/-- A finite example exercising the valid-domain branch and the even ordinate.
With h = 0, r = s = x(G) and even y(G), the recovered key is G. -/
theorem generator_recovery :
    let r := Jaune.Nat.toU256 gx
    0 < r.toNat ∧ r.toNat < secp256k1.curveOrder ∧
      ecrecover 0 r.toNat r.toNat false.toNat = some (gx,gy) ∧
      secp256k1.recover 0 false r r = keyAddress (gx,gy) := by
  let r := Jaune.Nat.toU256 gx
  have hr : 0 < r.toNat := by decide +kernel
  have hn : r.toNat < secp256k1.curveOrder := by decide +kernel
  have e : ecrecover 0 r.toNat r.toNat false.toNat = some (gx,gy) := by decide +kernel
  exact ⟨hr,hn,e,recoverAgrees 0 r r false _ hr hn hr hn e⟩

#assert_std_axioms recoverAgrees generator_recovery
end Dreggference.Evm.TxSig
