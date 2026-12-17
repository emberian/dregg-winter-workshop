import Dsig.Emit.P256.Spec
import Dsig.Sidecar.Prime
import Dsig.Curves.Weierstrass

/-!
# `Dsig.Curves.P256` — P-256: complete formulas, the 3-MSM relation, and ECDSA verification

## The curve

`p256` (`Dsig.Emit.P256.Spec`) is NIST P-256: `y² = x³ - 3x + b` over `F_p`,
`p = 2^256 - 2^224 + 2^192 + 2^96 - 1` (prime: `Sidecar.Prime.p256_base_prime`), the base point
`G` of prime order `n`, cofactor 1, in the affine model `Dsig.Emit.P256.Curve`.
`ecdsaP256Verify Q e r s` is FIPS 186-5 §6.4.2 with 256-bit scalars.

## Complete projective formulas

`add` and `dbl` are Renes–Costello–Batina 2016, Algorithms 4 and 6 (`a = -3`), on projective
`(X : Y : Z)` over `K = Fin p`, regrouped as the hand-written prover had them
(`dsig-sidecar/src/ecdsa.rs`, `rcb_add`, `rcb_dbl`): the multiples of `3` are sums. `addProg`
and `dblProg` are the same steps as `FieldProg` programs (`addProg_eval`, `dblProg_eval`);
together they are `formulas`, P-256's instance of `Dsig.Curves.Weierstrass.Formulas`.
`msm3 Q R e r s` is `e G + r Q - s R` by the joint double-and-add of `Weierstrass.msm3`.

`Rel Q e r s` is what the prime-field sidecar circuit (`Dsig.Sidecar.P256`) concludes of its
committed values: `Q` and `R = (r, y_R)` on the curve with canonical coordinates for some `y_R`,
`r, s ∈ [1, n)`, `e < 2^256`, and the `Z` of `msm3` is zero.

## The group-law step

`GroupLaw` is the statement that, for points on the curve, `Z = 0` at the end of `msm3` gives
the affine double-and-add evaluation `ecdsaP256Verify` performs: it needs that the complete
formulas compute the group law on curve points (RCB16 Theorem 1; P-256 has prime order, so no
point of order 2), that the affine law is a group in which `G` has order `n` and every point is
a multiple of `G`, and that `n` is prime. All but the first are proved with Mathlib's group law:
`DsigReal.P256Group.groupLaw` derives `GroupLaw` from `DsigReal.Weierstrass.MsmSound p256
formulas`, the soundness of the complete formulas' 3-MSM alone. Under `GroupLaw`,
`ecdsaVerify_of_rel` concludes the specification from `Rel`.

`#guard`s check `msm3` on RFC 6979 A.2.5's signature (`Z = 0`, and not with a changed digest)
and the formulas against the affine law on `2 G`, `3 G`.
-/

namespace Dsig.Curves.P256

open Dsig.Emit.P256 Dsig.Curves.FieldProg
open Dsig.Curves.Weierstrass (Formulas pt3 P3.toList aff)

set_option autoImplicit false

/-- The base field modulus. -/
abbrev p : Nat := Dsig.Sidecar.Prime.p256BaseP

theorem p_prime : Dsig.Sidecar.Prime.IsPrime p := Dsig.Sidecar.Prime.p256_base_prime

theorem p_eq : p256.p = p := by decide

/-- The order of `G`. -/
abbrev n : Nat := p256N

theorem n_lt_p : n < p := by decide

instance : NeZero p := ⟨by decide⟩

abbrev K := Fin p

/-- Projective points over `F_p`. -/
abbrev P3 := Weierstrass.P3 p

/-- The curve's `b`. -/
def bK : K := Fin.ofNat p p256.b

/-- Renes–Costello–Batina 2016, Algorithm 4 (complete addition, `a = -3`). -/
def add (P Q : P3) : P3 :=
  let t0 := P.X * Q.X
  let t1 := P.Y * Q.Y
  let t2 := P.Z * Q.Z
  let t3 := (P.X + P.Y) * (Q.X + Q.Y) - (t0 + t1)
  let t4 := (P.Y + P.Z) * (Q.Y + Q.Z) - (t1 + t2)
  let t5 := (P.X + P.Z) * (Q.X + Q.Z) - (t0 + t2)
  let u := t5 - bK * t2
  let u3 := u + u + u
  let xa := t1 + u3
  let za := t1 - u3
  let t23 := t2 + t2 + t2
  let v := bK * t5 - t23 - t0
  let ya := v + v + v
  let t0a := t0 + t0 + t0 - t23
  ⟨t3 * xa - t4 * ya, xa * za + t0a * ya, t4 * za + t3 * t0a⟩

/-- Renes–Costello–Batina 2016, Algorithm 6 (doubling, `a = -3`). -/
def dbl (P : P3) : P3 :=
  let t0 := P.X * P.X
  let t1 := P.Y * P.Y
  let t2 := P.Z * P.Z
  let xy := P.X * P.Y
  let t3 := xy + xy
  let xz := P.X * P.Z
  let z0 := xz + xz
  let yz := P.Y * P.Z
  let t4 := yz + yz
  let t23 := t2 + t2 + t2
  let u := bK * t2 - z0
  let y0 := u + u + u
  let xl := t1 - y0
  let yl := t1 + y0
  let v := bK * z0 - t23 - t0
  let zl := v + v + v
  let t0l := t0 + t0 + t0 - t23
  let m := t4 * t1
  let m2 := m + m
  ⟨xl * t3 - t4 * zl, xl * yl + t0l * zl, m2 + m2⟩

/-! ### As field programs -/

/-- Inputs: registers `0..2` = `P`, `3..5` = `Q`. Outputs `43, 46, 49` = `X3, Y3, Z3`. -/
def addProg : List FOp :=
  [ .mul 0 3, .mul 1 4, .mul 2 5,                         -- 6 t0, 7 t1, 8 t2
    .add 0 1, .add 3 4, .mul 9 10, .add 6 7, .sub 11 12,  -- 13 t3
    .add 1 2, .add 4 5, .mul 14 15, .add 7 8, .sub 16 17, -- 18 t4
    .add 0 2, .add 3 5, .mul 19 20, .add 6 8, .sub 21 22, -- 23 t5
    .const p256.b, .mul 24 8, .sub 23 25,                 -- 24 b, 26 u
    .add 26 26, .add 27 26, .add 7 28, .sub 7 28,         -- 28 u3, 29 xa, 30 za
    .add 8 8, .add 31 8,                                  -- 32 t23
    .mul 24 23, .sub 33 32, .sub 34 6,                    -- 35 v
    .add 35 35, .add 36 35,                               -- 37 ya
    .add 6 6, .add 38 6, .sub 39 32,                      -- 40 t0a
    .mul 13 29, .mul 18 37, .sub 41 42,                   -- 43 X3
    .mul 29 30, .mul 40 37, .add 44 45,                   -- 46 Y3
    .mul 18 30, .mul 13 40, .add 47 48 ]                  -- 49 Z3

/-- Input: registers `0..2` = `P`. Outputs `33, 36, 37` = `X3, Y3, Z3`. -/
def dblProg : List FOp :=
  [ .mul 0 0, .mul 1 1, .mul 2 2,                         -- 3 t0, 4 t1, 5 t2
    .mul 0 1, .add 6 6, .mul 0 2, .add 8 8,               -- 7 t3, 9 z0
    .mul 1 2, .add 10 10,                                 -- 11 t4
    .add 5 5, .add 12 5,                                  -- 13 t23
    .const p256.b, .mul 14 5, .sub 15 9,                  -- 14 b, 16 u
    .add 16 16, .add 17 16, .sub 4 18, .add 4 18,         -- 18 y0, 19 xl, 20 yl
    .mul 14 9, .sub 21 13, .sub 22 3,                     -- 23 v
    .add 23 23, .add 24 23,                               -- 25 zl
    .add 3 3, .add 26 3, .sub 27 13,                      -- 28 t0l
    .mul 11 4, .add 29 29,                                -- 30 m2
    .mul 19 7, .mul 11 25, .sub 31 32,                    -- 33 X3
    .mul 19 20, .mul 28 25, .add 34 35,                   -- 36 Y3
    .add 30 30 ]                                          -- 37 Z3

theorem addProg_wf : ProgWF 6 addProg := by decide
theorem dblProg_wf : ProgWF 3 dblProg := by decide
theorem addProg_length : addProg.length = 44 := rfl
theorem dblProg_length : dblProg.length = 35 := rfl

theorem addProg_eval (w : Nat → BitVec 64) (P Q : P3) :
    pt3 (evalProg w (P.toList ++ Q.toList) addProg) [43, 46, 49] = add P Q := by
  simp only [evalProg, evalOp, addProg, P3.toList, pt3, add, bK, List.cons_append, List.nil_append,
    List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

theorem dblProg_eval (w : Nat → BitVec 64) (P : P3) :
    pt3 (evalProg w P.toList dblProg) [33, 36, 37] = dbl P := by
  simp only [evalProg, evalOp, dblProg, P3.toList, pt3, dbl, bK, List.cons_append, List.nil_append,
    List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

/-- P-256's complete formulas. -/
def formulas : Formulas p where
  add := add
  dbl := dbl
  addProg := addProg
  dblProg := dblProg
  aX := 43
  aY := 46
  aZ := 49
  dX := 33
  dY := 36
  dZ := 37
  addProg_wf := addProg_wf
  dblProg_wf := dblProg_wf
  aOut := by simp only [addProg_length]; omega
  dOut := by simp only [dblProg_length]; omega
  addProg_eval := addProg_eval
  dblProg_eval := dblProg_eval

/-! ## The 3-MSM, what the circuit concludes, and the group-law step -/

/-- `e G + r Q - s R` by the complete formulas. -/
def msm3 (Q R : Nat × Nat) (e r s : Nat) : P3 := Weierstrass.msm3 formulas (p256.gx, p256.gy) Q R e r s

/-- The sidecar circuit's conclusion for the key `Q`, digest `e` and signature `(r, s)`. -/
def Rel (Q : Nat × Nat) (e r s : Nat) : Prop :=
  ∃ yR, e < 2 ^ 256 ∧ p256.onCurve Q.1 Q.2 = true ∧ p256.onCurve r yR = true ∧
    1 ≤ r ∧ r < n ∧ 1 ≤ s ∧ s < n ∧ (msm3 Q (r, yR) e r s).Z = 0

/-- **The group-law step**, a hypothesis: for `Q` and `R = (r, y_R)` on the curve, `r, s ∈ [1, n)`
and `e < 2^256`, if `e G + r Q - s R` computed by the complete formulas is the identity, then
`s⁻¹ (e G + r Q) = R` computed by the affine double-and-add. True of P-256 by RCB16 Theorem 1 and
the group structure of `E(F_p)` (prime order `n`, generated by `G`).
`DsigReal.P256Group.groupLaw` proves it from `DsigReal.Weierstrass.MsmSound p256 formulas`. -/
def GroupLaw : Prop :=
  ∀ (Q : Nat × Nat) (e r s yR : Nat), e < 2 ^ 256 →
    p256.onCurve Q.1 Q.2 = true → p256.onCurve r yR = true →
    1 ≤ r → r < n → 1 ≤ s → s < n → (msm3 Q (r, yR) e r s).Z = 0 →
    p256.shamir 256 (some (p256.gx, p256.gy)) (some Q) (p256.pointAdd (some (p256.gx, p256.gy)) (some Q))
      (e * invMod s n % n).testBit (r * invMod s n % n).testBit 256 = some (r, yR)

/-- `Rel` gives FIPS 186-5 verification, under the group-law step (`hG`, see `GroupLaw` for who
discharges it). -/
theorem ecdsaVerify_of_rel (hG : GroupLaw) {Q : Nat × Nat} {e r s : Nat} (h : Rel Q e r s) :
    ecdsaP256Verify Q e r s = true := by
  obtain ⟨yR, he, hQ, hR, hr1, hrn, hs1, hsn, hz⟩ := h
  have hs := hG Q e r s yR he hQ hR hr1 hrn hs1 hsn hz
  unfold ecdsaP256Verify Curve.ecdsaVerify
  have hcn : p256.n = n := rfl
  rw [hQ, hcn]
  dsimp only
  rw [hs]
  simp [hr1, hrn, hs1, hsn, Nat.mod_eq_of_lt hrn]

/-! ## Known answers -/

/-- The projective point as an affine one, by Fermat inversion. -/
def toAff (P : P3) : Option (Nat × Nat) :=
  if P.Z = 0 then none
  else
    let zi : K := Fin.ofNat p (Nat.powMod P.Z.val (p - 2) p)
    some ((P.X * zi).val, (P.Y * zi).val)

-- The formulas agree with the affine law on `2 G` and `3 G`, and `G + (-G) = O`.
#guard toAff (dbl (aff (p256.gx, p256.gy))) == p256.pointAdd (some (p256.gx, p256.gy)) (some (p256.gx, p256.gy))
#guard toAff (add (dbl (aff (p256.gx, p256.gy))) (aff (p256.gx, p256.gy))) ==
  p256.pointAdd (p256.pointAdd (some (p256.gx, p256.gy)) (some (p256.gx, p256.gy))) (some (p256.gx, p256.gy))
#guard (add (aff (p256.gx, p256.gy)) (Weierstrass.neg (aff (p256.gx, p256.gy)))).Z == 0

/-- RFC 6979 A.2.5: `SHA-256("sample")` and its signature under `rfc6979Q`. -/
def rfcE : Nat := 0xaf2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf
def rfcR : Nat := 0xefd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716
def rfcS : Nat := 0xf7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8

/-- `R = (e s⁻¹) G + (r s⁻¹) Q` by the specification's double-and-add. -/
def rfcRpt : Option (Nat × Nat) :=
  let w := invMod rfcS n
  p256.shamir 256 (some (p256.gx, p256.gy)) (some rfc6979Q) (p256.pointAdd (some (p256.gx, p256.gy)) (some rfc6979Q))
    (rfcE * w % n).testBit (rfcR * w % n).testBit 256

#guard rfcRpt.map (·.1) == some rfcR
#guard rfcRpt.map (fun R => (msm3 rfc6979Q R rfcE rfcR rfcS).Z == 0) == some true
#guard rfcRpt.map (fun R => (msm3 rfc6979Q R (rfcE ^^^ 1) rfcR rfcS).Z == 0) == some false

end Dsig.Curves.P256
