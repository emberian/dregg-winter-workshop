import Dsig.Emit.P256.Spec
import Dsig.Sidecar.Prime
import Dsig.Curves.FieldProg

/-!
# `Dsig.Curves.Secp256k1` — secp256k1: ECDSA verification, key recovery, complete formulas

## The curve and the two specifications

`curve` is secp256k1 (SEC 2 §2.4.1): `y² = x³ + 7` over `F_p`, `p = 2^256 - 2^32 - 977` (prime:
`Sidecar.Prime.secp256k1_base_prime`), the base point `G` of order `n`, cofactor 1, as an instance
of the affine model `Dsig.Emit.P256.Curve` (chord-and-tangent law, double-and-add from the top
bit, inverses by `invMod`).

* `ecdsaVerify Q e r s`: FIPS 186-5 §6.4.2, `Curve.ecdsaVerify` with 256-bit scalars.
* `ecrecover e r s v`: the key Ethereum's `ECRECOVER` and a transaction's sender recovery return:
  `r, s ∈ [1, n)`, `v ∈ {0, 1}` the parity of `y_R`, `R = (r, y_R)` on the curve (`liftX`, the
  square root `c^((p + 1) / 4)` since `p ≡ 3 mod 4`), and `Q = r⁻¹ (s R - e G)`, computed as
  `u1 G + u2 R` with `u1 = -e r⁻¹`, `u2 = s r⁻¹ mod n` by the same double-and-add; `none` when a
  range check fails, `r` is not an abscissa, or the sum is the point at infinity.

The `#guard`s check both on the signed transaction of EIP-155's example (chain id 1, `v = 37`):
the key recovered from `(e, r, s, v - 37)` is `d G` for the example's private key `d`, and the
signature verifies under it.

## Complete projective formulas

`add` and `dbl` are Renes–Costello–Batina 2016, Algorithms 7 and 9 (`a = 0`, `b3 = 3 b = 21`), on
projective `(X : Y : Z)` over `K = Fin p`, with the identity `O = (0 : 1 : 0)`. `addProg` and
`dblProg` are the same steps as `FieldProg` programs (`addProg_eval`, `dblProg_eval`). `msm3 Q R e
r s` is the joint double-and-add of `e G + r Q + s (-R)` over bit positions `255 .. 0` with the
table of the eight sums of `{G, Q, -R}` (`tableOf`, `pick`), all in these formulas.

`Rel Q e r s v` is what the prime-field sidecar circuit (`Dsig.Sidecar.Secp256k1`) concludes of
its committed values: `Q` and `R = (r, y_R)` on the curve with canonical coordinates, `y_R` of
parity `v`, `r, s ∈ [1, n)`, `e < 2^256`, and the `Z` of `msm3` is zero.

## The group-law step

`GroupLaw` is the statement that, for points on the curve, `Z = 0` at the end of `msm3` gives
the two affine double-and-add evaluations `ecdsaVerify` and `ecrecover` perform: it needs that
the complete formulas compute the group law on curve points (RCB16 Theorem 1, the curve having
no point of order 2), that the affine law is a group in which `G` has order `n` and every point
is a multiple of `G` (cofactor 1), and that `n` is prime. Neither is proved in this repository;
a formalization of the Weierstrass group law (as Mathlib's `WeierstrassCurve.Affine.Point`) would
discharge it. Under it, `ecdsaVerify_of_rel` and `ecrecover_of_rel` conclude the two
specifications from `Rel`; `liftX_of_onCurve` (the square root and its parity) is proved here,
from the primality of `p`.
-/

namespace Dsig.Curves.Secp256k1

open Dsig.Emit.P256 Dsig.Curves.FieldProg

set_option autoImplicit false

/-! ## The curve -/

/-- The base field modulus `2^256 - 2^32 - 977`. -/
abbrev p : Nat := Dsig.Sidecar.Prime.secp256k1BaseP

theorem p_prime : Dsig.Sidecar.Prime.IsPrime p := Dsig.Sidecar.Prime.secp256k1_base_prime

theorem p_eq : p = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f := by decide

/-- The order of `G`. -/
def n : Nat := 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141

def gx : Nat := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
def gy : Nat := 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8

/-- secp256k1 in the affine model. -/
def curve : Curve := { p := p, n := n, a := 0, b := 7, gx := gx, gy := gy }

theorem n_lt_p : n < p := by decide

/-- FIPS 186-5 §6.4.2 on secp256k1 with a 256-bit digest `e`. -/
def ecdsaVerify (Q : Nat × Nat) (e r s : Nat) : Bool := curve.ecdsaVerify 256 Q e r s

/-- The curve's right-hand side `x³ + 7` at `x`, reduced, as `Curve.onCurve` writes it. -/
def rhs (x : Nat) : Nat := (curve.mulP (curve.mulP x x) x + curve.a * x + curve.b) % curve.p

/-- `R = (r, y)` with `y` of parity `v`, when `r³ + 7` is a square: the root `c^((p + 1) / 4)`
or its negative. -/
def liftX (r v : Nat) : Option (Nat × Nat) :=
  let c := rhs r
  let y := Nat.powMod c ((p + 1) / 4) p
  if y * y % p = c then
    if y % 2 = v then some (r, y) else if y = 0 then none else some (r, p - y)
  else none

/-- **Public-key recovery** (Ethereum `ECRECOVER`, `v ∈ {0, 1}`): `Q = u1 G + u2 R` with
`R = liftX r v`, `u1 = -e r⁻¹`, `u2 = s r⁻¹ mod n`. -/
def ecrecover (e r s v : Nat) : Option (Nat × Nat) :=
  if 1 ≤ r ∧ r < n ∧ 1 ≤ s ∧ s < n ∧ v < 2 then
    match liftX r v with
    | none => none
    | some R =>
      let w := invMod r n
      let u1 := (n - e * w % n) % n
      let u2 := s * w % n
      let g : Point := some (gx, gy)
      curve.shamir 256 g (some R) (curve.pointAdd g (some R)) u1.testBit u2.testBit 256
  else none

/-! ## Complete projective formulas over `K = Fin p` -/

instance : NeZero p := ⟨by decide⟩

abbrev K := Fin p

theorem ofNat_zero : (Fin.ofNat p 0 : K) = 0 := by apply Fin.ext; simp [Fin.ofNat]
theorem ofNat_one : (Fin.ofNat p 1 : K) = 1 := by apply Fin.ext; simp [Fin.ofNat]; decide

/-- A projective point `(X : Y : Z)`. -/
structure P3 where
  X : K
  Y : K
  Z : K
  deriving DecidableEq, Repr

def P3.toList (P : P3) : List K := [P.X, P.Y, P.Z]

/-- `3 b`. -/
def b3 : K := Fin.ofNat p 21

/-- The identity `(0 : 1 : 0)`. -/
def O : P3 := ⟨0, 1, 0⟩

/-- An affine point with `Z = 1`. -/
def aff (Q : Nat × Nat) : P3 := ⟨Fin.ofNat p Q.1, Fin.ofNat p Q.2, 1⟩

def neg (P : P3) : P3 := ⟨P.X, 0 - P.Y, P.Z⟩

/-- Renes–Costello–Batina 2016, Algorithm 7 (complete addition, `a = 0`). -/
def add (P Q : P3) : P3 :=
  let t0 := P.X * Q.X
  let t1 := P.Y * Q.Y
  let t2 := P.Z * Q.Z
  let t3 := (P.X + P.Y) * (Q.X + Q.Y) - (t0 + t1)
  let t4 := (P.Y + P.Z) * (Q.Y + Q.Z) - (t1 + t2)
  let y3 := (P.X + P.Z) * (Q.X + Q.Z) - (t0 + t2)
  let x0 := t0 + t0 + t0
  let bz := b3 * t2
  let z3 := t1 + bz
  let t1' := t1 - bz
  let by3 := b3 * y3
  ⟨t3 * t1' - t4 * by3, t1' * z3 + by3 * x0, z3 * t4 + x0 * t3⟩

/-- Renes–Costello–Batina 2016, Algorithm 9 (doubling, `a = 0`). -/
def dbl (P : P3) : P3 :=
  let t0 := P.Y * P.Y
  let a2 := t0 + t0
  let a4 := a2 + a2
  let z8 := a4 + a4
  let t1 := P.Y * P.Z
  let t2 := b3 * (P.Z * P.Z)
  let x3 := t2 * z8
  let y3 := t0 + t2
  let z3 := t1 * z8
  let t0' := t0 - (t2 + t2 + t2)
  let xy := P.X * P.Y
  ⟨t0' * xy + t0' * xy, x3 + t0' * y3, z3⟩

/-! ### As field programs -/

/-- Inputs: registers `0..2` = `P`, `3..5` = `Q`. Outputs `33, 36, 39` = `X3, Y3, Z3`. -/
def addProg : List FOp :=
  [ .mul 0 3, .mul 1 4, .mul 2 5,                    -- 6 t0, 7 t1, 8 t2
    .add 0 1, .add 3 4, .mul 9 10, .add 6 7, .sub 11 12,      -- 13 t3
    .add 1 2, .add 4 5, .mul 14 15, .add 7 8, .sub 16 17,     -- 18 t4
    .add 0 2, .add 3 5, .mul 19 20, .add 6 8, .sub 21 22,     -- 23 y3
    .add 6 6, .add 24 6,                             -- 25 x0
    .const 21, .mul 26 8, .add 7 27, .sub 7 27,      -- 26 b3, 27 bz, 28 z3, 29 t1'
    .mul 26 23,                                      -- 30 by3
    .mul 18 30, .mul 13 29, .sub 32 31,              -- 33 X3
    .mul 30 25, .mul 29 28, .add 35 34,              -- 36 Y3
    .mul 25 13, .mul 28 18, .add 38 37 ]             -- 39 Z3

/-- Input: registers `0..2` = `P`. Outputs `21, 18, 13` = `X3, Y3, Z3`. -/
def dblProg : List FOp :=
  [ .mul 1 1, .add 3 3, .add 4 4, .add 5 5,          -- 3 t0, 6 z8
    .mul 1 2, .mul 2 2, .const 21, .mul 9 8,         -- 7 t1, 10 t2
    .mul 10 6, .add 3 10, .mul 7 6,                  -- 11 x3, 12 y3, 13 z3
    .add 10 10, .add 14 10, .sub 3 15,               -- 16 t0'
    .mul 16 12, .add 11 17,                          -- 18 Y3
    .mul 0 1, .mul 16 19, .add 20 20 ]               -- 21 X3

theorem addProg_wf : ProgWF 6 addProg := by decide
theorem dblProg_wf : ProgWF 3 dblProg := by decide
theorem addProg_length : addProg.length = 34 := rfl
theorem dblProg_length : dblProg.length = 19 := rfl

theorem addProg_eval (w : Nat → BitVec 64) (P Q : P3) :
    let vs := evalProg w (P.toList ++ Q.toList) addProg
    (⟨vs.getD 33 0, vs.getD 36 0, vs.getD 39 0⟩ : P3) = add P Q := by
  simp only [evalProg, evalOp, addProg, P3.toList, add, b3, List.cons_append, List.nil_append,
    List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

theorem dblProg_eval (w : Nat → BitVec 64) (P : P3) :
    let vs := evalProg w P.toList dblProg
    (⟨vs.getD 21 0, vs.getD 18 0, vs.getD 13 0⟩ : P3) = dbl P := by
  simp only [evalProg, evalOp, dblProg, P3.toList, dbl, b3, List.cons_append, List.nil_append,
    List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

/-! ### The 3-MSM -/

/-- The eight sums `eb G + rb Q + sb N`, indexed by `eb + 2 rb + 4 sb`. -/
structure Tbl where
  t0 : P3
  t1 : P3
  t2 : P3
  t3 : P3
  t4 : P3
  t5 : P3
  t6 : P3
  t7 : P3

def tableOf (G Q N : P3) : Tbl := ⟨O, G, Q, add G Q, N, add G N, add Q N, add (add G Q) N⟩

/-- The entry for bits `(eb, rb, sb)`, chosen by `eb`, then `rb`, then `sb`. -/
def pick (T : Tbl) (eb rb sb : Bool) : P3 :=
  if sb then (if rb then (if eb then T.t7 else T.t6) else (if eb then T.t5 else T.t4))
  else (if rb then (if eb then T.t3 else T.t2) else (if eb then T.t1 else T.t0))

/-- One doubling and one addition of the selected entry per bit triple. -/
def ladder (T : Tbl) : P3 → List (Bool × Bool × Bool) → P3
  | A, [] => A
  | A, (eb, rb, sb) :: bs => ladder T (add (dbl A) (pick T eb rb sb)) bs

theorem ladder_append (T : Tbl) : ∀ (A : P3) (l1 l2 : List (Bool × Bool × Bool)),
    ladder T A (l1 ++ l2) = ladder T (ladder T A l1) l2
  | _, [], _ => rfl
  | _, _ :: l1, l2 => ladder_append T _ l1 l2

/-- Bit positions from the most significant. -/
def positions : List Nat := (List.range 256).reverse

def msbBits (e r s : Nat) : List (Bool × Bool × Bool) :=
  positions.map fun i => (e.testBit i, r.testBit i, s.testBit i)

/-- `e G + r Q - s R` by the complete formulas. -/
def msm3 (Q R : Nat × Nat) (e r s : Nat) : P3 :=
  ladder (tableOf (aff (gx, gy)) (aff Q) (neg (aff R))) O (msbBits e r s)

/-! ## What the circuit concludes, and the group-law step -/

/-- The sidecar circuit's conclusion for the key `Q`, digest `e`, signature `(r, s)` and parity
`v`. -/
def Rel (Q : Nat × Nat) (e r s v : Nat) : Prop :=
  ∃ yR, yR % 2 = v ∧ e < 2 ^ 256 ∧ curve.onCurve Q.1 Q.2 = true ∧ curve.onCurve r yR = true ∧
    1 ≤ r ∧ r < n ∧ 1 ≤ s ∧ s < n ∧ (msm3 Q (r, yR) e r s).Z = 0

/-- **The group-law step**, a hypothesis: for `Q` and `R = (r, y_R)` on the curve, `r, s ∈ [1, n)`
and `e < 2^256`, if `e G + r Q - s R` computed by the complete formulas is the identity, then
`s⁻¹ (e G + r Q) = R` and `r⁻¹ (s R - e G) = Q` computed by the affine double-and-add. True of
secp256k1 by RCB16 Theorem 1 and the group structure of `E(F_p)` (prime order `n`, generated by
`G`); discharged by a formalization of the Weierstrass group law, which this repository does not
have. -/
def GroupLaw : Prop :=
  ∀ (Q : Nat × Nat) (e r s yR : Nat), e < 2 ^ 256 →
    curve.onCurve Q.1 Q.2 = true → curve.onCurve r yR = true →
    1 ≤ r → r < n → 1 ≤ s → s < n → (msm3 Q (r, yR) e r s).Z = 0 →
    curve.shamir 256 (some (gx, gy)) (some Q) (curve.pointAdd (some (gx, gy)) (some Q))
        (e * invMod s n % n).testBit (r * invMod s n % n).testBit 256 = some (r, yR) ∧
      curve.shamir 256 (some (gx, gy)) (some (r, yR)) (curve.pointAdd (some (gx, gy)) (some (r, yR)))
        ((n - e * invMod r n % n) % n).testBit (s * invMod r n % n).testBit 256 = some Q

/-- `Rel` gives FIPS 186-5 verification, under the group-law step (`hG`, see `GroupLaw` for who
discharges it). -/
theorem ecdsaVerify_of_rel (hG : GroupLaw) {Q : Nat × Nat} {e r s v : Nat} (h : Rel Q e r s v) :
    ecdsaVerify Q e r s = true := by
  obtain ⟨yR, _, he, hQ, hR, hr1, hrn, hs1, hsn, hz⟩ := h
  have hs := (hG Q e r s yR he hQ hR hr1 hrn hs1 hsn hz).1
  unfold ecdsaVerify Curve.ecdsaVerify
  have hcn : curve.n = n := rfl
  have hcg : curve.gx = gx := rfl
  have hcg' : curve.gy = gy := rfl
  rw [hQ, hcn, hcg, hcg']
  dsimp only
  rw [hs]
  simp [hr1, hrn, hs1, hsn, Nat.mod_eq_of_lt hrn]

/-! ### Square roots -/

theorem mod_mul_mod (a b : Nat) : a % p * (b % p) % p = a * b % p := (Nat.mul_mod a b p).symm

/-- `y_R` is the root `liftX` picks: `c^((p + 1) / 4)` squares to `c = y_R²` (Fermat), so it is
`± y_R`, and the parity picks `y_R`. -/
theorem liftX_of_onCurve {r yR : Nat} (h : curve.onCurve r yR = true) :
    liftX r (yR % 2) = some (r, yR) := by
  have hp := p_prime
  have hcp : curve.p = p := rfl
  simp only [Curve.onCurve, hcp, decide_eq_true_eq] at h
  obtain ⟨_, hy, hc⟩ := h
  have hrhs : rhs r = yR * yR % p := by rw [rhs, hcp, ← hc]
  have h4 : (p + 1) / 4 * 4 = p + 1 := by decide
  have hk : 0 < (p + 1) / 4 := by decide
  have hp2 : 2 ≤ p := hp.two_le
  -- the root and its square
  generalize hy0 : Nat.powMod (rhs r) ((p + 1) / 4) p = y0
  have hy0' : y0 = (yR * yR) ^ ((p + 1) / 4) % p := by
    rw [← hy0, Nat.powMod_def, hrhs]; exact (Nat.pow_mod _ _ _).symm
  have hexp : (yR * yR) ^ ((p + 1) / 4 * 2) = yR ^ (p - 1) * (yR * yR) := by
    calc (yR * yR) ^ ((p + 1) / 4 * 2) = (yR ^ 2) ^ ((p + 1) / 4 * 2) := by rw [Nat.pow_two]
      _ = yR ^ (2 * ((p + 1) / 4 * 2)) := (Nat.pow_mul yR 2 _).symm
      _ = yR ^ ((p - 1) + 2) := by rw [show 2 * ((p + 1) / 4 * 2) = (p - 1) + 2 by omega]
      _ = yR ^ (p - 1) * (yR * yR) := by rw [Nat.pow_add, Nat.pow_two]
  have hsq : y0 * y0 % p = yR * yR % p := by
    rw [hy0', mod_mul_mod, ← Nat.pow_two, ← Nat.pow_mul, hexp]
    by_cases hz : p ∣ yR
    · have h1 : yR * yR % p = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hz (Nat.dvd_mul_right _ _))
      have h2 : yR ^ (p - 1) * (yR * yR) % p = 0 := Nat.mod_eq_zero_of_dvd
        (Nat.dvd_trans hz (Nat.dvd_trans (Nat.dvd_mul_right yR yR) (Nat.dvd_mul_left _ _)))
      rw [h1, h2]
    · rw [Nat.mul_mod, hp.fermat hz]; simp
  have hy0p : y0 < p := by rw [hy0']; exact Nat.mod_lt _ (by omega)
  -- `y0 = yR` or `y0 + yR = p`
  have hroot : y0 = yR ∨ y0 + yR = p := by
    let a : K := ⟨y0, hy0p⟩
    let b : K := ⟨yR, hy⟩
    have hF : a * a = b * b := by
      apply Fin.ext; simp only [Fin.val_mul, a, b]; exact hsq
    have hm : (a - b) * (a + b) = 0 := by grind
    rcases Dsig.Sidecar.Prime.fin_mul_eq_zero hp hm with e | e
    · left
      have hab : a = b := by grind
      exact congrArg Fin.val hab
    · have h0 : (y0 + yR) % p = 0 := by
        have := congrArg Fin.val e; simpa [Fin.val_add, a, b] using this
      rcases Nat.lt_or_ge (y0 + yR) p with l | l
      · rw [Nat.mod_eq_of_lt l] at h0; left; omega
      · rw [Nat.mod_eq_sub_mod l, Nat.mod_eq_of_lt (by omega)] at h0; right; omega
  unfold liftX
  dsimp only
  rw [hy0, hsq, hrhs, if_pos rfl]
  rcases hroot with e | e
  · subst e; simp
  · have hodd : p % 2 = 1 := by decide
    by_cases hpar : y0 % 2 = yR % 2
    · have : y0 = yR := by omega
      subst this; simp
    · have hy00 : y0 ≠ 0 := by intro h0; subst h0; omega
      simp [hpar, hy00, show p - y0 = yR by omega]

/-- `Rel` gives the key `ecrecover` returns, under the group-law step (`hG`, see `GroupLaw` for who
discharges it). -/
theorem ecrecover_of_rel (hG : GroupLaw) {Q : Nat × Nat} {e r s v : Nat} (h : Rel Q e r s v) :
    ecrecover e r s v = some Q := by
  obtain ⟨yR, hv, he, hQ, hR, hr1, hrn, hs1, hsn, hz⟩ := h
  have hq := (hG Q e r s yR he hQ hR hr1 hrn hs1 hsn hz).2
  have hv2 : v < 2 := by omega
  unfold ecrecover
  rw [if_pos (show 1 ≤ r ∧ r < n ∧ 1 ≤ s ∧ s < n ∧ v < 2 from ⟨hr1, hrn, hs1, hsn, hv2⟩), ← hv,
    liftX_of_onCurve hR]
  exact hq

/-! ## Known answers: EIP-155's example transaction -/

/-- The example's private key `0x4646…46`. -/
def eip155Key : Nat := 0x4646464646464646464646464646464646464646464646464646464646464646

/-- Its public key `d G`; `keccak256(Q_x || Q_y)` ends in `9d8a62f6…4855a4f`, the sender address
EIP-155 gives. -/
def eip155Q : Nat × Nat :=
  (curve.shamir 256 (some (gx, gy)) none none eip155Key.testBit (fun _ => false) 256).getD (0, 0)

/-- The signing hash `keccak256(rlp([9, 20 gwei, 21000, 0x3535…35, 1 ether, "", 1, 0, 0]))`. -/
def eip155E : Nat := 0xdaf5a779ae972f972197303d7b574746c7ef83eadac0f2791ad23db92e4c8e53
def eip155R : Nat := 0x28ef61340bd939bc2195fe537567866003e1a15d3c71ff63e1590620aa636276
def eip155S : Nat := 0x67cbe9d8997f761aecb703304b3800ccf555c9f3dc64214b297fb1966a3b6d83
/-- `v = 37 = 35 + 2 · 1 + 0`. -/
def eip155V : Nat := 0

#guard curve.onCurve gx gy
#guard curve.onCurve eip155Q.1 eip155Q.2
#guard ecdsaVerify eip155Q eip155E eip155R eip155S
#guard ecrecover eip155E eip155R eip155S eip155V == some eip155Q
-- the other parity recovers another key; a changed digest bit fails to verify
#guard ecrecover eip155E eip155R eip155S 1 != some eip155Q
#guard !ecdsaVerify eip155Q (eip155E ^^^ 1) eip155R eip155S
#guard !ecdsaVerify eip155Q eip155E eip155S eip155R
-- `n G = O`
#guard curve.shamir 256 (some (gx, gy)) none none n.testBit (fun _ => false) 256 == none
-- the complete formulas: `e G + r Q - s R = O` on the example, and not with a changed digest
#guard (liftX eip155R eip155V).map (fun R => (msm3 eip155Q R eip155E eip155R eip155S).Z == 0) == some true
#guard (liftX eip155R eip155V).map (fun R => (msm3 eip155Q R (eip155E ^^^ 1) eip155R eip155S).Z == 0) ==
  some false

end Dsig.Curves.Secp256k1
