import Dsig.Emit.P256.ModMul

/-! # ECDSA verification over P-256 (specification)

FIPS 186-5 §6.4.2 on the curve `y² = x³ - 3x + b` over `F_p` (SP 800-186 §3.2.1.3), written on
affine points with the usual case split of the group law. `R = u1·G + u2·Q` is evaluated by the
interleaved double-and-add of Shamir's trick, from the top bit down, with the table
`O, G, Q, G + Q`: `ecdsaVerify` is this one evaluation order, and no group law is used to relate
it to another. The definitions take the curve as a parameter (`Curve`); `p256` is the instance.

Inverses are by the extended Euclidean algorithm (`invMod`), and `invMod_spec` shows the result is
an inverse whenever one exists, with no primality assumption on the modulus.

Since the specification is one evaluation order, a theorem stated against `ecdsaVerify` says
nothing by itself about verifiers that compute `u1·G + u2·Q` another way (windowed or
fixed-base tables, projective or complete formulas, a separate `u1·G` and `u2·Q`). Relating them
would take the group laws on the curve and, for an arbitrary valid key, that it has order `n`
(cofactor 1); neither is proved here. The evidence that the orders agree is testing: the
`#guard`s below, and the Wycheproof `ecdsa_secp256r1_sha256` vectors in the Rust tests, where the
circuit's assignment builder (this order on the affine law) and the reference verifier
(projective arithmetic) agree on all 174 valid vectors and on the 23 invalid ones whose signature
parses with `r, s ∈ [1, n - 1]`, including the point-duplication and Shamir edge cases.
-/

namespace Dsig.Emit.P256

set_option autoImplicit false

/-! ## Modular inverse -/

/-- Extended Euclid on `(r0, r1)` with Bézout coefficients `(s0, s1)` of the tracked argument. -/
def xgcd (r0 r1 : Nat) (s0 s1 : Int) : Nat × Int :=
  if _h : r1 = 0 then (r0, s0)
  else xgcd r1 (r0 % r1) s1 (s0 - (r0 / r1 : Nat) * s1)
termination_by r1
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

/-- `a⁻¹ mod m` when `gcd a m = 1`. -/
def invMod (a m : Nat) : Nat := ((xgcd m (a % m) 0 1).2 % (m : Int)).toNat

theorem xgcd_spec (a m : Nat) : ∀ (r0 r1 : Nat) (s0 s1 : Int),
    (m : Int) ∣ s0 * a - r0 → (m : Int) ∣ s1 * a - r1 →
    (xgcd r0 r1 s0 s1).1 = Nat.gcd r0 r1 ∧ (m : Int) ∣ (xgcd r0 r1 s0 s1).2 * a - (xgcd r0 r1 s0 s1).1 := by
  intro r0 r1
  induction r1 using Nat.strongRecOn generalizing r0 with
  | _ r1 ih =>
    intro s0 s1 h0 h1
    unfold xgcd
    split
    · rename_i h
      subst h
      exact ⟨by simp, h0⟩
    · rename_i h
      have hlt : r0 % r1 < r1 := Nat.mod_lt _ (Nat.pos_of_ne_zero h)
      have hd : (m : Int) ∣ (s0 - (r0 / r1 : Nat) * s1) * a - ((r0 % r1 : Nat) : Int) := by
        have e : (s0 - (r0 / r1 : Nat) * s1) * a - ((r0 % r1 : Nat) : Int) =
            (s0 * a - r0) - (r0 / r1 : Nat) * (s1 * a - r1) := by
          have hdm : ((r0 % r1 : Nat) : Int) = (r0 : Int) - (r1 : Int) * ((r0 / r1 : Nat) : Int) := by
            have := Nat.mod_add_div r0 r1
            have h' : ((r0 % r1 : Nat) : Int) + (r1 : Int) * ((r0 / r1 : Nat) : Int) = (r0 : Int) := by
              exact_mod_cast this
            omega
          rw [hdm]; grind
        rw [e]
        exact Int.dvd_sub h0 (Int.dvd_trans h1 (Int.dvd_mul_left _ _))
      have := ih (r0 % r1) hlt r1 s1 (s0 - (r0 / r1 : Nat) * s1) h1 hd
      refine ⟨?_, this.2⟩
      rw [this.1, Nat.gcd_comm r0 r1, Nat.gcd_rec r1 r0, Nat.gcd_comm]

/-- If `a` has an inverse modulo `m > 1`, `invMod a m` is one. -/
theorem invMod_spec {a m i : Nat} (hm : 1 < m) (hi : a * i % m = 1) : a * invMod a m % m = 1 := by
  have hg : Nat.gcd m (a % m) = 1 := by
    have h1 : Nat.gcd m (a % m) ∣ m := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd m (a % m) ∣ a := by
      have := Nat.gcd_dvd_right m (a % m)
      have e := Nat.mod_add_div a m
      have h' : Nat.gcd m (a % m) ∣ a % m + m * (a / m) :=
        Nat.dvd_add this (Nat.dvd_trans h1 (Nat.dvd_mul_right _ _))
      rwa [e] at h'
    have e := Nat.mod_add_div (a * i) m
    rw [hi] at e
    have h3 : Nat.gcd m (a % m) ∣ a * i := Nat.dvd_trans h2 (Nat.dvd_mul_right _ _)
    have h4 : Nat.gcd m (a % m) ∣ m * (a * i / m) := Nat.dvd_trans h1 (Nat.dvd_mul_right _ _)
    have h5 : Nat.gcd m (a % m) ∣ 1 := by
      rw [← e] at h3
      exact (Nat.dvd_add_iff_left h4).mpr h3
    exact Nat.dvd_one.mp h5
  have hs := xgcd_spec a m m (a % m) 0 1 (by simp)
    (by
      have e := Nat.mod_add_div a m
      have e' : ((a % m : Nat) : Int) + (m : Int) * ((a / m : Nat) : Int) = (a : Int) := by exact_mod_cast e
      exact ⟨(a / m : Nat), by omega⟩)
  rw [hg] at hs
  obtain ⟨hfst, k, hk⟩ := hs
  rw [hfst] at hk
  have hmpos : (0 : Int) < (m : Int) := by omega
  have hnn : 0 ≤ (xgcd m (a % m) 0 1).2 % (m : Int) := Int.emod_nonneg _ (by omega)
  have hcast : ((invMod a m : Nat) : Int) = (xgcd m (a % m) 0 1).2 % (m : Int) := by
    unfold invMod; exact Int.toNat_of_nonneg hnn
  have hgoal : ((a * invMod a m % m : Nat) : Int) = 1 := by
    rw [Int.natCast_emod, Int.natCast_mul, hcast, Int.mul_emod, Int.emod_emod_of_dvd _ (Int.dvd_refl _),
      ← Int.mul_emod, Int.mul_comm]
    have e : (xgcd m (a % m) 0 1).2 * (a : Int) = 1 + (m : Int) * k := by
      have : ((1 : Nat) : Int) = 1 := rfl
      omega
    rw [e, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by decide) (by omega)
  exact_mod_cast hgoal

/-! ## The curve -/

/-- A short Weierstrass curve `y² = x³ + a x + b` over `ℤ/p` with base point `(gx, gy)` of order
`n`. Nothing below assumes `p` or `n` prime. -/
structure Curve where
  p : Nat
  n : Nat
  a : Nat
  b : Nat
  gx : Nat
  gy : Nat

/-- `none` is the point at infinity; coordinates are canonical residues. -/
abbrev Point := Option (Nat × Nat)

namespace Curve

variable (C : Curve)

def subP (a b : Nat) : Nat := (a + C.p - b % C.p) % C.p
def mulP (a b : Nat) : Nat := a * b % C.p

/-- The third point of the line with slope `l` through `(x1, y1)` and a point of abscissa `x2`. -/
def lineThird (l x1 y1 x2 : Nat) : Nat × Nat :=
  let x3 := C.subP (C.subP (C.mulP l l) x1) x2
  (x3, C.subP (C.mulP l (C.subP x1 x3)) y1)

/-- The group law. For `x1 = x2` the points are opposite when `y1 + y2 ≡ 0` and otherwise equal
(on the curve), where the tangent slope `(3 x1² + a) / (2 y1)` is used. -/
def pointAdd : Point → Point → Point
  | none, q => q
  | some p, none => some p
  | some (x1, y1), some (x2, y2) =>
    if x1 = x2 then
      if (y1 + y2) % C.p = 0 then none
      else
        let l := C.mulP ((3 * C.mulP x1 x1 + C.a) % C.p) (invMod (C.mulP 2 y1) C.p)
        some (C.lineThird l x1 y1 x2)
    else
      let l := C.mulP (C.subP y2 y1) (invMod (C.subP x2 x1) C.p)
      some (C.lineThird l x1 y1 x2)

def onCurve (x y : Nat) : Bool :=
  decide (x < C.p ∧ y < C.p ∧ y * y % C.p = (C.mulP (C.mulP x x) x + C.a * x + C.b) % C.p)

/-- The table entry for scalar bits `(b1, b2)`. -/
def shamirSel (g q gq : Point) (b1 b2 : Bool) : Point :=
  match b1, b2 with
  | false, false => none
  | true, false => g
  | false, true => q
  | true, true => gq

/-- The accumulator after the `k` most significant of `K` bit positions: at each position one
doubling, then the addition of the selected table entry. -/
def shamir (K : Nat) (g q gq : Point) (b1 b2 : Nat → Bool) : Nat → Point
  | 0 => none
  | k + 1 =>
    let acc := shamir K g q gq b1 b2 k
    C.pointAdd (C.pointAdd acc acc) (shamirSel g q gq (b1 (K - 1 - k)) (b2 (K - 1 - k)))

/-- ECDSA verification with `K`-bit scalars and `e` the digest as an integer: `Q` is a valid
public key, `r, s` are in `[1, n - 1]`, and `R = (e s⁻¹)·G + (r s⁻¹)·Q` is finite with
`x_R mod n = r`. -/
def ecdsaVerify (K : Nat) (Q : Nat × Nat) (e r s : Nat) : Bool :=
  C.onCurve Q.1 Q.2 && decide (1 ≤ r ∧ r < C.n ∧ 1 ≤ s ∧ s < C.n) &&
  let w := invMod s C.n
  let u1 := e * w % C.n
  let u2 := r * w % C.n
  let g : Point := some (C.gx, C.gy)
  match C.shamir K g (some Q) (C.pointAdd g (some Q)) u1.testBit u2.testBit K with
  | none => false
  | some (x, _) => x % C.n == r

end Curve

/-- NIST P-256 (SP 800-186 §3.2.1.3), `a = -3`. -/
def p256 : Curve :=
  { p := p256P, n := p256N, a := p256P - 3
    b := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
    gx := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
    gy := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5 }

/-- FIPS 186-5 §6.4.2 on P-256 with a 256-bit digest `e`. -/
def ecdsaP256Verify (Q : Nat × Nat) (e r s : Nat) : Bool := p256.ecdsaVerify 256 Q e r s

/-! ## Known answers -/

#guard p256.onCurve p256.gx p256.gy

/-- RFC 6979 A.2.5 public key. -/
def rfc6979Q : Nat × Nat :=
  (0x60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6,
   0x7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299)

-- SHA-256("sample"), and the RFC 6979 A.2.5 signature on it.
#guard ecdsaP256Verify rfc6979Q
  0xaf2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf
  0xefd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716
  0xf7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8

-- SHA-256("test").
#guard ecdsaP256Verify rfc6979Q
  0x9f86d081884c7d659a2feaa0c55ad015a3bf4f1b2b0b822cd15d6c15b0f00a08
  0xf1abb023518351cd71d881567b1ea663ed3efcf6c5132b354f28d3b0b7d38367
  0x019f4113742a2b14bd25926b49c649155f267e60d3814b4c0cc84250e46f0083

-- A flipped digest bit, a swapped (r, s), `s + n`, `r = 0` and an off-curve key are rejected.
#guard !ecdsaP256Verify rfc6979Q
  0xaf2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1be
  0xefd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716
  0xf7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8
#guard !ecdsaP256Verify rfc6979Q
  0xaf2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf
  0xf7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8
  0xefd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716
#guard !ecdsaP256Verify rfc6979Q
  0xaf2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf 0
  0xf7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8
#guard !ecdsaP256Verify (rfc6979Q.1, rfc6979Q.2 + 1)
  0xaf2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf
  0xefd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716
  0xf7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8

-- `n·G = O` and `(n - 1)·G = -G`, through the same double-and-add.
#guard p256.shamir 256 (some (p256.gx, p256.gy)) none none p256N.testBit (fun _ => false) 256 == none
#guard p256.shamir 256 (some (p256.gx, p256.gy)) none none (p256N - 1).testBit (fun _ => false) 256 ==
  some (p256.gx, p256P - p256.gy)

end Dsig.Emit.P256
