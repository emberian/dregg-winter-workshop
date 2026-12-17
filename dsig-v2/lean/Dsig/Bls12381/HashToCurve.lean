import Dsig.Bls12381.Curve

/-!
# `Dsig.Bls12381.HashToCurve` — RFC 9380 `BLS12381G2_XMD:SHA-256_SSWU_RO_`

* `expandMessageXmd msg dst len` (§5.3.1) over `Dsig.Sha256.sha256`;
* `hashToField msg dst` (§5.2): two `Fp2` elements from `256` uniform bytes, `L = 64`;
* `sswu u` (§6.6.2, simplified SWU) onto `E2' : y² = x³ + A' x + B'` with `A' = 240 u`,
  `B' = 1012 (1 + u)`, `Z = -(2 + u)`;
* `isoMap` (Appendix E.3), the 3-isogeny `E2' → E2`;
* `hashToG2 msg dst = [h_eff] (isoMap (sswu u0) + isoMap (sswu u1))` (§3, §7, §8.8.2).

The checks against the RFC's own vectors (Appendix J.10.1, K.1) are below.
-/

namespace Dsig.Bls12381

open Lean.Grind
open Dsig.Sha256 (sha256 beBytes beNat)

set_option autoImplicit false

/-- `strxor`. -/
def xorBytes (a b : List UInt8) : List UInt8 := List.zipWith (· ^^^ ·) a b

/-- The blocks `b_i, ..., b_{i + fuel - 1}` of `expand_message_xmd` after `prev = b_{i-1}`,
appended to `acc`. -/
def xmdBlocks (b0 dstPrime : List UInt8) : Nat → Nat → List UInt8 → List UInt8 → List UInt8
  | 0, _, _, acc => acc
  | fuel + 1, i, prev, acc =>
    let bi := sha256 (xorBytes b0 prev ++ [UInt8.ofNat i] ++ dstPrime)
    xmdBlocks b0 dstPrime fuel (i + 1) bi (acc ++ bi)

/-- RFC 9380 §5.3.1 `expand_message_xmd` with SHA-256 (`b_in_bytes = 32`, `s_in_bytes = 64`), for
`len ≤ 255 * 32` and `|dst| ≤ 255`. -/
def expandMessageXmd (msg dst : List UInt8) (len : Nat) : List UInt8 :=
  let ell := (len + 31) / 32
  let dstPrime := dst ++ [UInt8.ofNat dst.length]
  let msgPrime := List.replicate 64 0 ++ msg ++ beBytes 2 len ++ [0] ++ dstPrime
  let b0 := sha256 msgPrime
  let b1 := sha256 (b0 ++ [1] ++ dstPrime)
  (xmdBlocks b0 dstPrime (ell - 1) 2 b1 b1).take len

/-- RFC 9380 §5.2 `hash_to_field` into `Fp2`, `count = 2`, `L = 64`. -/
def hashToField (msg dst : List UInt8) : Fp2 × Fp2 :=
  let u := expandMessageXmd msg dst 256
  let e (i : Nat) : Fp := Fin.ofNat p (beNat ((u.drop (64 * i)).take 64))
  (⟨e 0, e 1⟩, ⟨e 2, e 3⟩)

/-- `A' = 240 u`. -/
def sswuA : Fp2 := ⟨0, 240⟩
/-- `B' = 1012 (1 + u)`. -/
def sswuB : Fp2 := ⟨1012, 1012⟩
/-- `Z = -(2 + u)`. -/
def sswuZ : Fp2 := ⟨-2, -1⟩

/-- `g'(x) = x³ + A' x + B'`. -/
def gIso (x : Fp2) : Fp2 := x * x * x + sswuA * x + sswuB

/-- RFC 9380 §6.6.2 simplified SWU onto `E2'` (`inv0` is `Fp2.inv`, which sends `0` to `0`).
When neither `g'(x1)` nor `g'(x2)` is a square (impossible, since `Z` is a non-square) the result
is the identity. -/
def sswu (u : Fp2) : Pt Fp2 :=
  let zu2 := sswuZ * (u * u)
  let tv1 := Fp2.inv (zu2 * zu2 + zu2)
  let x1 := if tv1 = 0 then sswuB * Fp2.inv (sswuZ * sswuA)
    else -sswuB * Fp2.inv sswuA * (1 + tv1)
  let x2 := zu2 * x1
  let pick : Option (Fp2 × Fp2) := match Fp2.sqrt? (gIso x1) with
    | some y => some (x1, y)
    | none => (Fp2.sqrt? (gIso x2)).map fun y => (x2, y)
  match pick with
  | none => .inf
  | some (x, y) => .aff x (if Fp2.sgn0 u == Fp2.sgn0 y then y else -y)

/-- An `Fp2` constant `c0 + c1 u`. -/
def k2 (c0 c1 : Nat) : Fp2 := ⟨Fin.ofNat p c0, Fin.ofNat p c1⟩

def k10 : Fp2 := k2
  0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97d6
  0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97d6
def k11 : Fp2 := k2 0
  0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71a
def k12 : Fp2 := k2
  0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71e
  0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063fcd104635a790520c0a395554e5c6aaaa9354ffffffffe38d
def k13 : Fp2 := k2
  0x171d6541fa38ccfaed6dea691f5fb614cb14b4e7f4e810aa22d6108f142b85757098e38d0f671c7188e2aaaaaaaa5ed1 0
def k20 : Fp2 := k2 0
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa63
def k21 : Fp2 := k2 0xc
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa9f
def k30 : Fp2 := k2
  0x1530477c7ab4113b59a4c18b076d11930f7da5d4a07f649bf54439d87d27e500fc8c25ebf8c92f6812cfc71c71c6d706
  0x1530477c7ab4113b59a4c18b076d11930f7da5d4a07f649bf54439d87d27e500fc8c25ebf8c92f6812cfc71c71c6d706
def k31 : Fp2 := k2 0
  0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97be
def k32 : Fp2 := k2
  0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71c
  0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063fcd104635a790520c0a395554e5c6aaaa9354ffffffffe38f
def k33 : Fp2 := k2
  0x124c9ad43b6cf79bfbf7043de3811ad0761b0f37a1e26286b0e977c69aa274524e79097a56dc4bd9e1b371c71c718b10 0
def k40 : Fp2 := k2
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa8fb
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa8fb
def k41 : Fp2 := k2 0
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa9d3
def k42 : Fp2 := k2 0x12
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa99

/-- RFC 9380 Appendix E.3, the 3-isogeny `E2' → E2`; a pole maps to the identity. -/
def isoMap : Pt Fp2 → Pt Fp2
  | .inf => .inf
  | .aff x y =>
    let x2 := x * x
    let x3 := x2 * x
    let xNum := k13 * x3 + k12 * x2 + k11 * x + k10
    let xDen := x2 + k21 * x + k20
    let yNum := k33 * x3 + k32 * x2 + k31 * x + k30
    let yDen := x3 + k42 * x2 + k41 * x + k40
    if xDen = 0 ∨ yDen = 0 then .inf
    else .aff (xNum * Fp2.inv xDen) (y * yNum * Fp2.inv yDen)

/-- The `G2` cofactor-clearing scalar of RFC 9380 §8.8.2. -/
def hEff : Nat :=
  0xbc69f08f2ee75b3584c6a0ea91b352888e2a8e9145ad7689986ff031508ffe1329c2f178731db956d82bf015d1212b02ec0ec69d7477c1ae954cbc06689f6a359894c0adebbf6b4e8020005aaa95551

/-- RFC 9380 `hash_to_curve` for `BLS12381G2_XMD:SHA-256_SSWU_RO_` under `dst`. -/
def hashToG2 (msg dst : List UInt8) : Pt Fp2 :=
  let (u0, u1) := hashToField msg dst
  Pt.smul hEff (Pt.add (isoMap (sswu u0)) (isoMap (sswu u1)))

/-- The proof-of-possession ciphersuite's tag, `BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_`. -/
def dstPop : List UInt8 := "BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_".toUTF8.toList

/-! ## RFC 9380 vectors -/

private def ascii (s : String) : List UInt8 := s.toUTF8.toList

-- Appendix K.1
#guard expandMessageXmd [] (ascii "QUUX-V01-CS02-with-expander-SHA256-128") 0x20 =
  beBytes 32 0x68a985b87eb6b46952128911f2a4412bbc302a9d759667f87f7a21d803f07235
#guard expandMessageXmd (ascii "abc") (ascii "QUUX-V01-CS02-with-expander-SHA256-128") 0x20 =
  beBytes 32 0xd8ccab23b5985ccea865c6c97b6e5b8350e794e603b4b97902f53a8a0d605615

private def quux : List UInt8 := ascii "QUUX-V01-CS02-with-BLS12381G2_XMD:SHA-256_SSWU_RO_"

-- Appendix J.10.1, msg = "": u, Q0, Q1 and P
#guard hashToField [] quux =
  (k2 0x03dbc2cce174e91ba93cbb08f26b917f98194a2ea08d1cce75b2b9cc9f21689d80bd79b594a613d0a68eb807dfdc1cf8
      0x05a2acec64114845711a54199ea339abd125ba38253b70a92c876df10598bd1986b739cad67961eb94f7076511b3b39a,
   k2 0x02f99798e8a5acdeed60d7e18e9120521ba1f47ec090984662846bc825de191b5b7641148c0dbc237726a334473eee94
      0x145a81e418d4010cc027a68f14391b30074e89e60ee7a22f87217b2f6eb0c4b94c9115b436e6fa4607e95a98de30a435)
#guard isoMap (sswu (hashToField [] quux).1) = .aff
  (k2 0x019ad3fc9c72425a998d7ab1ea0e646a1f6093444fc6965f1cad5a3195a7b1e099c050d57f45e3fa191cc6d75ed7458c
      0x171c88b0b0efb5eb2b88913a9e74fe111a4f68867b59db252ce5868af4d1254bfab77ebde5d61cd1a86fb2fe4a5a1c1d)
  (k2 0x0ba10604e62bdd9eeeb4156652066167b72c8d743b050fb4c1016c31b505129374f76e03fa127d6a156213576910fef3
      0x0eb22c7a543d3d376e9716a49b72e79a89c9bfe9feee8533ed931cbb5373dde1fbcd7411d8052e02693654f71e15410a)
#guard isoMap (sswu (hashToField [] quux).2) = .aff
  (k2 0x113d2b9cd4bd98aee53470b27abc658d91b47a78a51584f3d4b950677cfb8a3e99c24222c406128c91296ef6b45608be
      0x13855912321c5cb793e9d1e88f6f8d342d49c0b0dbac613ee9e17e3c0b3c97dfbb5a49cc3fb45102fdbaf65e0efe2632)
  (k2 0x0fd3def0b7574a1d801be44fde617162aa2e89da47f464317d9bb5abc3a7071763ce74180883ad7ad9a723a9afafcdca
      0x056f617902b3c0d0f78a9a8cbda43a26b65f602f8786540b9469b060db7b38417915b413ca65f875c130bebfaa59790c)
#guard hashToG2 [] quux = .aff
  (k2 0x0141ebfbdca40eb85b87142e130ab689c673cf60f1a3e98d69335266f30d9b8d4ac44c1038e9dcdd5393faf5c41fb78a
      0x05cb8437535e20ecffaef7752baddf98034139c38452458baeefab379ba13dff5bf5dd71b72418717047f5b0f37da03d)
  (k2 0x0503921d7f6a12805e72940b963c0cf3471c7b2a524950ca195d11062ee75ec076daf2d4bc358c4b190c0c98064fdd92
      0x12424ac32561493f3fe3c260708a12b7c620e7be00099a974e259ddc7d1f6395c3c811cdd19f1e8dbf3e9ecfdcbab8d6)
-- msg = "abc"
#guard hashToG2 (ascii "abc") quux = .aff
  (k2 0x02c2d18e033b960562aae3cab37a27ce00d80ccd5ba4b7fe0e7a210245129dbec7780ccc7954725f4168aff2787776e6
      0x139cddbccdc5e91b9623efd38c49f81a6f83f175e80b06fc374de9eb4b41dfe4ca3a230ed250fbe3a2acf73a41177fd8)
  (k2 0x1787327b68159716a37440985269cf584bcb1e621d3a7202be6ea05c4cfe244aeb197642555a0645fb87bf7466b2ba48
      0x00aa65dae3c8d732d10ecd2c50f8a1baf3001578f71c694e03866e9f3d49ac1e1ce70dd94a733534f106d4cec0eddd16)

end Dsig.Bls12381
