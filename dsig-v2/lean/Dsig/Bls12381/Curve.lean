import Dsig.Bls12381.Field
import Dsig.Emit.Sha256Bytes

/-!
# `Dsig.Bls12381.Curve` — `G1`, `G2` and their compressed encodings

* `Pt F`: the point at infinity or an affine point; `Pt.add` is the affine group law of a curve
  `y² = x³ + b` (the chord, the tangent, and `P + (-P) = O`), `Pt.smul` double-and-add from the
  most significant bit. Neither depends on `b`.
* `E1 : y² = x³ + 4` over `Fp`, `E2 : y² = x³ + 4 (u + 1)` over `Fp2` (the M-type sextic twist),
  `g1`, `g2` the standard generators, `InG1 P := P on E1 ∧ [r] P = O`, `InG2` likewise.
* `decodeG1` / `decodeG2`: the ZCash compressed serialisation (48 and 96 bytes; the first byte
  carries the compression, infinity and sign flags in its top three bits; a `G2` coordinate is
  `c1 ‖ c0`). Decoding requires the compression flag, a canonical identity (no other bit set), or
  canonical coordinates below `p` on the curve; the sign flag selects the lexicographically larger
  `y`. Subgroup membership is checked separately. `encodeG1` / `encodeG2` are the inverse maps.
-/

namespace Dsig.Bls12381

open Lean.Grind

set_option autoImplicit false

/-- An inverse on a field (`0⁻¹ = 0`). -/
class FieldInv (F : Type) where
  inv : F → F

instance : FieldInv Fp := ⟨Fp.inv⟩
instance : FieldInv Fp2 := ⟨Fp2.inv⟩

/-- A point of a short Weierstrass curve: the identity or an affine point. -/
inductive Pt (F : Type) where
  | inf
  | aff (x y : F)
  deriving DecidableEq, Repr

namespace Pt

variable {F : Type} [CommRing F] [DecidableEq F] [FieldInv F]

def neg : Pt F → Pt F
  | inf => inf
  | aff x y => aff x (-y)

/-- The affine group law of `y² = x³ + b` (it does not involve `b`). -/
def add : Pt F → Pt F → Pt F
  | inf, q => q
  | q, inf => q
  | aff x1 y1, aff x2 y2 =>
    if x1 = x2 then
      if y1 + y2 = 0 then inf
      else
        let l := 3 * (x1 * x1) * FieldInv.inv (2 * y1)
        let x3 := l * l - 2 * x1
        aff x3 (l * (x1 - x3) - y1)
    else
      let l := (y2 - y1) * FieldInv.inv (x2 - x1)
      let x3 := l * l - x1 - x2
      aff x3 (l * (x1 - x3) - y1)

/-- `[k] P`, double-and-add over the `n` low bits of `k`, most significant first. -/
def smulBits (P : Pt F) (k : Nat) : Nat → Pt F
  | 0 => inf
  | n + 1 =>
    let Q := smulBits P (k / 2) n
    let Q2 := add Q Q
    if k % 2 = 1 then add Q2 P else Q2

/-- `[k] P`. -/
def smul (k : Nat) (P : Pt F) : Pt F := smulBits P k (k.log2 + 1)

/-- `y² = x³ + b`, the identity included. -/
def OnCurve (b : F) : Pt F → Prop
  | inf => True
  | aff x y => y * y = x * x * x + b

instance (b : F) (P : Pt F) : Decidable (OnCurve b P) := by
  cases P <;> unfold OnCurve <;> infer_instance

end Pt

/-- The coefficient of `E1`. -/
def b1 : Fp := 4

/-- The coefficient of `E2`: `4 (u + 1)`. -/
def b2 : Fp2 := ⟨4, 4⟩

/-- The standard generator of `G1`. -/
def g1 : Pt Fp := .aff
  0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
  0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1

/-- The standard generator of `G2`. -/
def g2 : Pt Fp2 := .aff
  ⟨0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8,
   0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e⟩
  ⟨0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801,
   0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be⟩

/-- `P ∈ G1`: on `E1` and killed by `r`. -/
def InG1 (P : Pt Fp) : Prop := Pt.OnCurve b1 P ∧ Pt.smul r P = .inf

/-- `Q ∈ G2`: on `E2` and killed by `r`. -/
def InG2 (Q : Pt Fp2) : Prop := Pt.OnCurve b2 Q ∧ Pt.smul r Q = .inf

instance (P : Pt Fp) : Decidable (InG1 P) := by unfold InG1; infer_instance
instance (Q : Pt Fp2) : Decidable (InG2 Q) := by unfold InG2; infer_instance

/-! ## The compressed encodings -/

open Dsig.Sha256 (beBytes beNat)

/-- The `48`-byte big-endian encoding of a field element. -/
def Fp.toBytes (a : Fp) : List UInt8 := beBytes 48 a.val

/-- The top three bits of the first byte cleared. -/
def clearFlags : List UInt8 → List UInt8
  | [] => []
  | b :: bs => (b &&& 0x1f) :: bs

/-- A canonical field element from `48` big-endian bytes (`< p`). -/
def Fp.ofBytes? (bs : List UInt8) : Option Fp :=
  let n := beNat bs
  if h : n < p then some ⟨n, h⟩ else none

/-- The flags of an encoding's first byte: compression, infinity, sign. -/
def flags (bs : List UInt8) : Bool × Bool × Bool :=
  let b := bs.headD 0
  (b &&& 0x80 != 0, b &&& 0x40 != 0, b &&& 0x20 != 0)

/-- The identity's encoding is the infinity flag alone (with compression); nothing else set. -/
def canonicalInfinity (bs : List UInt8) : Bool :=
  (bs.headD 0 &&& 0x3f) == 0 && (bs.drop 1).all (· == 0)

/-- ZCash-compressed `G1` decoding (48 bytes). -/
def decodeG1 (bs : List UInt8) : Option (Pt Fp) :=
  let (c, i, s) := flags bs
  if bs.length ≠ 48 || !c then none
  else if i then (if canonicalInfinity bs then some .inf else none)
  else do
    let x ← Fp.ofBytes? (clearFlags bs)
    let y ← Fp.sqrt? (x * x * x + b1)
    some (.aff x (if Fp.lexLarge y == s then y else -y))

/-- ZCash-compressed `G2` decoding (96 bytes, `x = c1 ‖ c0`). -/
def decodeG2 (bs : List UInt8) : Option (Pt Fp2) :=
  let (c, i, s) := flags bs
  if bs.length ≠ 96 || !c then none
  else if i then (if canonicalInfinity bs then some .inf else none)
  else do
    let x1 ← Fp.ofBytes? (clearFlags (bs.take 48))
    let x0 ← Fp.ofBytes? (bs.drop 48)
    let x : Fp2 := ⟨x0, x1⟩
    let y ← Fp2.sqrt? (x * x * x + b2)
    some (.aff x (if Fp2.lexLarge y == s then y else -y))

/-- Set the compression flag, and the sign flag when `s`, on the first byte. -/
def withFlags (s : Bool) : List UInt8 → List UInt8
  | [] => []
  | b :: bs => (b ||| 0x80 ||| (if s then 0x20 else 0)) :: bs

/-- ZCash-compressed `G1` encoding. -/
def encodeG1 : Pt Fp → List UInt8
  | .inf => 0xc0 :: List.replicate 47 0
  | .aff x y => withFlags (Fp.lexLarge y) (Fp.toBytes x)

/-- ZCash-compressed `G2` encoding. -/
def encodeG2 : Pt Fp2 → List UInt8
  | .inf => 0xc0 :: List.replicate 95 0
  | .aff x y => withFlags (Fp2.lexLarge y) (Fp.toBytes x.c1 ++ Fp.toBytes x.c0)

/-! ## Known answers -/

#guard decide (Pt.OnCurve b1 g1)
#guard decide (Pt.OnCurve b2 g2)
#guard decide (InG1 g1)
#guard decide (InG2 g2)
#guard Pt.add g1 (Pt.add g1 g1) = Pt.smul 3 g1
#guard Pt.add (Pt.smul 5 g2) (Pt.smul 7 g2) = Pt.smul 12 g2
#guard Pt.add g1 (Pt.neg g1) = .inf
#guard Pt.smul (r - 1) g1 = Pt.neg g1
-- the generators' published compressed encodings
#guard encodeG1 g1 = beBytes 48
  0x97f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
#guard encodeG2 g2 = beBytes 96
  0x93e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8
#guard decodeG1 (encodeG1 g1) = some g1
#guard decodeG2 (encodeG2 g2) = some g2
#guard decodeG1 (encodeG1 (Pt.neg g1)) = some (Pt.neg g1)
#guard decodeG2 (encodeG2 (Pt.smul 5 g2)) = some (Pt.smul 5 g2)
#guard decodeG1 (encodeG1 .inf) = some .inf
-- no compression flag; a coordinate at or above p; an identity with another bit set
#guard decodeG1 (beBytes 48 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb) = none
#guard decodeG1 (withFlags false (Fp.toBytes 0) |>.set 47 0xff |>.set 1 0xff |>.set 0 0x9f) = none
#guard decodeG1 (0xc0 :: List.replicate 46 0 ++ [1]) = none

end Dsig.Bls12381
