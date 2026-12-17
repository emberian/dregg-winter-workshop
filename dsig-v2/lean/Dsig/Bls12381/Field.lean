import Dsig.Bls12381.Prime
import Dsig.Bls12381.Tower

/-!
# `Dsig.Bls12381.Field` — the BLS12-381 parameters and the tower `Fp ⊂ Fp2 ⊂ Fp6 ⊂ Fp12`

* `p` (`Dsig.Bls12381.Prime`), `r` the prime order of `G1` and `G2`, and the curve parameter
  `x = -xAbs` with `xAbs = 0xd201000000010000`; `p = (x - 1)² (x⁴ - x² + 1) / 3 + x` and
  `r = x⁴ - x² + 1` (`#guard`s below).
* `Fp = Fin p`, `Fp2 = Fp[u]/(u² + 1)`, `Fp6 = Fp2[v]/(v³ - ξ)` with `ξ = u + 1`,
  `Fp12 = Fp6[w]/(w² - v)`: the tower of the IETF pairing-friendly-curves draft, zkcrypto and blst.
* `inv` on each level: `a ^ (p - 2)` on `Fp` and the norm formulas above it (`0⁻¹ = 0`).
* `sqrt?` on `Fp` (`p ≡ 3 mod 4`: `a ^ ((p + 1) / 4)`) and on `Fp2` (through the norm), each
  returning a root only after checking its square.
* `sgn0` (RFC 9380 §4.1) and the lexicographic sign of the ZCash serialisation.
-/

namespace Dsig.Bls12381

open Lean.Grind

set_option autoImplicit false

/-- The prime order of `G1` and `G2`. -/
def r : Nat := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

/-- `|x|`; the curve parameter is `x = -xAbs`. -/
def xAbs : Nat := 0xd201000000010000

instance : NeZero p := ⟨by decide⟩

-- The parametrisation by `x = -xAbs`, over the integers.
#guard (r : Int) = (xAbs : Int) ^ 4 - (xAbs : Int) ^ 2 + 1
#guard (p : Int) = ((-(xAbs : Int) - 1) ^ 2 * (r : Int)) / 3 - (xAbs : Int)
#guard ((-(xAbs : Int) - 1) ^ 2 * (r : Int)) % 3 = 0
#guard p % 4 = 3

abbrev Fp := Fin p

/-- `Fp2 = Fp[u]/(u² + 1)`. -/
abbrev Fp2 := Quad Fp (-1)

/-- `ξ = u + 1`, the cubic and sextic non-residue. -/
def ξ : Fp2 := ⟨1, 1⟩

/-- `Fp6 = Fp2[v]/(v³ - ξ)`. -/
abbrev Fp6 := Cubic Fp2 ξ

/-- `v`, the cube root of `ξ`. -/
def vv : Fp6 := Cubic.gen

/-- `Fp12 = Fp6[w]/(w² - v)`. -/
abbrev Fp12 := Quad Fp6 vv

/-! ## Inverses -/

/-- Extended Euclid on `(r0, r1)` keeping `t_i` with `t_i * a ≡ r_i (mod m)`; `fuel` bounds the
steps (Lamé: `1000` exceeds the step count for any `m < 2^381`). -/
def invGo : Nat → Nat → Nat → Int → Int → Int
  | 0, _, _, t0, _ => t0
  | fuel + 1, r0, r1, t0, t1 =>
    if r1 = 0 then t0 else invGo fuel r1 (r0 % r1) t1 (t0 - ((r0 / r1 : Nat) : Int) * t1)

/-- `a⁻¹` in `Fp` by the extended Euclidean algorithm (`0⁻¹ = 0`). -/
def Fp.inv (a : Fp) : Fp := Fin.ofNat p ((invGo 1000 p a.val 0 1) % (p : Int)).toNat

/-- `x⁻¹ = conj x * (x * conj x)⁻¹` over a base inverse. -/
def Quad.invWith {K : Type} [CommRing K] {β : K} (inv : K → K) (x : Quad K β) : Quad K β :=
  Quad.conj x * Quad.ι (inv (x.c0 * x.c0 - β * (x.c1 * x.c1)))

/-- The cubic norm formula over a base inverse. -/
def Cubic.invWith {K : Type} [CommRing K] {ξ : K} (inv : K → K) (a : Cubic K ξ) : Cubic K ξ :=
  let t0 := a.c0 * a.c0 - ξ * (a.c1 * a.c2)
  let t1 := ξ * (a.c2 * a.c2) - a.c0 * a.c1
  let t2 := a.c1 * a.c1 - a.c0 * a.c2
  let n := a.c0 * t0 + ξ * (a.c2 * t1 + a.c1 * t2)
  let ni := inv n
  ⟨t0 * ni, t1 * ni, t2 * ni⟩

def Fp2.inv (a : Fp2) : Fp2 := Quad.invWith Fp.inv a
def Fp6.inv (a : Fp6) : Fp6 := Cubic.invWith Fp2.inv a
def Fp12.inv (a : Fp12) : Fp12 := Quad.invWith Fp6.inv a

/-! ## Square roots and signs -/

/-- A square root of `a` in `Fp`, if `a` is a square (`p ≡ 3 mod 4`). -/
def Fp.sqrt? (a : Fp) : Option Fp :=
  let s := powBin a ((p + 1) / 4)
  if s * s = a then some s else none

/-- One half. -/
def Fp.half : Fp := Fp.inv 2

/-- A square root of `a = a0 + a1 u` in `Fp2`, if `a` is a square: with `n` a root of the norm
`a0² + a1²`, `x0² = (a0 ± n) / 2` and `x1 = a1 / (2 x0)`; the candidate is returned only if it
squares to `a`. -/
def Fp2.sqrt? (a : Fp2) : Option Fp2 :=
  let check (x : Fp2) : Option Fp2 := if x * x = a then some x else none
  if a.c1 = 0 then
    match Fp.sqrt? a.c0 with
    | some s => check ⟨s, 0⟩
    | none => match Fp.sqrt? (-a.c0) with
      | some s => check ⟨0, s⟩
      | none => none
  else
    match Fp.sqrt? (a.c0 * a.c0 + a.c1 * a.c1) with
    | none => none
    | some n =>
      let t := match Fp.sqrt? ((a.c0 + n) * Fp.half) with
        | some x0 => some x0
        | none => Fp.sqrt? ((a.c0 - n) * Fp.half)
      match t with
      | none => none
      | some x0 => check ⟨x0, a.c1 * Fp.inv (2 * x0)⟩

/-- RFC 9380 §4.1 `sgn0` on `Fp`: the parity of the canonical representative. -/
def Fp.sgn0 (a : Fp) : Bool := a.val % 2 = 1

/-- RFC 9380 §4.1 `sgn0` on `Fp2`. -/
def Fp2.sgn0 (a : Fp2) : Bool := Fp.sgn0 a.c0 || (a.c0 = 0 && Fp.sgn0 a.c1)

/-- The ZCash serialisation's sign: `a` is the lexicographically larger of `a, -a`. -/
def Fp.lexLarge (a : Fp) : Bool := (p - 1) / 2 < a.val

/-- On `Fp2`, compared at `c1` first, then at `c0`. -/
def Fp2.lexLarge (a : Fp2) : Bool := if a.c1 = 0 then Fp.lexLarge a.c0 else Fp.lexLarge a.c1

/-! ## Known answers -/

#guard Fp.inv 3 * 3 = 1
#guard Fp.inv 0 = 0
#guard Fp.inv (-1) = -1
#guard Fp.inv 0x123456789abcdef * 0x123456789abcdef = 1
#guard Fp.inv 3 = powBin (3 : Fp) (p - 2)
#guard (Fp.sqrt? 4).map (fun s => s * s) = some 4
#guard (Fp.sqrt? (-1)).isNone
#guard Fp2.inv ⟨3, 7⟩ * ⟨3, 7⟩ = 1
#guard Fp6.inv ⟨⟨3, 7⟩, ⟨1, 2⟩, ⟨5, 0⟩⟩ * ⟨⟨3, 7⟩, ⟨1, 2⟩, ⟨5, 0⟩⟩ = 1
#guard (Fp2.sqrt? (⟨3, 7⟩ * ⟨3, 7⟩)).map (fun s => s * s) = some (⟨3, 7⟩ * ⟨3, 7⟩)
#guard (Fp2.sqrt? ξ).isNone

end Dsig.Bls12381
