import Dsig.Sidecar.Prime
import Dsig.Bls12381.Tower

/-!
# `Dsig.Bls12381.Field` — the BLS12-381 parameters and the tower `Fp ⊂ Fp2 ⊂ Fp6 ⊂ Fp12`

* `p`, prime by a kernel-checked certificate in the sidecar's format (`p_prime`, every step a
  Pocklington step with `p - 1` fully factored or trial division), `r` the prime order of `G1`
  and `G2`, and the curve parameter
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

/-- The BLS12-381 base-field modulus. -/
def p : Nat :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

open Dsig.Sidecar.Prime in
/-- A primality certificate for `p`: the Lucas–Pratt chain (complete factorisations of `n - 1`)
written as Pocklington steps, with trial division below `2^20`. -/
def pCert : Cert where
  n := p
  chain := [
    .trial 2,
    .trial 3,
    .trial 5,
    .trial 11,
    .trial 23,
    .trial 47,
    .trial 13,
    .trial 53,
    .trial 10177,
    .trial 17,
    .trial 47737,
    .trial 859267,
    .trial 7,
    .trial 43,
    .trial 97,
    .trial 449,
    .trial 609743,
    .pock 52437899 2 [(2, 1), (43, 1), (609743, 1)],
    .trial 89,
    .trial 941,
    .trial 947,
    .trial 7577,
    .trial 67,
    .trial 181,
    .trial 1087,
    .trial 4349,
    .trial 582767,
    .pock 9272813673901 2 [(2, 2), (3, 1), (5, 2), (7, 1), (7577, 1), (582767, 1)],
    .pock 1928745244171409 3 [(2, 4), (13, 1), (9272813673901, 1)],
    .pock 7259797099061183477 2 [(2, 2), (941, 1), (1928745244171409, 1)],
    .pock 2584487767265781317813 2 [(2, 2), (89, 1), (7259797099061183477, 1)],
    .trial 19,
    .trial 191,
    .pock 1686913 10 [(2, 7), (3, 1), (23, 1), (191, 1)],
    .pock 475709467 2 [(2, 1), (3, 1), (47, 1), (1686913, 1)],
    .trial 31,
    .trial 29,
    .trial 233,
    .trial 467,
    .trial 137,
    .trial 2741,
    .trial 16447,
    .trial 409,
    .trial 1453,
    .trial 43591,
    .pock 927093389 3 [(2, 2), (13, 1), (409, 1), (43591, 1)],
    .pock 64881703735777 5 [(2, 5), (3, 7), (927093389, 1)],
    .pock 92691255082156974996979 3 [(2, 1), (3, 1), (31, 1), (467, 1), (16447, 1), (64881703735777, 1)],
    .trial 281,
    .trial 3373,
    .trial 151,
    .trial 8101,
    .pock 51376543 3 [(2, 1), (3, 1), (7, 1), (151, 1), (8101, 1)],
    .pock 43670061551 7 [(2, 1), (5, 2), (17, 1), (51376543, 1)],
    .trial 113,
    .trial 41,
    .trial 1151,
    .trial 755057,
    .trial 1327,
    .trial 421987,
    .pock 13090036741 10 [(2, 2), (3, 1), (5, 1), (11, 1), (47, 1), (421987, 1)],
    .pock 3819663927398918131021 6 [(2, 2), (3, 2), (5, 1), (19, 1), (113, 1), (755057, 1), (13090036741, 1)],
    .pock 1125266252156850182658904441386709967 5 [(2, 1), (3373, 1), (43670061551, 1), (3819663927398918131021, 1)],
    .pock 15778400344354997994418419698270088123916926905054652752758194827714659 2 [(2, 1), (3, 1), (53, 1), (475709467, 1), (92691255082156974996979, 1), (1125266252156850182658904441386709967, 1)],
    .pock 4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787 2 [(2, 1), (3, 2), (11, 1), (23, 1), (47, 1), (10177, 1), (859267, 1), (52437899, 1), (2584487767265781317813, 1), (15778400344354997994418419698270088123916926905054652752758194827714659, 1)]]

/-- `p` is prime. -/
theorem p_prime : Dsig.Sidecar.Prime.IsPrime p :=
  Dsig.Sidecar.Prime.check_sound (c := pCert) (by decide +kernel)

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

/-- `a ^ (p - 2)`, Fermat's inverse. -/
def Fp.invPow (a : Fp) : Fp := powBin a (p - 2)

/-- `a⁻¹` in `Fp` (`0⁻¹ = 0`): the extended Euclidean result when it checks against `a`, else
Fermat's `a ^ (p - 2)`. Euclid always checks for `a ≠ 0` (it is the fast path); the second branch
is what `Fp.mul_inv` rests on, so the definition is correct without a bound on Euclid's steps. -/
def Fp.inv (a : Fp) : Fp :=
  let t : Fp := Fin.ofNat p ((invGo 1000 p a.val 0 1) % (p : Int)).toNat
  if t * a = 1 then t else Fp.invPow a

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

/-- A square root of `a = a0 + a1 u` in `K[u]/(u² - β)` over a base square root `sq`, inverse
`inv` and `half = 2⁻¹`, if `a` is a square: with `n` a root of the norm `a0² - β a1²`,
`x0² = (a0 ± n) / 2` and `x1 = a1 / (2 x0)`; the candidate is returned only if it squares to `a`.
When `a1 = 0` the root is `√a0` or `√(-a0) u`. -/
def Quad.sqrtWith {K : Type} [CommRing K] [DecidableEq K] {β : K} (sq : K → Option K)
    (inv : K → K) (half : K) (a : Quad K β) : Option (Quad K β) :=
  let check (x : Quad K β) : Option (Quad K β) := if x * x = a then some x else none
  if a.c1 = 0 then
    match sq a.c0 with
    | some s => check ⟨s, 0⟩
    | none => match sq (-a.c0) with
      | some s => check ⟨0, s⟩
      | none => none
  else
    match sq (a.c0 * a.c0 - β * (a.c1 * a.c1)) with
    | none => none
    | some n =>
      let t := match sq ((a.c0 + n) * half) with
        | some x0 => some x0
        | none => sq ((a.c0 - n) * half)
      match t with
      | none => none
      | some x0 => check ⟨x0, a.c1 * inv (2 * x0)⟩

/-- A square root in `Fp2`, if `a` is a square (`Quad.sqrtWith` over `Fp.sqrt?`). -/
def Fp2.sqrt? (a : Fp2) : Option Fp2 := Quad.sqrtWith Fp.sqrt? Fp.inv Fp.half a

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
