import Dsig.Emit.P256.Spec
import Dsig.Sidecar.Prime

/-!
# `Dsig.Curves.OrderCert` — kernel-checkable facts about the order of `E(F_p)`

`shamirFrom` continues the specification's double-and-add (`Curve.shamir`) from a given
accumulator, and `shamir_add` splits a long evaluation into pieces the kernel checks one at a time
(`n G = O` in `Dsig.Curves.P256Order`, `Dsig.Curves.Secp256k1Order`).

A short Weierstrass curve `y² = x³ + a x + b` over `F_p` has a point of order two exactly when the
cubic has a root. `qmul C` multiplies residues `c0 + c1 X + c2 X²` modulo `X³ + a X + b` and `p`,
`frob C` is `X^p` in that ring (square-and-multiply, `qpow`), and `NoRootCert C u` checks
`u (X^p - X) ≡ 1`. At a root `x` of the cubic every residue evaluates multiplicatively and
`x^p = x`, so the check would give `0 = 1`: the cubic has no root
(`DsigReal.Weierstrass.no_root`). The kernel evaluates the check for each curve.
-/

namespace Dsig.Curves.OrderCert

open Dsig.Emit.P256

set_option autoImplicit false

/-- `Curve.shamir` continued for `j` more bit positions from the accumulator `A` after `k`. -/
def shamirFrom (C : Curve) (K : Nat) (g q gq : Point) (b1 b2 : Nat → Bool) (A : Point) (k : Nat) :
    Nat → Point
  | 0 => A
  | j + 1 =>
    let acc := shamirFrom C K g q gq b1 b2 A k j
    C.pointAdd (C.pointAdd acc acc) (Curve.shamirSel g q gq (b1 (K - 1 - (k + j))) (b2 (K - 1 - (k + j))))

theorem shamir_add (C : Curve) (K : Nat) (g q gq : Point) (b1 b2 : Nat → Bool) (k : Nat) :
    ∀ j, C.shamir K g q gq b1 b2 (k + j) = shamirFrom C K g q gq b1 b2 (C.shamir K g q gq b1 b2 k) k j
  | 0 => rfl
  | j + 1 => by
    rw [← Nat.add_assoc, Curve.shamir, shamirFrom, shamir_add C K g q gq b1 b2 k j]

/-- `c0 + c1 X + c2 X²`. -/
abbrev Res := Nat × Nat × Nat

/-- The product modulo `X³ + a X + b` and `p`: `X³ = -a X - b`, `X⁴ = -a X² - b X`. -/
def qmul (C : Curve) (A B : Res) : Res :=
  let d0 := A.1 * B.1
  let d1 := A.1 * B.2.1 + A.2.1 * B.1
  let d2 := A.1 * B.2.2 + A.2.1 * B.2.1 + A.2.2 * B.1
  let d3 := A.2.1 * B.2.2 + A.2.2 * B.2.1
  let d4 := A.2.2 * B.2.2
  let na := (C.p - C.a % C.p) % C.p
  let nb := (C.p - C.b % C.p) % C.p
  ((d0 + nb * d3) % C.p, (d1 + na * d3 + nb * d4) % C.p, (d2 + na * d4) % C.p)

/-- `acc · base ^ e`, by square-and-multiply over at most `fuel` bits of `e`. -/
def qpow (C : Curve) : Nat → Nat → Res → Res → Res
  | 0, _, _, acc => acc
  | fuel + 1, e, base, acc =>
    if e = 0 then acc
    else qpow C fuel (e / 2) (qmul C base base) (if e % 2 = 1 then qmul C acc base else acc)

/-- `X^p`, for `p < 2^257`. -/
def frob (C : Curve) : Res := qpow C 257 C.p (0, 1, 0) (1, 0, 0)

/-- `u (X^p - X) ≡ 1` modulo `X³ + a X + b` and `p`. -/
def NoRootCert (C : Curve) (u : Res) : Bool :=
  qmul C u ((frob C).1, ((frob C).2.1 + C.p - 1) % C.p, (frob C).2.2) == (1, 0, 0)

end Dsig.Curves.OrderCert
