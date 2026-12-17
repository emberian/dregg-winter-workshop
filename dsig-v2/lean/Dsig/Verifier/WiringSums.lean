import Dsig.Compiler.UniformRowBlockSound

/-! # `Dsig.Verifier.WiringSums`: the sums the wiring verifier evaluates

`dsig_slab::wiring` weighs a strided block of copy or constant constraints by
`eq(r_k, k) · eq(r_b, b)` (instance `k`, bit `b`) and needs, at the point `ρ` its
sum-check ends at, the sum of `eq(ρ, position)` over the block under those weights.
This module states those sums as they are, term by term. They are what the
kernels of `Dsig.Verifier.WiringC` (the code `dsig-slab` runs) are proved equal
to, and what `Dsig.Verifier.WiringSpec` builds the wiring weight of a slab key
from.

`eqVec z i` is `eq(z, i)` on the low `z.length` bits of `i` in characteristic two
(`Dsig.Compiler.UniformRowBlockSound.eqVec`); it ignores higher bits of `i`. -/

namespace Dsig.Verifier.WiringSums

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.UniformRowBlockSound (eqVec)

set_option autoImplicit false

variable {F : Type} [LawfulCommRing F]

/-- `Σ_{k < count} eq(z, k) · eq(ρ, base + k · stride)`: one bit of each of `count`
instances, the instances `stride` apart. -/
def strideSum (z ρ : List F) (base stride count : Nat) : F :=
  sumTo (fun k => mul (eqVec z k) (eqVec ρ (base + k * stride))) count

/-- The part of a run of `width` bits from bit `lo` that lands in block `c` of
`2 ^ rb.length` positions: `Σ_{b < width, (lo + b) / 2^B = c} eq(rb, b) · eq(ρlo, lo + b)`,
`B = rb.length`. With `lo < 2^B` and `width ≤ 2^B` only `c = 0` and `c = 1` are
inhabited (the run stays in its word, or carries into the next). -/
def bitRun (rb ρlo : List F) (lo width c : Nat) : F :=
  sumTo (fun b => if (lo + b) / 2 ^ rb.length = c then mul (eqVec rb b) (eqVec ρlo (lo + b))
    else zero) width

/-- `Σ_{k < count} Σ_{b < width} eq(rk, k) · eq(rb, b) · eq(ρ, start + k · stride + b)`:
`count` runs of `width` bits, `stride` apart, from bit `start`. -/
def stridedSide (rk rb ρ : List F) (start stride count width : Nat) : F :=
  sumTo (fun k => sumTo (fun b =>
    mul (mul (eqVec rk k) (eqVec rb b)) (eqVec ρ (start + k * stride + b))) width) count

end Dsig.Verifier.WiringSums
