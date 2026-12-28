import Dsig.Sheetpan.Weight

/-!
# `Dsig.Sheetpan.RingCoeffs`: the ring coefficients at alpha

The weight of a claim takes 320 coefficients, `c_i = t_(i % 5) s_(i % 64)`
(`BinPcsVerify.frobCoeffs`). `s_a = sum_(u < 64) alpha ^ u d_u ^ (2 ^ a)` over
the trace-dual basis `d` of the powers of `X`, and that sum has a closed form:
with `x = X ^ (2 ^ a)` and `m` the modulus of `GF(2^64)`,
`s_a (alpha + x) (x ^ 2 + 1) = m(alpha)`, and `s_a = 1` where alpha is `x`.
So four rows a coefficient hold `s_a`: the denominator, its inverse if it has
one, and the two equations.

One region over segment 0, cells numbered 512 to a lane, every row on lane 0.
Parameters: `0` the region's lane variables, `1` the cell of alpha, `2` the
first own cell. Own cells: `alpha ^ 3`; for each `a` the denominator, its
inverse, their product and `s_a`; `alpha ^ 192`; five products for each `t_b`;
the 320 coefficients. The inverses and the `s_a` are the prover's.
`Dsig.Sheetpan.RingCoeffsSound` states the coefficients.
-/

namespace Dsig.Sheetpan.RingCoeffs

open Dsig.Piop (CommRingOps)
open Dsig.BinField (GF2_64 sqIter)
open Dsig.Spine.BinPcsVerify (dualYFrob)
open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Fibers
open Dsig.Sheetpan.Forest (P lin)

set_option autoImplicit false

/-- `X ^ (2 ^ a)`. -/
def x (a : Nat) : GF2_64 := sqIter GF2_64.X a
/-- `x ^ 2 + 1`, the modulus' derivative at `x`. -/
def slope (a : Nat) : GF2_64 := CommRingOps.add (CommRingOps.mul (x a) (x a)) CommRingOps.one

/-- Own cell `i`, and alpha after `frob` squarings. -/
def own (i : Nat) (frob : Nat := 0) : TTerm := { (Forest.atT (P 2 + .lit i)) with frob := .lit frob }
def alpha (frob : Nat) : TTerm := { (Forest.atT (P 1)) with frob := .lit frob }

def cube : Nat := 0
def denominator (a : Nat) : Nat := 1 + 4 * a
def inverse (a : Nat) : Nat := 2 + 4 * a
def product (a : Nat) : Nat := 3 + 4 * a
def dual (a : Nat) : Nat := 4 + 4 * a
def alpha192 : Nat := 257
def scaled (b v : Nat) : Nat := 258 + 5 * b + v
def coefficient (i : Nat) : Nat := 283 + i
/-- How many cells the rows take. -/
def ownCells : Nat := 603

def define (a b : TLin) (out : Nat) : TRow := { start := 0, count := 1, a, b, c := lin [own out], dst := some 0 }

/-- `m(alpha)`: the modulus is `X^64 + X^4 + X^3 + X + 1`. -/
def modulus : List TTerm := [alpha 6, alpha 2, own cube, alpha 0]

def dualRows (a : Nat) : List TRow :=
  [define (lin [alpha 0] (word (x a))) (lin [] (word (slope a))) (denominator a),
   define (lin [own (denominator a)]) (lin [own (inverse a)]) (product a),
   { start := 0, count := 1, a := lin [own (product a)] Forest.one, b := lin [own (dual a)] Forest.one, c := lin [] },
   { start := 0, count := 1, a := lin [own (denominator a)], b := lin [own (dual a)], c := lin modulus Forest.one }]

/-- `alpha ^ (64 v)`. -/
def power (v : Nat) : TLin :=
  match v with
  | 0 => lin [] Forest.one
  | 1 => lin [alpha 6]
  | 2 => lin [alpha 7]
  | 3 => lin [own alpha192]
  | _ => lin [alpha 8]

/-- The element of `GF(2^5)` with coefficient mask `m`. -/
def maskOf (m : Nat) : Limbs :=
  let bit := fun d => if m.testBit d then (1 : UInt64) else 0
  { c0 := bit 0, c1 := bit 1, c2 := bit 2, c3 := bit 3, c4 := bit 4 }
def scaledRow (b v : Nat) : TRow := define (power v) (lin [] (maskOf ((dualYFrob b).getD v 0))) (scaled b v)

def coefficientRow (i : Nat) : TRow :=
  define (lin [own (dual (i % 64))]) (lin ((List.range 5).map fun v => own (scaled (i % 5) v))) (coefficient i)

def rows : List TRow :=
  define (lin [alpha 0]) (lin [alpha 1]) cube :: ((List.range 64).flatMap dualRows ++
    [define (lin [alpha 6]) (lin [alpha 7]) alpha192] ++
    ((List.range 5).flatMap fun b => (List.range 5).map (scaledRow b)) ++ (List.range 320).map coefficientRow)

def coefficients : Tmpl :=
  .one (.region { seg := 0, laneVars := P 0, slotVars := 9, tailEnd := some 0, rows := ofList rows })

end Dsig.Sheetpan.RingCoeffs
