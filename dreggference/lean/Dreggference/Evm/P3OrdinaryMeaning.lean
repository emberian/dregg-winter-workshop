-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3OrdinaryTape

/-!
# What the ordinary tape is meant to compute

The verifier closes the wiring sumcheck with the constant of the S03 program
and the multilinear extension of its weights (`NativePaymentSound.closeAt`).
This file states the part of both that belongs to the ordinary gates, the
gate bits from `64 * start` on, in two ways.

* `ordConst` and `ordMatrix` read it off `P3S03Program.system`'s own gate
  sides (`rowAt`, `constBit`, `linBit`): the extension over the gate bits of
  each side's constant bit, and of each side's weight on a table bit, the
  three sides joined by powers of `gamma`.
* `constantVal` and `matrixVal` are the same two values as plain sums over
  the compiler's lists `constEntries` and `entries`, with the equality
  weights `tab` of the row and word coordinates and the 64 by 64 bit map of
  each shift.

`inputs u v g pub` places a transcript's points and the statement on the 92
input registers the way `P3NativeOrdinary.progLayout` does: the statement
words enter projected on the bit weights of `u[0:6]`.
-/
namespace Dreggference.Evm.P3OrdinaryTape
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit
open Dreggference.Evm.P3S03Graph Dreggference.Evm.P3S03Program Dreggference.Evm.P3Linear

section Ring
variable {R : Type} [LawfulCommRing R]

/-- Inputs 0 and 1 are zero and one. -/
structure Inputs (inp : Nat → R) : Prop where
  zero : inp 0 = zero
  one : inp 1 = one

/-- The sum of a list. -/
def total (xs : List R) : R := xs.foldr add zero

/-! ## Sums over the compiler's lists -/

section Sums
variable (inp : Nat → R)

/-- The values of the bit coordinates of `u` and `v`, the row coordinates
below the two top ones, and the word coordinates. -/
def uLoV : List R := (uNodes.take 6).map inp
def vLoV : List R := (vNodes.take 6).map inp
def rV : List R := rNodes.map inp
def sV : List R := sNodes.map inp

/-- The power of `gamma` that joins a side: 1, `gamma`, `gamma²`. -/
def gPow (side : Nat) : R :=
  if side = 0 then one else if side = 1 then inp gammaNode else mul (inp gammaNode) (inp gammaNode)

/-- `Σ U[b] V[s]` over the (gate bit, table bit) pairs a shift copies. -/
def shiftVal (op : SlabShiftOp) : R :=
  total ((opMap op).map fun p => mul (tab (uLoV inp) p.1) (tab (vLoV inp) p.2))

/-- One (side, shift, row, word) entry of the matrix. -/
def entryVal (e : Nat × SlabShiftOp × Nat × Nat) : R :=
  mul (gPow inp e.1) (mul (shiftVal inp e.2.1) (mul (tab (rV inp) e.2.2.1) (tab (sV inp) e.2.2.2)))

/-- A constant word on the bit weights of `u[0:6]`. -/
def wordVal (c : BitVec 64) : R :=
  total ((List.range 64).map fun b => mul (bitVal (c.getLsbD b)) (tab (uLoV inp) b))

/-- One (side, constant, row) entry of the constant. -/
def constVal (e : Nat × BitVec 64 × Nat) : R :=
  mul (gPow inp e.1) (mul (tab (rV inp) e.2.2) (wordVal inp e.2.1))

/-- The all-ones left sides of the copies and of the 45 statement and zero
gates, and the projected statement words on the right sides of the first 44. -/
def fixedVal : R :=
  add (add (total ((List.range copies.length).map fun i => tab (rV inp) (copyRow + i)))
      (total ((List.range 45).map fun i => tab (rV inp) (publicRow + i))))
    (mul (gPow inp 2)
      (total ((List.range 44).map fun i => mul (tab (rV inp) (publicRow + i)) (inp (48 + i)))))

def matrixVal : R := mul (mul (total (entries.map (entryVal inp))) (inp 22)) (inp 23)

def constantVal : R :=
  mul (mul (add (total (constEntries.map (constVal inp))) (fixedVal inp)) (inp 22)) (inp 23)

end Sums

end Ring

/-! ## The ordinary part of the S03 program -/

variable {R : Type} [LawfulIntegralDomain R]

/-- The 92 input registers for a gate point `u` (22 coordinates), a table
point `v` (23 coordinates, the share selector last), `gamma` and a
statement. -/
def inputs (u v : List R) (g : R) (pub : List (BitVec 64)) (n : Nat) : R :=
  if n = 0 then zero
  else if n = 1 then one
  else if n < 24 then u.getD (n - 2) zero
  else if n < 47 then v.getD (n - 24) zero
  else if n = 47 then g
  else total ((List.range 64).map fun b =>
    mul (bitVal ((pub.getD (n - 48) 0#64).getLsbD b)) (tab (u.take 6) b))

/-- Gate bit `i` belongs to an ordinary gate. -/
def ordinaryBit (i : Nat) : Prop := 64 * start ≤ i

instance (i : Nat) : Decidable (ordinaryBit i) := inferInstanceAs (Decidable (64 * start ≤ i))

/-- The constant of the ordinary gates at a gate point: the three side
constants of each ordinary gate bit, joined by powers of `g`. -/
def ordConst (pub : List (BitVec 64)) (u : List R) (g : R) : R :=
  mle (fun i => if ordinaryBit i then
      add (constBit (rowAt pub (i / 64)).a (i % 64))
        (mul g (add (constBit (rowAt pub (i / 64)).b (i % 64))
          (mul g (constBit (rowAt pub (i / 64)).c (i % 64)))))
    else zero) u

/-- The weight of table bit `j` in the ordinary gates at a gate point. -/
def ordWeight (pub : List (BitVec 64)) (u : List R) (g : R) (j : Nat) : R :=
  mle (fun i => if ordinaryBit i then
      add (linBit (rowAt pub (i / 64)).a (i % 64) (unit j))
        (mul g (add (linBit (rowAt pub (i / 64)).b (i % 64) (unit j))
          (mul g (linBit (rowAt pub (i / 64)).c (i % 64) (unit j)))))
    else zero) u

/-- The matrix reading of the ordinary gates: the extension of their
weights over the 2^22 table bits at `w`. -/
def ordMatrix (pub : List (BitVec 64)) (u : List R) (g : R) (w : List R) : R :=
  mle (ordWeight pub u g) w

/-! ## The rest of the verifier's last check

The Keccak round gates (gate bits below `64 * start`) and the masks make up
the rest of `P3S03Program.system`'s constant and weights
(`constant_split`, `weight_split` in `P3OrdinarySplit`). -/

/-- `ordConst` for the round gates. -/
def roundConst (pub : List (BitVec 64)) (u : List R) (g : R) : R :=
  mle (fun i => if ¬ ordinaryBit i then
      add (constBit (rowAt pub (i / 64)).a (i % 64))
        (mul g (add (constBit (rowAt pub (i / 64)).b (i % 64))
          (mul g (constBit (rowAt pub (i / 64)).c (i % 64)))))
    else zero) u

/-- `ordWeight` for the round gates. -/
def roundWeight (pub : List (BitVec 64)) (u : List R) (g : R) (j : Nat) : R :=
  mle (fun i => if ¬ ordinaryBit i then
      add (linBit (rowAt pub (i / 64)).a (i % 64) (unit j))
        (mul g (add (linBit (rowAt pub (i / 64)).b (i % 64) (unit j))
          (mul g (linBit (rowAt pub (i / 64)).c (i % 64) (unit j)))))
    else zero) u

/-- `ordMatrix` for the round gates. -/
def roundMatrix (pub : List (BitVec 64)) (u : List R) (g : R) (w : List R) : R :=
  mle (roundWeight pub u g) w

/-- The weight of table bit `j` in the masks: the three endpoint masks scaled
by `l = u₀² + u₀` and joined by powers of `g`, and `e` times the rolling
blind of the round masks. -/
def maskWeight (basis : Nat → R) (u : List R) (g e : R) (j : Nat) : R :=
  let l := add (mul (u.headD zero) (u.headD zero)) (u.headD zero)
  add (add (mul l (maskField basis 0 (unit j)))
      (mul g (add (mul l (maskField basis 1 (unit j)))
        (mul g (mul l (maskField basis 2 (unit j)))))))
    (mul e (NativePaymentSound.blind (fun i => (roundMask basis i).packet (unit j)) 0 zero u))

/-- The extension of the mask weights over the table bits at `w`. -/
def maskMatrix (basis : Nat → R) (u : List R) (g e : R) (w : List R) : R :=
  mle (maskWeight basis u g e) w

end Dreggference.Evm.P3OrdinaryTape
