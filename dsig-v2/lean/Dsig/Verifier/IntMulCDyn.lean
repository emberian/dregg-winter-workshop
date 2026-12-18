import Dsig.Verifier.IntMulC
import Dsig.Verifier.IntMulCSound
import Dsig.Spine.IntMulSound.Instance

/-! # The multiplier statement's words as a `Plan`

`Dsig.Verifier.IntMulC.receive` reads a multiplier statement as words (the layout is in
`IntMulC`'s module doc). `decode` reads the same words back as the
`Dsig.Spine.IntMulSound.Plan` whose receiver `Plan.chain` is: `n`, `m`, and per group its row
count, the field's width `d` (word `3`), its products `(u, la, lb)` and linear terms `(v, lc)` (a weight is the number whose five
little-endian 64-bit limbs are its words) and its reads. A listed group's row `x` reads word
`k` of the row at `at + x rowW + k`; a strided group's row `p 2^i + x` reads
`hi 2^(s+i) + x 2^s + word(at + p rowW + k)`. Word `k` of run `ρ` in a row is the run's offset
among the row's words (`a_0, b_0, …, c_0, …`, each `⌈bits / 64⌉` words) plus `u`.

This is the statement side of the theorem that the compiled receiver at the model instance
(`Dsig.Verifier.IntMulCSound.model`) accepts exactly when `(decode w).chain` does and returns
its claims.
-/

namespace Dsig.Verifier.IntMulCDyn

open Dsig.Spine.IntMulSound

set_option autoImplicit false

variable (w : UInt64 → UInt64)

/-- Word `i` as a number. -/
def wd (i : Nat) : Nat := (w (UInt64.ofNat i)).toNat

/-- The weight whose five little-endian limbs are the words `o .. o + 4`. -/
def weightAt (o : Nat) : Nat := (List.range 5).foldr (fun i acc => wd w (o + i) * 2 ^ (64 * i) + acc) 0

/-- The words of a run of `b` bits. -/
def wordsOf (b : Nat) : Nat := (b + 63) / 64

/-- Group `g`'s record. -/
def grpAt (g : Nat) : Nat := wd w (4 + g)

/-- The products `(u, la, lb)` and linear terms `(v, lc)` of the group record at `o`. -/
def prodsAt (o : Nat) : List (Nat × Nat × Nat) :=
  (List.range (wd w (o + 1))).map fun k =>
    let p := o + 9 + 7 * k
    (weightAt w p, wd w (p + 5), wd w (p + 6))

def linsAt (o : Nat) : List (Nat × Nat) :=
  (List.range (wd w (o + 2))).map fun j =>
    let q := o + 9 + 7 * wd w (o + 1) + 6 * j
    (weightAt w q, wd w (q + 5))

/-- The bits of run `ρ` of the group record at `o` (`a_k`, `b_k`, then `c_j`). -/
def runBits (o ρ : Nat) : Nat :=
  let K := wd w (o + 1)
  if ρ < 2 * K then
    (if ρ % 2 = 0 then ((prodsAt w o).getD (ρ / 2) (0, 0, 0)).2.1 else ((prodsAt w o).getD (ρ / 2) (0, 0, 0)).2.2)
  else ((linsAt w o).getD (ρ - 2 * K) (0, 0)).2

/-- Where run `ρ` starts among a row's words, and a row's words. -/
def runOff (o ρ : Nat) : Nat := ((List.range ρ).map fun r => wordsOf (runBits w o r)).sum

def rowW (o : Nat) : Nat := runOff w o (2 * wd w (o + 1) + wd w (o + 2))

/-- The reads of the group record at `o`: the segment word of word `u` of run `ρ` in row `x`. -/
def rdAt (o : Nat) (ρ x u : Nat) : Nat :=
  let a0 := wd w (o + 4)
  let k := runOff w o ρ + u
  if wd w (o + 3) = 0 then wd w (a0 + x * rowW w o + k)
  else
    let s := wd w (o + 5)
    let i := wd w (o + 6)
    wd w (o + 7) * 2 ^ (s + i) + (x % 2 ^ i) * 2 ^ s + wd w (a0 + (x / 2 ^ i) * rowW w o + k)

/-- The group whose record is at `o`. -/
def shapeAt (o : Nat) : Shape where
  count := wd w o
  prods := prodsAt w o
  lins := linsAt w o
  rd := rdAt w o

/-- **The statement's plan.** The mask's width `d` is word `3`, the challenge field's width in
64-bit words: `IntMulC`'s `basisTab`, `maskCols` and `maskGather` lay out `d` words per column. -/
def decode : Plan where
  n := wd w 0
  m := wd w 1
  d := wd w 3
  groups := (List.range (wd w 2)).map fun g => shapeAt w (grpAt w g)

theorem decode_d : (decode w).d = wd w 3 := rfl

/-- A small statement: one listed group of one row, one `64 × 64` product of weight one and one
128-bit linear term, over `2^1` rows and `2^4` words. -/
def example1 : List UInt64 :=
  [1, 4, 1, 5, 5,
   1, 1, 1, 0, 27, 0, 0, 0, 0,
   1, 0, 0, 0, 0, 64, 64,
   1, 0, 0, 0, 0, 128,
   3, 5, 6, 7]

example :
    let P := decode (fun i => example1.getD i.toNat 0)
    P.n = 1 ∧ P.m = 4 ∧ P.d = 5 ∧ P.G = 1 ∧ (P.grp 0).count = 1 ∧ (P.grp 0).prods = [(1, 64, 64)]
      ∧ (P.grp 0).lins = [(1, 128)] ∧ (List.range 3).map (fun ρ => (P.grp 0).rd ρ 0 0) = [3, 5, 6]
      ∧ (P.grp 0).rd 2 0 1 = 7 := by
  decide +kernel

/-! ## Rounds

At the model instance a compiled round's next claim is the value at the challenge of the
polynomial `Dsig.Spine.IntMulSound.roundCoeffs` rebuilds from the sent values and the claim:
the step `scRunC` takes in `Plan.chain`. -/

section Rounds

open Dsig.Piop CommRingOps
open Dsig.Verifier.IntMulCSound (Env Model Tok model)

variable {F : Type} [Dsig.Piop.LawfulIntegralDomain F] [DecidableEq F] (env : Env F)

/-- **A compiled cubic round is `scRunC`'s step**: `cubicNext` at the model is `p(r)` for the
polynomial `roundCoeffs 3` of `[c0, c2, c3]` at the claim. -/
theorem cubicNext_eq (c c0 c2 c3 r : F) :
    IntMulC.cubicNext (H := Model env) c c0 c2 c3 r
      = UniPoly.eval ⟨roundCoeffs 3 c [c0, c2, c3]⟩ r := rfl

/-- **A compiled quadratic round is `scRunC`'s step** (`roundCoeffs 2` of `[c0, c2]`). -/
theorem quadNext_eq (c c0 c2 r : F) :
    IntMulC.quadNext (H := Model env) c c0 c2 r = UniPoly.eval ⟨roundCoeffs 2 c [c0, c2]⟩ r := rfl

end Rounds

end Dsig.Verifier.IntMulCDyn
