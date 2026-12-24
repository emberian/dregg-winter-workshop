-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.RoutedNullifiersSlabEmit

/-!
# The routed spend circuit has a satisfying trace

`routedSpendCircuit_sat_implies_valid` says what a satisfying trace is. This file exhibits one, for
the smallest shape (`L = 1`, one slot an input, trees of one level): a spend at horizon `1` whose
first input is a note of amount `5` born in epoch `0`, at slot `0` of the note tree, with the block
`(0, 0)` in its one slot, opened in a gap tree whose root is at place `0` of the table of closed
roots; whose second input is a dummy; and which makes a note of `5` and a note of nothing.

The prover's words are written out below in the order of `adviceWords`. The rest of the trace is
computed by a run order (`Circuit.schedule`, `Step.exec`), on an array. A prover is given the
public values and commitments, and the emitted order (`routedSpendRun`) reads them; here they are
left to the order to compute, from the bank slots they are constrained equal to (`inputsHere`).
The four words a path's child must equal, and the two roots among the public words, are copied
from the bank slot that computes them, and the run is repeated until nothing changes. `satisfied`
then evaluates every row of the circuit, the bank's included, on the result. Two changed words
(a birth epoch that is not the block's first epoch, an amount that does not balance) are refused
by the same evaluation.

This is evaluation by the compiler, not a kernel proof: it is evidence that the statement's
hypothesis is inhabited, and a check of `adviceWords` and of the run order against the circuit.
-/

namespace PanZk.Pool.RoutedNullifiersSlab.Sat

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall

set_option autoImplicit false

/-- Run an order of definitions on an array of words. -/
def runOn (C : Circuit) (order : List Def) (arr : Array (BitVec 64)) : Array (BitVec 64) :=
  let x := C.ix
  order.foldl (fun a d =>
    match x.step (fun _ => none) d with
    | some st =>
      let w' := st.exec (fun i => a.getD i 0#64)
      st.dsts.foldl (fun a' dst => a'.setIfInBounds dst (w' dst)) a
    | none => a) arr

/-- Every row of the circuit, its blocks' included, holds of the words. -/
def satisfied (c : SlabCircuit) (arr : Array (BitVec 64)) : Bool :=
  let w := fun i => arr.getD i 0#64
  c.allAndRows.all fun r => (r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w == 0#64

/-- The smallest shape. -/
def shape : Params := ⟨1, 1, 4, 1, 1, 1⟩

def ones : BitVec 64 := BitVec.allOnes 64

/-- The four output words of bank slot `s`. -/
def out (s : Nat) : Nat := pubWords shape + s * 325 + 300

/-- One input's chosen words (`inputAdvice`): the dummy mask, the spend key, the guardian root, the
asset, the amount, the birth epoch, the salt, the leaf index; one level of the note tree's path;
one slot, holding block `(0, 0)` when `act` is all ones. The children that are hashes are left
zero here and copied in by `copies`. -/
def inputWordsOf (dummy : BitVec 64) (sk guard asset : List (BitVec 64)) (amt born : BitVec 64)
    (salt : List (BitVec 64)) (leafIdx act : BitVec 64) : List (BitVec 64) :=
  [dummy] ++ sk ++ guard ++ asset ++ [amt, born] ++ salt ++ [leafIdx] ++
  [ones, 0, 0, 0] ++ List.replicate 16 0 ++
  [act, ones, 0, 0, 0, 0, 1] ++ List.replicate 4 0 ++ List.replicate 4 ones ++ [0] ++
  [0, 0, 0, 0, 0] ++ [ones, 0, 0, 0] ++ List.replicate 16 0

def asset : List (BitVec 64) := [11, 12, 13, 14]

/-- The prover's words, in the order of `adviceWords shape`. -/
def advice : List (BitVec 64) :=
  asset ++
  inputWordsOf 0 [1, 2, 3, 4] [5, 6, 7, 8] asset 5 0 [21, 22, 23] 0 ones ++
  inputWordsOf ones [31, 32, 33, 34] [35, 36, 37, 38] asset 0 1 [41, 42, 43] (1#64 <<< 63) 0 ++
  [5, 51, 52, 53, 54, 0, 0, 0, 0, 61, 62, 63] ++ [0, 71, 72, 73, 74, 0, 0, 0, 0, 81, 82, 83]

/-- The public words that are not hashes: the scope, the horizon `1`, no asset and nothing out, a
binding. The roots are copied in by `copies`; the commitments (words `18 … 25`) and the values
(words `30 … 61`) are computed by the run. -/
def publicWords : List (BitVec 64) :=
  List.replicate 4 0 ++ [91, 92, 93, 94] ++ List.replicate 4 0 ++ [1] ++ List.replicate 4 0 ++ [0] ++
  List.replicate 8 0 ++ [95, 96, 97, 98] ++ List.replicate 32 0

/-- Where a hash goes: four words from bank slot `src` to words `dst …`. Input `i` has bank slots
`13 i …`: its commitment is slot `13 i + 2`, the note tree's root `13 i + 4`, the values of the
horizon's epoch `13 i + 5, 13 i + 6` and of the next `13 i + 7, 13 i + 8`, the gap tree's root
`13 i + 11` and the table's root `13 i + 12`. -/
def copies : List (Nat × Nat) :=
  let b := bodyBase shape + 8
  let per := inputWords shape
  let slot := 30 + 20 * shape.d + 4 * (shape.L + 1)
  [ (b + 24, out 2), (b + slot + 55, out 11), (b + per + 24, out 15), (b + per + slot + 55, out 24)
  , (0, out 4), (8, out 12) ]

/-- The words this run starts from: `runInputs` without the public commitments and values. -/
def inputsHere : List Nat :=
  (runInputs shape).filter fun i => !((18 ≤ i && i < 26) || (30 ≤ i && i < 62))

def copyAll (arr : Array (BitVec 64)) : Array (BitVec 64) :=
  copies.foldl (fun a p =>
    (List.range 4).foldl (fun a' k => a'.setIfInBounds (p.1 + k) (a'.getD (p.2 + k) 0#64)) a) arr

/-- An order that computes every word from `inputsHere`, checked by `runOkFast`. -/
def order? : Option (List Def) :=
  let C : Circuit := ⟨routedSpendCircuit shape, []⟩
  let order := C.schedule inputsHere
  if C.runOkFast (fun _ => none) inputsHere order then some order else none

/-- The trace of these chosen words: run and copy until the copies change nothing (at most six
times). `none` when the words are not as many as `runInputs` or the copies do not settle. -/
def trace (order : List Def) (advice : List (BitVec 64)) : Option (Array (BitVec 64)) :=
  let c := routedSpendCircuit shape
  let C : Circuit := ⟨c, []⟩
  let ins := runInputs shape
  if ins.length != (publicWords ++ advice).length then none
  else
    let start := (ins.zip (publicWords ++ advice)).foldl (fun a p => a.setIfInBounds p.1 p.2)
      (Array.replicate c.numWords 0#64)
    let rec go : Nat → Array (BitVec 64) → Option (Array (BitVec 64))
      | 0, _ => none
      | n + 1, a =>
        let ran := runOn C order a
        let next := copyAll ran
        if next == ran then some ran else go n next
    go 6 start

/-- Whether the trace of these chosen words satisfies every row of the circuit. -/
def holds (order : List Def) (advice : List (BitVec 64)) : Bool :=
  match trace order advice with
  | some a => satisfied (routedSpendCircuit shape) a
  | none => false

/-- Three traces under one order: the words above; the same with the first input's birth epoch `1`
(word 18) where its note's is `0`, so that the commitment follows the word but the slot's block
begins at epoch `0` and not at the birth epoch; and the same with the first input's amount `6`
(word 17), `6` in and `5` out. -/
def verdicts : Option (Bool × Bool × Bool) :=
  order?.map fun o => (holds o advice, holds o (advice.set 18 1), holds o (advice.set 17 6))

-- A real input with one block in its cover and a dummy input satisfy every row of the circuit;
-- the two changed traces do not.
#guard verdicts == some (true, false, false)

end PanZk.Pool.RoutedNullifiersSlab.Sat
