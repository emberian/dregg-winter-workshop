import PanZk.Solana.FoldStepRows
import Dsig.Compiler.SlabBlock

/-!
# `PanZk.Solana.FoldStepBlocks` — the Step program with its 49 BLAKE3 compressions as one block

`FoldStepRows.stepRows` writes the rows of `Blake3Slab.compressRows` 49 times through
`FoldRows.comp`: 16 chunk slots (`FoldChunk.slotRows`), one parent (`FoldMerge.mergeRows`) and 32
root blocks (`FoldFinish.xofRows`). Each copy reads its inputs at its caller's words, and the
copies differ in which caller words those are (the parent reads one constant word for two of its
parameters), so they are not instances of one template as written.

`stepBlocked` is `Dsig.Compiler.SlabCall.gather` of the Step program: each compression is
rewired to read its 32 inputs at 32 port words of its own (`portsAt`), with a row tying each
port to its caller word; the words outside the compressions are packed in order from word 0 (so
the state words keep their indices); each compression's 800 words and its ports move to a slot of
1024 words after them; the 49 compressions become one uniform block of count 49.

* `stepBlocked_sound`: a satisfying witness of the result, read through `stepLayout.place`,
  satisfies the Step program.
* `stepBlocked_complete`: a satisfying witness of the Step program gives one of the result.
* `PanZk.Solana.FoldBlocksCycle.stepBlocked_acts`: a Step key registering the blocked circuit as
  `Program::from_lean_slbc` reads it performs `Fold.Acts`, the statement `stepCircuit_acts` makes
  of the program written out.
-/

namespace PanZk.Solana.FoldStep

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall
open PanZk.Solana.Fold (stateWords)

set_option autoImplicit false

/-- The Step program's rows as a slab circuit. Its public words are its ports in order: the
state in, then the state out. -/
def stepSlab : Circuit :=
  ⟨{ numWords := stepWords, pubIoWords := List.range stateWords ++ (List.range stateWords).map (· + outB),
     andRows := stepRows }, []⟩

/-- The 49 compressions of `stepRows`: where each reads its inputs and where it writes. -/
def comps : List (Blake3Slab.Inputs × Nat) :=
  (List.range 16).map (fun j => (slotIn constB (stageB 2) absorbB j, slotBase absorbB j)) ++
  [(mergeIn constB mergeB, mergeB + 314)] ++
  (List.range 32).map fun t => (xofIn constB (stageB 4) finishB t, finishB + 200 + compWords * t)

/-- A compression's inputs at the 32 words from `p`: chaining value, message, parameters, IV. -/
def portsAt (p : Nat) : Blake3Slab.Inputs where
  cv := fun i => p + i.val
  msg := fun i => p + 8 + i.val
  param := fun k => p + 24 + k.val
  iv := fun k => p + 28 + k.val

/-- Each port word of the inputs at `p` and the caller word it stands for in `x`. -/
def portPairs (p : Nat) (x : Blake3Slab.Inputs) : List (Nat × Nat) :=
  (List.finRange 8).map (fun i => (p + i.val, x.cv i)) ++
  (List.finRange 16).map (fun i => (p + 8 + i.val, x.msg i)) ++
  (List.finRange 4).map (fun k => (p + 24 + k.val, x.param k)) ++
  (List.finRange 4).map fun k => (p + 28 + k.val, x.iv k)

/-- The compressions at slots of 1024 words, their ports from `stepWords`. -/
def stepLayout : SlotLayout := .packed (comps.map (·.2)).toArray compWords 32 stepWords 10 stepWords

def subs : List (List SlabAndRow × List SlabAndRow) :=
  comps.mapIdx fun q xn => (comp xn.1 xn.2, comp (portsAt (stepWords + 32 * q)) xn.2)

def pairs : List (Nat × Nat) :=
  (comps.mapIdx fun q xn => portPairs (stepWords + 32 * q) xn.1).flatten

/-- The Step program with its compressions as one block, if every step of `gather` checks. -/
def stepBlocked : Option Circuit := gather stepLayout subs pairs stepSlab

/-- **The blocked program enforces the Step program.** Who discharges `h`: the emitter, which
writes the circuit `stepBlocked` returns. -/
theorem stepBlocked_sound {c : Circuit} (h : stepBlocked = some c) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (hs : c.Sat pubIo w) : stepSlab.Sat pubIo fun i => w (stepLayout.place i) :=
  gather_sound h pubIo w hs

/-- **The blocked program has a witness whenever the Step program does.** -/
theorem stepBlocked_complete {c : Circuit} (h : stepBlocked = some c) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (hs : stepSlab.Sat pubIo w) :
    c.Sat pubIo fun k => w (portSrc pairs (stepLayout.unplace k)) :=
  gather_complete h pubIo w hs

end PanZk.Solana.FoldStep

#assert_std_axioms PanZk.Solana.FoldStep.stepBlocked_sound PanZk.Solana.FoldStep.stepBlocked_complete
