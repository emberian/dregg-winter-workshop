import Dsig.Compiler.SlabLinElim

/-!
# The lane form as bytes

A lane form (`PanZk.Zkvm.WordSlab.stepLanes`, `Dsig.Compiler.SlabLinElim.lanes`) is written as
three artifacts: the lane circuit as `SLBC` (no public words), its word map (`u32` LE per lane
word: the word of the step it is), and the port forms in port order (input state, published
words, output state, then any extra words), nine bytes each: a kind (`0` word, `1` constant, `2`
free value) and a `u64` LE payload (the lane word, the constant, or the free value's number).
The lane tests of `panzk-zkvm` read them.
-/

namespace PanZk.Zkvm.LaneBytes
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall Dsig.Compiler.SlabLinElim

/-- A port form as nine bytes. -/
def encodeForm (b : ByteArray) : PortForm → ByteArray
  | .word i => pushU64LE (b.push 0) (BitVec.ofNat 64 i)
  | .const c => pushU64LE (b.push 1) c
  | .free v => pushU64LE (b.push 2) (BitVec.ofNat 64 v)

/-- A word map as `u32` LE per word. -/
def keptBytes (kept : Array Nat) : ByteArray :=
  kept.foldl pushU32LE ByteArray.empty

/-- The lane form's three artifacts: the circuit, its word map and its port forms. -/
def lanesBytes (c : Circuit) (forms : List PortForm) (kept : Array Nat) :
    ByteArray × ByteArray × ByteArray :=
  (encodeSlabCircuitSlbc c.base, keptBytes kept, forms.foldl encodeForm ByteArray.empty)

end PanZk.Zkvm.LaneBytes
