import PanZk.Bushel.EscrowCell
import PanZk.Bushel.VoiceCell
import PanZk.Bushel.CapCell
import PanZk.Zkvm.WordSlab
import PanZk.Zkvm.LaneBytes
import Dsig.Compiler.SlabCircuitCodec

/-! Write each class step of the kit (`Kit.Class.circuit` under `Kit.Class.ports`, the escrow,
the voice and the capability) before and after the passes, for the lane tests of `panzk-zkvm`:

* `<name>_step_slab.slbc`: the step in the slab form (`PanZk.Zkvm.WordSlab.toSlab?`) with its
  ports (input state, published words, output state) as public words and every fixed word a row;
  `toSlab?_sat` and `fixedRows_sat` make its satisfying witnesses exactly the step's traces with
  those port values.
* `<name>_step_elim.slbc` and `.keep`: linear witness elimination (`stepElim`, related to the step
  by `stepElim_relation`), and per word the step's word it is.
* `<name>_step_lanes.slbc`, `.keep` and `.forms`: the lane form (`stepLanes`,
  `stepLanes_relation`), no public words, every port position a lane word, a constant or a free
  value (`PanZk.Zkvm.LaneBytes`).

No extra public words: a class's constant-one word is a fixed port (`Cell.ports`), which
`Kit.Class.circuit` alone does not force.

A circuit's bytes are written only when `decodeSlabCircuitSlbc` reads that circuit from them.

Run from panzk/lean: `lake exe panzk-class-lanes-emit ../crates/panzk-zkvm/artifacts`
(`scripts/emit-all`, job `panzk/class-lanes`). It prints words, rows and terms of each form. -/

open PanZk.Bushel PanZk.Bushel.Kit PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound PanZk.Zkvm.WordSlab
open PanZk.Zkvm.LaneBytes Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall Dsig.Compiler.SlabLinElim

variable {C S R Y : Type}

/-- Terms of the linear forms of rows. -/
def slabTerms (rows : List SlabAndRow) : Nat :=
  (rows.map fun r => r.a.terms.length + r.b.terms.length + r.c.terms.length).sum

def size (stem what : String) (c : SlabCircuit) : IO Unit :=
  IO.println s!"{stem} {what}: {c.numWords} words, {c.andRows.length} and rows, {c.mulRows.length} mul rows, {slabTerms c.andRows} terms, {c.pubIoWords.length} public words"

/-- Write `bytes` as the `SLBC` file `path` of `c`, if they decode to `c`. -/
def writeSlbc (path : String) (c : SlabCircuit) (bytes : ByteArray) : IO Unit := do
  match decodeSlabCircuitSlbc bytes with
  | some d => unless d = c do throw (IO.userError s!"{path} does not decode to the circuit")
  | none => throw (IO.userError s!"{path} does not decode")
  IO.FS.writeBinFile path bytes

/-- Write the three forms of the step of class `cl` as `<name>_step_{slab,elim,lanes}.*`. -/
def emitForms (dir name : String) (cl : Kit.Class C S R Y) : IO Unit := do
  let stem := s!"{name}_step"
  let c := cl.circuit
  let p := cl.ports
  IO.println s!"{stem}: {c.numWords} words, {c.andRows.length} and rows, {c.mulRows.length} mul rows, {p.stateIn.length} state words in and {p.stateOut.length} out, {p.pub.length} published, {p.fixed.length} fixed"
  let some sc := toSlab? c (portWords p []) (p.fixed.map fixedRow)
    | throw (IO.userError s!"{stem}: not in the slab form (a lane rotation)")
  size stem "slab" sc
  writeSlbc s!"{dir}/{stem}_slab.slbc" sc (encodeSlabCircuitSlbc sc)
  let some (c2, kept2) := stepElim c p [] | throw (IO.userError s!"{stem}: stepElim")
  size stem "elim" c2.base
  writeSlbc s!"{dir}/{stem}_elim.slbc" c2.base (encodeSlabCircuitSlbc c2.base)
  IO.FS.writeBinFile s!"{dir}/{stem}_elim.keep" (keptBytes kept2)
  let some (c3, forms, kept3) := stepLanes c p [] | throw (IO.userError s!"{stem}: stepLanes")
  size stem "lanes" c3.base
  let count (k : PortForm → Bool) := (forms.filter k).length
  IO.println s!"{stem} lanes: {forms.length} port positions: {count fun | .word _ => true | _ => false} words, {count fun | .const _ => true | _ => false} constants, {count fun | .free _ => true | _ => false} free values"
  let (slbc, keep, fs) := lanesBytes c3 forms kept3
  writeSlbc s!"{dir}/{stem}_lanes.slbc" c3.base slbc
  IO.FS.writeBinFile s!"{dir}/{stem}_lanes.keep" keep
  IO.FS.writeBinFile s!"{dir}/{stem}_lanes.forms" fs

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected the artifacts directory")
  emitForms dir "escrow" PanZk.Bushel.Escrow.cls
  emitForms dir "voice" PanZk.Bushel.Voice.cls
  emitForms dir "cap" PanZk.Bushel.Cap.cls
