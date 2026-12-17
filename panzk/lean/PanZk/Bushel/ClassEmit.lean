import PanZk.Bushel.EscrowCell
import PanZk.Bushel.VoiceCell
import PanZk.Bushel.CapCell
import PanZk.Bushel.Home
import PanZk.Layerless.ChainClass

/-! Write the classes of the kit as the cycle registers them. For each class
`<name>_step.wprog` is its circuit (`Kit.Class.circuit`, as `WPRG` v1) and
`<name>_step.ports` its ports and hash ports (`Kit.Class.ports`,
`Kit.Class.hashPorts`, as `WPRT` v3): the escrow
(`Escrow.cls`), the voice (`Voice.cls`) and the capability (`Cap.cls`). A
class with Joins also has `<name>_join.wprog` and `<name>_join.ports`, its
Join program (`Kit.Join.circuit`, `Kit.Join.ports`), which the cycle
registers as the join program of the class's tree (`Cycle::register_tree`):
the capability (`Cap.join`). The home of the voice, the capability and the
escrow (`Kit.homeCls`, `PanZk.Bushel.Home`) is one class of the kit like the
others: `home_step.*` is its circuit and its ports and hash ports (every
class's, moved into the home), `home_join.*` the capability's Join at home
(`Kit.homeJoin`). The chain (`PanZk.Layerless.ChainProg.cls`) is `chain_step.*`, with two more
files: `chain_step.layout`, one line `name slot` for every operand, state word, refusal code and
domain constant (`ChainProg.layout`), so the host reads positions instead of mirroring them; and
`chain_step.hints`, the recipes of the block's quotient hints (`ChainProg.hintBytes`): `"CHNH"`,
`u32` version `2`, `u32` slot of the first bound word (`letBase`), `u32` number of the block's
bound words and each one's expression (bound word `j` is slot `letBase + j` and reads only slots
before its own), `u32` number of hints, then per hint in fill order `u32` number of operand slots
and each slot, `u32` number of numerator words and each word's expression (low word first), `u32`
number of divisor words and each word's expression. An expression is in prefix form: tag `u8` `0`
constant (`u64`), `1` slot (`u32`; a call or state word below `letBase`, a bound word from it), `2`
operation (`u8` add, sub, and, or, xor = `0 .. 4`, then both operands), `3` product (both
operands; not emitted), `4` comparison (`u8` `Pancake.Cmp` in declaration order, then both
operands; the value is `1` or `0`), `5` shift (`u8` lsl, lsr, asr, ror = `0 .. 3`, `u32` amount,
then the operand). Words wrap modulo `2 ^ 64`; all integers little-endian. A hint's numerator and
divisor are evaluated with the call's words as they stand after the hints before it. The hint
is the quotient of the numerator by the divisor, written low word first into its slots; the program accepts that value and no other (`ChainWords.quot_iff`). The
bytes are written only when they decode to a circuit of the same counters.
Run from panzk/lean: `lake exe panzk-class-emit ../crates/panzk-zkvm/artifacts`
(`scripts/emit-all`, job `panzk/class-steps`). `panzk-zkvm` registers each
with `cell::Class::kit`.

`lake exe panzk-class-emit sizes` prints what each part of each class costs
in and-rows. A compiled operation reads and writes its cells at fixed
addresses (`PanZk.Compile.FoldKnown`): loading a cell is a copy from its
port into its field slot and storing it a copy back. Most of a class's rows
are the branches of its operation tree: the word circuit of a branch
multiplexes every port of the environment, the cells and field slots
included, so rows grow with cells times guards. The escrow's fifty-five
cells and eleven operations are 22,322 rows (495 to load and refuse, 22,199
with every guard), against 1,641 for the tab step's twelve cells
(`panzk-cycle-tab-emit sizes`). -/

open PanZk.Bushel PanZk.Bushel.Kit PanZk.Zkvm.WordCompile

variable {C S R Y : Type}

/-- The and-row count of the circuit of `arms` over the cells of `cl`. -/
def rowsOf (cl : Kit.Class C S R Y) (arms : List (PArm Y)) : Nat :=
  (progCircuit cl.K.sg (padProg .small (dispatch cl.K arms))).andRows.length

/-- What each part of a class costs in rows. -/
def sizes (name : String) (cl : Kit.Class C S R Y) : IO Unit := do
  IO.println s!"{name}: no arm (load, reject): {rowsOf cl []}"
  for a in cl.parms do
    IO.println s!"{name}: arm {a.tag} alone: {rowsOf cl [a]} ({a.gs.length} guards)"
  IO.println s!"{name}: every arm, guards only: {rowsOf cl (cl.parms.map fun a => { a with body := .skip })}"
  IO.println s!"{name}: every arm: {rowsOf cl cl.parms}"

/-- Write `<stem>.wprog` and `<stem>.ports` for a circuit under its ports and hash ports. -/
def write (dir stem : String) (c : WordCircuit) (ports : PanZk.Zkvm.CycleSound.Ports)
    (hashes : List PanZk.Zkvm.CycleLanes.HashPort := []) : IO Unit := do
  IO.println s!"{stem}: {c.numWords} words, {c.andRows.length} and rows, {c.mulRows.length} mul rows, output offset {c.outputOffset}"
  let bytes := encodeWordCircuitWprg c
  match decodeWordCircuitWprg bytes with
  | .ok d =>
    if d.numWords != c.numWords || d.andRows.length != c.andRows.length ||
        d.mulRows.length != c.mulRows.length || d.outputOffset != c.outputOffset then
      throw (IO.userError s!"{stem}.wprog does not decode to the circuit")
  | .error _ => throw (IO.userError s!"{stem}.wprog does not decode")
  IO.FS.writeBinFile s!"{dir}/{stem}.wprog" bytes
  IO.FS.writeBinFile s!"{dir}/{stem}.ports" (PanZk.Zkvm.CycleTab.encodePorts ports hashes)
  IO.println s!"wrote {bytes.size} bytes"

/-- Write `<name>_step.wprog` and `<name>_step.ports` for a class. -/
def emit (dir name : String) (cl : Kit.Class C S R Y) : IO Unit :=
  write dir s!"{name}_step" cl.circuit cl.ports cl.hashPorts

/-- Write `<name>_join.wprog` and `<name>_join.ports` for a class's Joins. -/
def emitJoin (dir name : String) {cl : Kit.Class C S R Y} (j : Kit.Join cl) : IO Unit :=
  write dir s!"{name}_join" j.circuit j.ports

def main (args : List String) : IO Unit := do
  if args == ["sizes"] then
    sizes "escrow" PanZk.Bushel.Escrow.cls
    sizes "voice" PanZk.Bushel.Voice.cls
    sizes "cap" PanZk.Bushel.Cap.cls
    IO.println s!"cap: join: {PanZk.Bushel.Cap.join.circuit.andRows.length}"
    sizes "home" PanZk.Bushel.Kit.homeCls
    IO.println s!"home: join: {PanZk.Bushel.Kit.homeJoin.circuit.andRows.length}"
    sizes "chain" PanZk.Layerless.ChainProg.cls
    return
  let [dir] := args | throw (IO.userError "expected the artifacts directory")
  emit dir "escrow" PanZk.Bushel.Escrow.cls
  emit dir "voice" PanZk.Bushel.Voice.cls
  emit dir "cap" PanZk.Bushel.Cap.cls
  emitJoin dir "cap" PanZk.Bushel.Cap.join
  emit dir "home" PanZk.Bushel.Kit.homeCls
  emitJoin dir "home" PanZk.Bushel.Kit.homeJoin
  emit dir "chain" PanZk.Layerless.ChainProg.cls
  IO.FS.writeFile s!"{dir}/chain_step.layout" PanZk.Layerless.ChainProg.layoutText
  IO.FS.writeBinFile s!"{dir}/chain_step.hints" PanZk.Layerless.ChainProg.hintBytes
  IO.println s!"chain_step.hints: {PanZk.Layerless.ChainProg.hintBytes.size} bytes"
