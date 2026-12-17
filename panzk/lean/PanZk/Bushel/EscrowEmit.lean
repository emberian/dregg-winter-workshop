import PanZk.Bushel.EscrowCell

/-! Write the escrow class as the cycle registers it: `escrow_step.wprog`
(`Escrow.circuit` as `WPRG` v1) and `escrow_step.ports` (`Escrow.ports` as
`WPRT` v1). The bytes are written only when the written bytes decode to a
circuit of the same counters. Run from panzk/lean:
`lake exe panzk-escrow-emit ../crates/panzk-zkvm/artifacts`.

`lake exe panzk-escrow-emit sizes` prints what each part of the class costs
in and-rows. The compiled operation reads and writes its cells at fixed
addresses: `progCircuit` is the circuit of `entryWordRegion`, where loading
a cell is a copy from its port into its field slot and storing it a copy
back (`PanZk.Compile.FoldKnown`). At fifty-five cells: loading them and
refusing is 495 rows, the guards of all eleven operations bring the circuit
to 22,199, and their bodies with the stores of the cells they write to
22,322 (and 13 multiplication rows), against 1,641 for the tab step's twelve
cells (`panzk-cycle-tab-emit sizes`). Most of it is the branches of the
operation tree: the word circuit of a branch multiplexes every port of the
environment, the cells and field slots included. `scripts/emit-all` writes
the two files (job `panzk/escrow-step`). -/

open PanZk.Bushel PanZk.Bushel.Kit PanZk.Bushel.Escrow PanZk.Zkvm.WordCompile

/-- The and-row count of the circuit of a program over the escrow's cells. -/
def rowsOf (p : BushelProg) : Nat := (progCircuit sg (padProg .small p)).andRows.length

/-- `panzk-escrow-emit sizes`: what each part of the class costs in rows. -/
def sizes : IO Unit := do
  IO.println s!"no arm (load, reject): {rowsOf (dispatch shape [])}"
  for a in parms do
    IO.println s!"arm {a.tag} alone: {rowsOf (dispatch shape [a])} ({a.gs.length} guards)"
  IO.println s!"every arm, guards only: {rowsOf (dispatch shape (parms.map fun a => { a with body := .skip }))}"
  IO.println s!"every arm: {rowsOf escrowProg}"

def main (args : List String) : IO Unit := do
  if args == ["sizes"] then
    sizes
    return
  let [dir] := args | throw (IO.userError "expected the artifacts directory")
  let c := circuit
  IO.println s!"escrow step: {c.numWords} words, {c.andRows.length} and rows, {c.mulRows.length} mul rows, output offset {c.outputOffset}"
  let bytes := encodeWordCircuitWprg c
  match decodeWordCircuitWprg bytes with
  | .ok d =>
    if d.numWords != c.numWords || d.andRows.length != c.andRows.length ||
        d.mulRows.length != c.mulRows.length || d.outputOffset != c.outputOffset then
      throw (IO.userError "escrow_step.wprog does not decode to the circuit")
  | .error _ => throw (IO.userError "escrow_step.wprog does not decode")
  IO.FS.writeBinFile s!"{dir}/escrow_step.wprog" bytes
  IO.FS.writeBinFile s!"{dir}/escrow_step.ports" (PanZk.Zkvm.CycleTab.encodePorts ports)
  IO.println s!"wrote {bytes.size} bytes"
