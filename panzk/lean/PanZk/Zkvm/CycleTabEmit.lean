import PanZk.Zkvm.CycleTab

/-! Write the tab's compiled circuits and the ports the cycle registers for its
step: `tab_step.wprog` (`tabStepWprg`, the total tab step), `tab_step.ports`
(`CycleTab.ports` as `WPRT` v3) and `tab_escrow.wprog` (`tabWprg`, the tab
escrow `tabProg`). A `WPRG` file is written only when its bytes decode to a
circuit of the same counters. Run from panzk/lean:
`lake exe panzk-cycle-tab-emit ../crates/panzk-zkvm/artifacts`.

`lake exe panzk-cycle-tab-emit sizes` prints the words and and-rows of each
circuit. -/

open PanZk.Zkvm.CycleTab PanZk.Bushel PanZk.Bushel.Examples PanZk.Zkvm.WordCompile

/-- One line of `sizes`. -/
def sizeLine (name : String) (c : WordCircuit) : String :=
  s!"{name}: {c.numWords} words, {c.andRows.length} and rows, {c.mulRows.length} mul rows, output offset {c.outputOffset}"

/-- Write `bytes`, the `WPRG` encoding of `c`, after checking that they decode to a circuit of
`c`'s counters. -/
def writeWprg (path : String) (c : WordCircuit) (bytes : ByteArray) : IO Unit := do
  match decodeWordCircuitWprg bytes with
  | .ok d =>
    if d.numWords != c.numWords || d.andRows.length != c.andRows.length ||
        d.mulRows.length != c.mulRows.length || d.outputOffset != c.outputOffset then
      throw (IO.userError s!"{path} does not decode to the circuit")
  | .error _ => throw (IO.userError s!"{path} does not decode")
  IO.FS.writeBinFile path bytes
  IO.println s!"wrote {path}: {bytes.size} bytes"

def main (args : List String) : IO Unit := do
  let step := opCircuit tabStepSrc tabStepBody
  let tab := opCircuit tabProgSrc tabProgBody
  if args == ["sizes"] then
    IO.println (sizeLine "tab step (tab_step.wprog)" step)
    IO.println (sizeLine "tab escrow (tab_escrow.wprog)" tab)
    return
  let [dir] := args | throw (IO.userError "expected the artifacts directory, or sizes")
  writeWprg s!"{dir}/tab_step.wprog" step tabStepWprg
  writeWprg s!"{dir}/tab_escrow.wprog" tab tabWprg
  IO.FS.writeBinFile s!"{dir}/tab_step.ports" (encodePorts ports)
  IO.println s!"wrote {dir}/tab_step.ports"
