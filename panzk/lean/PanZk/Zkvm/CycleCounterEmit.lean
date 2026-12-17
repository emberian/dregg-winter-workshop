import PanZk.Zkvm.CycleCounter

/-! Write the bytes of `CycleCounter.stepGate`, `CycleCounter.joinGate` and
`CycleCounter.treeStepGate`. Run from panzk/lean:
`lake env lean -M 8000 --run PanZk/Zkvm/CycleCounterEmit.lean ../../dsig-v2/crates/dsig-sheetpan/descriptors`. -/

open PanZk.Zkvm.CycleCounter PanZk.Zkvm.WordCompile

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected descriptor directory")
  IO.FS.writeBinFile s!"{dir}/cycle_gate.wprg" (encodeWordCircuitWprg stepGate)
  IO.FS.writeBinFile s!"{dir}/join_gate.wprg" (encodeWordCircuitWprg joinGate)
  IO.FS.writeBinFile s!"{dir}/tree_gate.wprg" (encodeWordCircuitWprg treeStepGate)
