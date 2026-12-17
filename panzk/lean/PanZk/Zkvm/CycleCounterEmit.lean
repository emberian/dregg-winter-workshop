import PanZk.Zkvm.CycleCounter

/-! Write the bytes of the gates of `PanZk.Zkvm.CycleCounter`. Build and run
from panzk/lean: `lake build cycle-gate-emit`, then
`.lake/build/bin/cycle-gate-emit ../../dsig-v2/crates/dsig-sheetpan/descriptors`. -/

open PanZk.Zkvm.CycleCounter PanZk.Zkvm.WordCompile

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected descriptor directory")
  IO.FS.writeBinFile s!"{dir}/cycle_gate.wprg" (encodeWordCircuitWprg stepGate)
  IO.FS.writeBinFile s!"{dir}/join_gate.wprg" (encodeWordCircuitWprg joinGate)
  IO.FS.writeBinFile s!"{dir}/tree_gate.wprg" (encodeWordCircuitWprg treeStepGate)
  IO.FS.writeBinFile s!"{dir}/quad_step_gate.wprg" (encodeWordCircuitWprg quadStepGate)
  IO.FS.writeBinFile s!"{dir}/quad_join_gate.wprg" (encodeWordCircuitWprg (quadJoinGate 2#64))
  IO.FS.writeBinFile s!"{dir}/quad_shared_gate.wprg" (encodeWordCircuitWprg (quadJoinGate 3#64))
