import PanZk.Zkvm.CycleSegment

/-! Write the bytes of `CycleSegment.segStep` and `CycleSegment.segJoin`. Run from panzk/lean:
`lake exe panzk-cycle-segment-emit ../crates/panzk-zkvm/artifacts` (lean_exe in lakefile.toml). -/

open PanZk.Zkvm.CycleSegment PanZk.Zkvm.WordCompile

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected artifact directory")
  IO.FS.writeBinFile s!"{dir}/segment_step.wprg" (encodeWordCircuitWprg segStep)
  IO.FS.writeBinFile s!"{dir}/segment_join.wprg" (encodeWordCircuitWprg segJoin)
