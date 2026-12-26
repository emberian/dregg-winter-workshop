import PanZk.Zkvm.CycleSegment
import PanZk.Zkvm.CycleHashBank

/-! Emit the segment fragments and the shared hash port router. Run from panzk/lean:
`lake exe panzk-cycle-segment-emit ../crates/panzk-zkvm/artifacts` (lean_exe in lakefile.toml). -/

open PanZk.Zkvm.CycleSegment PanZk.Zkvm.WordCompile

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected artifact directory")
  IO.FS.writeBinFile s!"{dir}/segment_step.wprg" (encodeWordCircuitWprg segStep)
  IO.FS.writeBinFile s!"{dir}/segment_join.wprg" (encodeWordCircuitWprg segJoin)
  IO.FS.writeBinFile s!"{dir}/segment_route.wprg" (encodeWordCircuitWprg PanZk.Zkvm.CycleHashBank.route)
