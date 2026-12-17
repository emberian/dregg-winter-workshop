import PanZk.Zkvm.CycleCount

/-! Write the bytes of `CycleCount.counterStep`. Run from panzk/lean:
`lake env lean -M 8000 --run PanZk/Zkvm/CycleCountEmit.lean ../../dsig-v2/crates/dsig-sheetpan/descriptors`. -/

open PanZk.Zkvm.CycleCount PanZk.Zkvm.WordCompile

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected descriptor directory")
  IO.FS.writeBinFile s!"{dir}/cycle_counter.wprg" (encodeWordCircuitWprg counterStep)
