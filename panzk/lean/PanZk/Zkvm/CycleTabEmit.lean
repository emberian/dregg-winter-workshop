import PanZk.Zkvm.CycleTab

/-! Write `CycleTab.ports` as `tab_step.ports`, after checking that the
`tab_step.wprog` beside it is `tabStepWprg` byte for byte. Run from panzk/lean:
`lake env lean -M 8000 --run PanZk/Zkvm/CycleTabEmit.lean ../crates/panzk-zkvm/artifacts`. -/

open PanZk.Zkvm.CycleTab PanZk.Bushel.Examples

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected the artifacts directory")
  let pinned ← IO.FS.readBinFile s!"{dir}/tab_step.wprog"
  if pinned.data != tabStepWprg.data then
    throw (IO.userError "tab_step.wprog is not tabStepWprg")
  IO.FS.writeBinFile s!"{dir}/tab_step.ports" (encodePorts ports)
