/- SPDX-License-Identifier: AGPL-3.0-or-later -/
import PanZk.Zkvm.CycleHashWork

/-! Write the bytes of `CycleHashWork.workJoin` and of its hash port. Run from panzk/lean:
`lake exe cycle-hashwork-emit ../../dsig-v2/crates/dsig-sheetpan/descriptors`. -/

open PanZk.Zkvm.CycleHashWork PanZk.Zkvm.WordCompile
open PanZk.Zkvm.CycleJournal (encodePort)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected descriptor directory")
  IO.FS.writeBinFile s!"{dir}/cycle_hashwork_join.wprg" (encodeWordCircuitWprg workJoin)
  IO.FS.writeBinFile s!"{dir}/cycle_hashwork_join.ports" (encodePort workJoinPort)
