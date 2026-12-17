import PanZk.Zkvm.CycleJournal

/-! Write the bytes of `CycleJournal.journalStep` and of its hash port. Run from panzk/lean:
`lake env lean -M 8000 --run PanZk/Zkvm/CycleJournalEmit.lean ../../dsig-v2/crates/dsig-sheetpan/descriptors`. -/

open PanZk.Zkvm.CycleJournal PanZk.Zkvm.WordCompile

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected descriptor directory")
  IO.FS.writeBinFile s!"{dir}/cycle_journal.wprg" (encodeWordCircuitWprg journalStep)
  IO.FS.writeBinFile s!"{dir}/cycle_journal.ports" (encodePort journalPort)
