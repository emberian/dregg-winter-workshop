-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmDagTally

/-! `semvm-root-bound-emit OUT_DIR`: the `sem_vm` books that open `pre_root` through their entry
(`SVR1`, `PanZk.Zkvm.SemVmRootBound`), and `root_book_digests.txt`, one line per book: its file name
and the digest that names it in a statement.

* `dag_tally.semroot`: adding to one leaf of a committed tree (`PanZk.Zkvm.SemVmDagTally`). -/

open PanZk.Zkvm

def main (args : List String) : IO UInt32 := do
  match args with
  | [outDir] =>
    IO.FS.createDirAll outDir
    IO.FS.writeBinFile s!"{outDir}/dag_tally.semroot" SemVmDagTally.tallyRootBook
    IO.FS.writeFile s!"{outDir}/root_book_digests.txt"
      s!"dag_tally.semroot {String.join (SemVmDagTally.tallyDigest.map SemVmBookDigest.hexByte)}\n"
    IO.println s!"SEMROOT {outDir}/dag_tally.semroot (bytes={SemVmDagTally.tallyRootBook.size})"
    for r in (SemVmDagTally.tallyBook SemVmDagTally.depth).regions do
      IO.println s!"  region {r.src.name}: words={r.circuit.numWords}, andRows={r.circuit.andRows.length}, effects={r.effects.length}"
    return 0
  | _ =>
    IO.eprintln "usage: semvm-root-bound-emit OUT_DIR"
    return 2
