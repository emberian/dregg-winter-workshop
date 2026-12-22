-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmTwistBooks

/-! `semvm-twist-emit OUT_DIR`: the `sem_vm` books with memory ports
(`PanZk.Zkvm.SemVmTwistBooks.books`), each refused unless every region has the shape `sem_vm` loads
(`twistShapeOk`). One line per region: its words, rows, effects, and the words its cells take. -/

open PanZk.Zkvm PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmTwistBooks

def main (args : List String) : IO UInt32 := do
  match args with
  | [outDir] =>
    IO.FS.createDirAll outDir
    for (fname, book) in books do
      let regs := book.regions
      for r in regs do
        unless twistShapeOk r.effects do
          IO.eprintln s!"{fname}: region {r.src.name} does not have the memory-access shape"
          return 1
      let bytes := encodeSemBookWith book regs
      IO.FS.writeBinFile s!"{outDir}/{fname}" bytes
      IO.println s!"SEMBOOK {outDir}/{fname} (name={book.name}, regions={regs.length}, bytes={bytes.size})"
      for r in regs do
        let cells := ((portsOf r.effects).map (·.2.length)).sum
        IO.println s!"  region {r.src.name}: words={r.circuit.numWords}, andRows={r.circuit.andRows.length}, effects={r.effects.length}, ports={(portsOf r.effects).length}, cells={cells}, carried={r.src.ncarry}"
    return 0
  | _ =>
    IO.eprintln "usage: semvm-twist-emit OUT_DIR"
    return 2
