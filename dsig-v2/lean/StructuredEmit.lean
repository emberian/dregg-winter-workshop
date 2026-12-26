-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabSupercompilePolicy

/-! # `structured-emit`: the circuits of `Dsig.Compiler.StructuredKernels`

Writes each `SLBC` circuit and its `SLRN` run order for the slab interpreter and the node bounty test.

    lake exe structured-emit <dir>
-/

def main (args : List String) : IO UInt32 := do
  match args with
  | [dir] =>
    let files := Dsig.Compiler.StructuredKernels.artifacts
    if files.length ≠ 8 then
      IO.eprintln "a kernel has no circuit or no run order"
      return 1
    let some (c, o) := Dsig.Compiler.SlabSupercompilePolicy.listing 64 Dsig.Compiler.SlabSupercompilePolicy.lengthsAtPrice
      | IO.eprintln "the public price policy has no checked run order"; return 1
    for (name, bytes) in files ++ [("structured_priced_lengths.slbc", c), ("structured_priced_lengths.slrn", o)] do
      IO.FS.writeBinFile s!"{dir}/{name}" bytes
      IO.println s!"{name}: {bytes.size} bytes"
    return 0
  | _ =>
    IO.eprintln "usage: structured-emit <dir>"
    return 2
