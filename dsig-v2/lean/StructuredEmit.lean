-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabSupercompilePolicy

/-! # `structured-emit`: the circuits of `Dsig.Compiler.StructuredKernels`

Writes each `SLBC` circuit and its `SLRN` run order for the slab interpreter and the node bounty test.

The replay command checks the public relation and prompt-based witness
schedule of a hunter result. The listing determines how to price the costs.

    lake exe structured-emit <dir>
    lake exe structured-emit check-upgrade <given> <old.slbc> <new.slbc> <new.slrn> <new.passes>
-/

def main (args : List String) : IO UInt32 := do
  match args with
  | ["check-upgrade", n, old, new, ord, passes] =>
    let some given := n.toNat?
      | IO.eprintln "expected a nonnegative number of given public words"; return 2
    let some (a, b) := Dsig.Compiler.SlabSupercompileCodec.checkUpgradeFrom given
        (← IO.FS.readBinFile old) (← IO.FS.readBinFile new)
        (← IO.FS.readBinFile ord) (← IO.FS.readBinFile passes)
      | IO.eprintln "the submitted passes or run order failed the upgrade check"; return 1
    IO.println s!"before {repr a}"
    IO.println s!"after  {repr b}"
    return 0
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
    IO.eprintln "usage: structured-emit <dir> | check-upgrade <given> <old.slbc> <new.slbc> <new.slrn> <new.passes>"
    return 2
