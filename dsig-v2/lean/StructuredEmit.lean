-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.StructuredKernels

/-! # `structured-emit`: the circuits of `Dsig.Compiler.StructuredKernels`

Writes each `SLBC` circuit and its `SLRN` run order for `crates/dsig-slab/tests/structured_kernels.rs`.

    lake exe structured-emit <dir>
-/

def main (args : List String) : IO UInt32 := do
  match args with
  | [dir] =>
    let files := Dsig.Compiler.StructuredKernels.artifacts
    if files.length ≠ 4 then
      IO.eprintln "a kernel has no circuit or no run order"
      return 1
    for (name, bytes) in files do
      IO.FS.writeBinFile s!"{dir}/{name}" bytes
      IO.println s!"{name}: {bytes.size} bytes"
    return 0
  | _ =>
    IO.eprintln "usage: structured-emit <dir>"
    return 2
