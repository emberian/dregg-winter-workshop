import Dsig.Compiler.DarkFbaMembraneEmit

/-!
# `futamura-emit`: the residual-membrane descriptors `panzk-zkvm` pins

Writes the four `SLBC` files `panzk/crates/panzk-zkvm/src/residual_membrane.rs` includes from
`panzk/crates/panzk-zkvm/descriptors/`: the three of `FutamuraSlabEmit.slbcArtifacts` and
`futamura_membrane_dark_fba_h10.slbc` (`DarkFbaMembraneEmit.darkFbaClearingSlbcBytes`).

    lake exe futamura-emit <dir>
-/

open Dsig.Compiler

def main (args : List String) : IO UInt32 := do
  match args with
  | [dir] =>
    let files := FutamuraSlabEmit.slbcArtifacts ++
      [("futamura_membrane_dark_fba_h10.slbc", DarkFbaMembraneEmit.darkFbaClearingSlbcBytes)]
    for (name, bytes) in files do
      IO.FS.writeBinFile s!"{dir}/{name}" bytes
      IO.println s!"{name}: {bytes.size} bytes"
    return 0
  | _ =>
    IO.eprintln "usage: futamura-emit <dir>"
    return 2
