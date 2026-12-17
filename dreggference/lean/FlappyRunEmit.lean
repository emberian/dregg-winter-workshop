-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.FlappyRunSlabEmit

/-- `emit-flappy-run OUT`: write `flappyRunSlbcBytes`, the run attestation circuit that the
Flappy DREGGon WebAssembly prover and `dreggfi-devnetd` load as
`flappy-dreggon/wasm/descriptors/flappy_run_v1.slbc`. -/
def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "usage: emit-flappy-run OUT.slbc")
  IO.FS.writeBinFile out Dreggference.FlappyRunSlabEmit.flappyRunSlbcBytes
