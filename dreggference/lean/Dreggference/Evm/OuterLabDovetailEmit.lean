-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.OuterLabDovetailVerifier

/-! `emit-outerlab-dovetail-evm [dir]`: writes `OuterLabDovetailVerifierN<log_n>.bin` (runtime
bytecode, `Dreggference.Evm.OuterLabDovetailVerifier.progFor`) for every shape of
`OuterLabDovetail.Kat.profiles`, default directory `../evm/artifacts`. -/

open Dreggference.Evm EvmDsl

def main (args : List String) : IO UInt32 := do
  let outDir : System.FilePath := args.head?.getD "../evm/artifacts"
  IO.FS.createDirAll outDir
  for p in OuterLabDovetail.Kat.profiles do
    let name := s!"OuterLabDovetailVerifierN{p.numVars}"
    match (OuterLabDovetail.progFor p).compile with
    | .error e => throw (IO.userError s!"{name}: {e}")
    | .ok code =>
      IO.FS.writeBinFile (outDir / s!"{name}.bin") code
      IO.println s!"{name}: {code.size} B runtime"
    if args.contains "--debug" then
      match (OuterLabDovetail.progFor p true).compile with
      | .error e => throw (IO.userError s!"{name} debug: {e}")
      | .ok code => IO.FS.writeBinFile (outDir / s!"OuterLabDovetailDebugN{p.numVars}.bin") code
  return 0
