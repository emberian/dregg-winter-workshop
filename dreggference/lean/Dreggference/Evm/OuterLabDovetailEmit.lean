-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.OuterLabDovetailVerifier

/-! `emit-outerlab-dovetail-evm [dir]`: writes `OuterLabDovetailFrontN<log_n>.bin` (runtime
bytecode of the checks before the `OuterLab71` tail, `Dreggference.Evm.OuterLabDovetailVerifier.progFor`) for every shape of
`OuterLabDovetail.Kat.profiles`, default directory `../evm/artifacts`. -/

open Dreggference.Evm EvmDsl

def main (args : List String) : IO UInt32 := do
  let outDir : System.FilePath := args.head?.getD "../evm/artifacts"
  IO.FS.createDirAll outDir
  for p in OuterLabDovetail.Kat.profiles do
    let name := s!"OuterLabDovetailFrontN{p.numVars}"
    match (OuterLabDovetail.progFor p).compile with
    | .error e => throw (IO.userError s!"{name}: {e}")
    | .ok code =>
      IO.FS.writeBinFile (outDir / s!"{name}.bin") code
      IO.println s!"{name}: {code.size} B runtime"
    -- `--debug`: measurement builds that return the registers after stage `k` (`k = 8`: at the
    -- final check, the values `dovetail_n<log_n>_debug.txt` lists).
    if args.contains "--debug" then
      for k in [1, 2, 3, 4, 5, 6, 7, 8] do
        match (OuterLabDovetail.progFor p k).compile with
        | .error e => throw (IO.userError s!"{name} stage {k}: {e}")
        | .ok code => IO.FS.writeBinFile (outDir / s!"OuterLabDovetailStage{k}N{p.numVars}.bin") code
  return 0
