-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.Book
import SolanaLift.Path.RunDump

/-- Replay a mapped SVMRUN02 run and group the private lanes by region. -/
def main (args : List String) : IO Unit := do
  let [runPath, witPath] := args | throw (IO.userError "usage: solana-cfg-wit RUN WIT")
  let bytes ← IO.FS.readBinFile runPath
  let run ← IO.ofExcept (SolanaLift.Path.RunDump.Run.parse bytes)
  let wit ← IO.ofExcept (SolanaLift.Cfg.buildWitness run)
  unless wit.extract 0 8 == "SBPCFGW1".toUTF8 do
    throw (IO.userError "invalid sBPF CFG witness")
  IO.FS.writeBinFile witPath wit
