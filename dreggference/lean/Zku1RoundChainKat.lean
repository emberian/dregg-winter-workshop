-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Jsp2Tree

/-- `zku1-roundchain-kat OUT`: run `Dreggference.Evm.Zku1.katChecks` and
`Dreggference.Evm.Jsp2Tree.katChecks`, the known answers of the emitted ZKU1 and Jsp2Tree bytecode
under Jaune, compiled; on any failure name it and exit 1 without writing.
Then write `roundChainKatJson`, the round-chain cases the Foundry test `Zku1SemVmVerifier.t.sol`
reads as `evm/artifacts/kats/zku1_roundchain.json`. -/
def main (args : List String) : IO UInt32 := do
  let [out] := args | throw (IO.userError "usage: zku1-roundchain-kat OUT.json")
  let failed := (Dreggference.Evm.Zku1.katChecks () ++ Dreggference.Evm.Jsp2Tree.katChecks ()).filter (!·.2)
  for (name, _) in failed do
    IO.eprintln s!"zku1-roundchain-kat: known answer fails: {name}"
  if !failed.isEmpty then return 1
  IO.FS.writeFile out (Dreggference.Evm.Zku1.roundChainKatJson () ++ "\n")
  return 0
