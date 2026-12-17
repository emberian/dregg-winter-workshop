-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Zku1SemVmVerifier

/-- `zku1-roundchain-kat OUT`: write `roundChainKatJson`, the round-chain cases of
`Dreggference.Evm.Zku1` that the Foundry test `Zku1SemVmVerifier.t.sol` reads as
`evm/artifacts/kats/zku1_roundchain.json`. -/
def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "usage: zku1-roundchain-kat OUT.json")
  IO.FS.writeFile out (Dreggference.Evm.Zku1.roundChainKatJson () ++ "\n")
