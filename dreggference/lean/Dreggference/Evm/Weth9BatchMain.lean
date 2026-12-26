-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Weth9BatchEmit

/-! The entry point of `emit-evm-weth9-batch` (`Dreggference.Evm.Weth9BatchEmit.run`). -/

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--node-fixture", out] => Dreggference.Evm.Weth9BatchEmit.runNodeFixture out
  | ["--receive", path] => Dreggference.Evm.Weth9BatchEmit.receiveFile path
  | [out, name, n, h, pop] =>
    match n.toNat?, h.toNat?, pop.toNat? with
    | some n, some h, some pop => Dreggference.Evm.Weth9BatchEmit.run out name n h pop
    | _, _, _ => IO.eprintln "transfers, holders and population are numbers"; return 2
  | _ => IO.eprintln "usage: emit-evm-weth9-batch <outDir> <name> <transfers> <holders> <population> | --node-fixture <outDir> | --receive <name>.key"; return 2
