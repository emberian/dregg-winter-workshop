-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TokenBatchEmit

/-! The entry point of `emit-evm-token-batch` (`Dreggference.Evm.TokenBatchEmit.run`). -/

def main (args : List String) : IO UInt32 := do
  match args with
  | path :: out :: name :: amts@(_ :: _) =>
    match amts.mapM String.toNat? with
    | some amts => Dreggference.Evm.TokenBatchEmit.run path out name amts
    | none => IO.eprintln "amounts are numbers"; return 2
  | _ => IO.eprintln "usage: emit-evm-token-batch <capture.json> <outDir> <name> <amount>…"; return 2
