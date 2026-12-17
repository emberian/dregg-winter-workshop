-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Census

/-! The entry point of `evm-census` (`Dreggference.Evm.Census.run`), in its own module so that
other executables can import the census's replay, frames and stretches. -/

def main (args : List String) : IO UInt32 := do
  match args with
  | [dir, contracts] => Dreggference.Evm.Census.run dir contracts
  | _ => IO.eprintln "usage: evm-census <consensus/ethcap/mainnet/N> <consensus/ethcap/mainnet/contracts>"; return 2
