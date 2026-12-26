-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Crank.Program

/-! The standalone proof checker for the vault parity tests. -/

def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: solana-lift-vault-crank OUT.so"; return 2
  match SolanaLift.Crank.build with
  | .error e => IO.eprintln e; return 1
  | .ok made =>
    IO.FS.writeBinFile out made.elf
    return 0
