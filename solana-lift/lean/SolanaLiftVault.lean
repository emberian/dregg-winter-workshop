-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Core.Program

/-! Writes the core vault (`SolanaLift.Vault.Core`) for Solana: `solana-lift-vault OUT.so`. -/

def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: solana-lift-vault OUT.so"; return 2
  match SolanaLift.Vault.Core.build with
  | .error e => IO.eprintln e; return 1
  | .ok made =>
    IO.FS.writeBinFile out made.elf
    IO.println s!"{out}: {made.elf.size} bytes"
    return 0
