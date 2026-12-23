-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Emitted

/-! The vault's handlers for orders, the sealed queue and accounts that cross, as an sBPF program: `solana-lift-vault-handlers OUT.so`. -/

open SolanaLift.Asm SolanaLift.Vault

def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: solana-lift-vault-handlers OUT.so"; return 2
  match build with
  | .error e => IO.eprintln e; return 1
  | .ok made =>
    IO.FS.writeBinFile out made.elf
    IO.println s!"{out}: {made.elf.size} bytes, functions of {(codes statements).map (·.len)} slots"
    return 0
