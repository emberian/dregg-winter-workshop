-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Trampoline

/-! Standalone stateless external call-exit trampoline (`SolanaLift.Vault.Trampoline`) as sBPF: `solana-lift-vault-trampoline OUT.so`. -/

open SolanaLift.Asm SolanaLift.Vault

def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: solana-lift-vault-trampoline OUT.so"; return 2
  match Trampoline.build with
  | .error e => IO.eprintln e; return 1
  | .ok made =>
    IO.FS.writeBinFile out made.elf
    IO.println s!"{out}: {made.elf.size} bytes, stateless trampoline (1 opcode: {Trampoline.opTrampoline})"
    return 0
