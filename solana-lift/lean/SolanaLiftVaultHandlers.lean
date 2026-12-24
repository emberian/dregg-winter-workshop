-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Emitted
import SolanaLift.Vault.OutProgram

/-! The vault's program (`SolanaLift.Vault.Program`) as sBPF: `solana-lift-vault-handlers OUT.so`. With `out` after it, the program of `SolanaLift.Vault.OutProgram`, which is for tests. -/

open SolanaLift.Asm SolanaLift.Vault

def main (args : List String) : IO UInt32 := do
  let (out, made, fs) ← match args with
    | [out] => pure (out, build, statements)
    | [out, "out"] => pure (out, Out.build, Out.statements)
    | _ => IO.eprintln "usage: solana-lift-vault-handlers OUT.so [out]"; return 2
  match made with
  | .error e => IO.eprintln e; return 1
  | .ok made =>
    IO.FS.writeBinFile out made.elf
    IO.println s!"{out}: {made.elf.size} bytes, functions of {(codes fs).map (·.len)} slots"
    return 0
