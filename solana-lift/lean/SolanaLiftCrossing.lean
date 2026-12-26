-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanCrossing

/-! The program that has the accounts of Solana's programs while they are in a proof vault's ledger (`SolanaLift.Vault.CleanCrossing`) as sBPF, and its sorted
opcodes: `solana-lift-crossing OUT.so OUT.opcodes`. -/

open SolanaLift.Asm SolanaLift.Vault

def main (args : List String) : IO UInt32 := do
  let [out, opcodes] := args | IO.eprintln "usage: solana-lift-crossing OUT.so OUT.opcodes"; return 2
  match CleanCrossing.build with
  | .error e => IO.eprintln e; return 1
  | .ok made =>
    IO.FS.writeBinFile out made.elf
    let ops := (CleanCrossing.all.instructions.map (·.1)).mergeSort
    IO.FS.writeFile opcodes ("".intercalate (ops.map fun n => s!"{n}\n"))
    IO.println s!"{out}: {made.elf.size} bytes, {ops.length} instructions"
    return 0
