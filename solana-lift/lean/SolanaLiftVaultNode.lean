-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Clean

/-! Clean-slate 7-opcode non-reentrant custody vault program (`SolanaLift.Vault.Clean`) as sBPF, and its sorted opcodes:
`solana-lift-vault-node OUT.so OUT.opcodes`. -/

open SolanaLift.Asm SolanaLift.Vault

def main (args : List String) : IO UInt32 := do
  let [out, opcodes] := args | IO.eprintln "usage: solana-lift-vault-node OUT.so OUT.opcodes"; return 2
  match Clean.build with
  | .error e => IO.eprintln e; return 1
  | .ok made =>
    IO.FS.writeBinFile out made.elf
    let ops := (Clean.all.instructions.map (·.1)).mergeSort
    IO.FS.writeFile opcodes ("".intercalate (ops.map fun n => s!"{n}\n"))
    IO.println s!"{out}: {made.elf.size} bytes, {ops.length} instructions"
    return 0
