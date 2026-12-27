-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Stake

/-! Standalone 4-opcode validator stake & equivocation slashing program (`SolanaLift.Vault.Stake`) as sBPF, and its sorted opcodes:
`solana-lift-stake OUT.so OUT.opcodes`. -/

open SolanaLift.Asm SolanaLift.Vault

def main (args : List String) : IO UInt32 := do
  let [out, opcodes] := args | IO.eprintln "usage: solana-lift-stake OUT.so OUT.opcodes"; return 2
  match Stake.build with
  | .error e => IO.eprintln e; return 1
  | .ok made =>
    IO.FS.writeBinFile out made.elf
    let ops := (Stake.all.instructions.map (·.1)).mergeSort
    IO.FS.writeFile opcodes ("".intercalate (ops.map fun n => s!"{n}\n"))
    IO.println s!"{out}: {made.elf.size} bytes, {ops.length} opcodes, operator withdrawals of 1 or {Stake.withdrawToIxLen} bytes"
    return 0
