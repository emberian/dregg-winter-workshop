-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.EscapeItem

/-! The program whose receipts a frozen vault pays (`SolanaLift.Shown.EscapeItem`, including universal `boundKey` program legs `EscapeProgram` opcodes 35..38) as sBPF: `solana-lift-escape-item OUT.so`. -/

open SolanaLift.Shown.EscapeItem in
def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: solana-lift-escape-item OUT.so"; return 2
  match image with
  | .error e => IO.eprintln e; return 1
  | .ok made =>
    IO.FS.writeBinFile out made.elf
    IO.println s!"{out}: {made.elf.size} bytes, {kept.length} functions of the vault's"
    return 0
