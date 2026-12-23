-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.TableCheck

/-! `solana-lift-tower OUT.so` writes the program of `SolanaLift.Asm.Tower`, once its tables have passed
`tablesCheck` and the bytes read back as the program (`Tower.build`), and prints the size of each function. -/

open SolanaLift.Asm in
def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: solana-lift-tower OUT.so"; return 2
  match Tower.build with
  | .error e => IO.eprintln e; return 1
  | .ok out =>
    IO.FS.writeBinFile path out.elf
    IO.println s!"{out.elf.size} bytes: {Tower.tables.size} of tables, {8 * (text Tower.functions).length} of code, by function {Tower.functions.map fun f => 8 * (f.len + 1)}"
    return 0
