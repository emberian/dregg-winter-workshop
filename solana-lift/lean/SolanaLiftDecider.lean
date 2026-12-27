-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Decider.Stage
import SolanaLift.Decider.Program

/-! `solana-lift-decider OUT.so` writes the Direct Lean sBPF Root Binary Decider (`SolanaLift.Decider`)
with its verified `GF(2^192)` `Tower.tables` (`401,376` bytes), once `Tower.tablesCheck` passes and
trjitt's sBPF v3 loader and verifier read back the exact program (`Decider.build`). -/

open SolanaLift.Asm SolanaLift.Decider in
def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: solana-lift-decider OUT.so"; return 2
  match SolanaLift.Decider.build with
  | .error e => IO.eprintln e; return 1
  | .ok out =>
    IO.FS.writeBinFile path out.elf
    IO.println s!"{path}: {out.elf.size} bytes ({Tower.tables.size} table bytes, {8 * (text SolanaLift.Decider.functions).length} code bytes)"
    return 0
