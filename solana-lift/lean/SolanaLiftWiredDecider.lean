-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Decider.WiredProgram
import SolanaLift.Decider.WiredRows

/-! `solana-lift-wired-decider OUT.so` writes the Direct Lean sBPF v3 Sparse-Wired `GF(2^192)`
`MosaicPCS` Root Binary Decider (`SolanaLift.Decider.Wired`) with its verified `GF(2^192)`
`Tower.tables` (`401,376` bytes) + 20-level Wiedemann twiddle table (`2,560` bytes), once
`Tower.tablesCheck` passes and trjitt's sBPF v3 loader and verifier read back the exact program.

`solana-lift-wired-decider rows OUT_DIR` emits the SSQBWIR1 tables for the host prover. -/

open SolanaLift.Asm SolanaLift.Decider.Wired in
def main (args : List String) : IO UInt32 := do
  if let ["rows", dir] := args then
    Rows.write dir
    return 0
  let [path] := args | IO.eprintln "usage: solana-lift-wired-decider OUT.so | rows OUT_DIR"; return 2
  match wiredBuild with
  | .error e => IO.eprintln e; return 1
  | .ok out =>
    IO.FS.writeBinFile path out.elf
    IO.println s!"{path}: {out.elf.size} bytes ({wiredRodata.size} rodata bytes, {8 * (text wiredFunctions).length} code bytes)"
    return 0
