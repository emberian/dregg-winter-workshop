-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Decider.WiredProgram

/-! `solana-lift-wired-decider OUT.so` writes the Direct Lean sBPF v3 Sparse-Wired `GF(2^192)`
`MosaicPCS` Root Binary Decider (`SolanaLift.Decider.Wired`) with its verified `GF(2^192)`
`Tower.tables` (`401,376` bytes) + 20-level Wiedemann twiddle table (`2,560` bytes), once
`Tower.tablesCheck` passes and trjitt's sBPF v3 loader and verifier read back the exact program. -/

open SolanaLift.Asm SolanaLift.Decider.Wired in
def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: solana-lift-wired-decider OUT.so"; return 2
  match wiredBuild with
  | .error e => IO.eprintln e; return 1
  | .ok out =>
    IO.FS.writeBinFile path out.elf
    IO.println s!"{path}: {out.elf.size} bytes ({wiredRodata.size} rodata bytes, {8 * (text wiredFunctions).length} code bytes)"
    return 0
