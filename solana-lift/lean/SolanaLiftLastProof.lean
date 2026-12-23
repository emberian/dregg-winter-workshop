-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Verifier

/-! `solana-lift-last-proof OUT_DIR [K ...]` writes, for each plan (or those of `2^K` values) of `SolanaLift.LastProof.Plan`, the program that checks its proofs
(`last-proof-<k>.so`) and what the prover reads (`last-proof-<k>.plan`: the plan's description, its proof's bytes, the four words the transcript
starts from). -/

open SolanaLift.Asm SolanaLift.LastProof in
def main (args : List String) : IO UInt32 := do
  let dir :: ks := args | IO.eprintln "usage: solana-lift-last-proof OUT_DIR [K ...]"; return 2
  for p in plans.filter fun p => ks.isEmpty || ks.contains (toString p.k) do
    unless p.sound do IO.eprintln s!"{p.describe}: not at 128 bits"; return 1
    let (fs, heap) := verifier p
    if heap > 32768 then IO.eprintln s!"{heap} bytes of heap"; return 1
    match assemble fs rootTable with
    | .error e => IO.eprintln e; return 1
    | .ok out =>
      IO.FS.writeBinFile s!"{dir}/last-proof-{p.k}.so" out.elf
      IO.FS.writeFile s!"{dir}/last-proof-{p.k}.plan" (s!"{p.describe}\nbytes {p.bytes}\nname" ++
        String.join ((nameWords p).map fun w => s!" {w}") ++ "\n")
      IO.println s!"2^{p.k} values: program {out.elf.size} bytes (main {8 * (fs[0]!).len}), heap {heap}, proof {p.bytes} bytes"
  return 0
