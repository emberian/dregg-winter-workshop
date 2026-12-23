-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Wired

/-! The programs that check last proofs, and what their prover (`dsig-v2/crates/dsig-lastproof`) reads.

* `solana-lift-last-proof plans OUT_DIR`: the files of the plans of `SolanaLift.LastProof.Plan` (`wired-<k>.plan`: a plan's description and
  its proof's bytes, and for a check in two calls the round after which it is cut and the bytes of the state account).
* `solana-lift-last-proof program K CAP OUT.so [marks]`: the program of the circuit of `2^K` rows whose words `CAP` commits to, which
  `last-proof-wired cap` writes; with `marks`, a program that logs the units left after each part. -/

open SolanaLift.Asm SolanaLift.LastProof

def program (k : String) (capFile out : String) (marks : Bool) : IO UInt32 := do
  let some p := plans.find? fun p => toString p.k = k | IO.eprintln s!"no plan of 2^{k} rows"; return 1
  unless p.sound do IO.eprintln s!"{p.describe}: not at 128 bits"; return 1
  let cap ← IO.FS.readBinFile capFile
  if cap.size ≠ 32 <<< p.fixed.cap then IO.eprintln s!"{capFile} is not {2 ^ p.fixed.cap} digests"; return 1
  let made := verifier p cap marks
  let (fs, heap) := (made.functions, made.heap)
  if heap > 32768 then IO.eprintln s!"{heap} bytes of heap"; return 1
  -- A jump is of 16 bits, and those over the halves of a check are the longest.
  if (fs[0]!).len > 32767 then IO.eprintln s!"{(fs[0]!).len} slots of the main function"; return 1
  match assemble fs made.data with
  | .error e => IO.eprintln e; return 1
  | .ok made =>
    IO.FS.writeBinFile out made.elf
    IO.println s!"{out}: {made.elf.size} bytes (main {8 * (fs[0]!).len}), heap {heap}"
    return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["plans", dir] =>
    for p in plans do
      -- The heap in use at the cut is the same whatever the circuit.
      let state := (verifier p ⟨Array.replicate (32 <<< p.fixed.cap) 0⟩).state
      let cut := match p.cut, state with | some i, some bytes => s!"cut {i} state {bytes}\n" | _, _ => ""
      IO.FS.writeFile s!"{dir}/wired-{p.k}.plan" s!"{p.describe}\nbytes {p.bytes}\n{cut}"
    return 0
  | ["program", k, cap, out] => program k cap out false
  | ["program", k, cap, out, "marks"] => program k cap out true
  | _ => IO.eprintln "usage: solana-lift-last-proof plans OUT_DIR | program K CAP OUT.so [marks]"; return 2
