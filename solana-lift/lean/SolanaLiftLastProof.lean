-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Wired

/-! The programs that check last proofs, and what their prover (`dsig-v2/crates/dsig-lastproof`) reads.

* `solana-lift-last-proof plans OUT_DIR`: the files of the plans of `SolanaLift.LastProof.Plan` (`wired-<k>.plan`: a plan's description and
  its proof's bytes, and for a check in several calls how many they are and the bytes of the state account).
* `solana-lift-last-proof program K CAP OUT.so [marks] [cols LEFT RIGHT]`: the program of the circuit of `2^K` rows whose words `CAP` commits
  to, which `last-proof-wired cap` writes; with `marks`, a program that logs the units left after each part; with `cols`, of a circuit that has
  the opening's lanes by columns in the 64 rows from `LEFT` on and by rows in those from `RIGHT` on (the file `lastproof.cols` beside `CAP`). -/

open SolanaLift.Asm SolanaLift.LastProof

def program (k : String) (capFile out : String) (marks : Bool) (cols : Option (Nat × Nat)) : IO UInt32 := do
  let some p := plans.find? fun p => toString p.k = k | IO.eprintln s!"no plan of 2^{k} rows"; return 1
  let p := { p with cols }
  if let some (left, right) := cols then
    unless left % 64 = 0 ∧ right % 64 = 0 ∧ left + 64 ≤ 2 ^ p.k ∧ right + 64 ≤ 2 ^ p.k do
      IO.eprintln s!"columns in rows from {left} and {right} on, of 2^{k}"; return 1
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
      let cut := match state with | some bytes => s!"calls {p.cuts.length + 1} state {bytes}\n" | none => ""
      IO.FS.writeFile s!"{dir}/wired-{p.k}.plan" s!"{p.describe}\nbytes {p.bytes}\n{cut}"
    return 0
  | "program" :: k :: cap :: out :: rest =>
    let (marks, rest) := if rest.head? = some "marks" then (true, rest.tail) else (false, rest)
    match rest with
    | [] => program k cap out marks none
    | ["cols", left, right] =>
      match left.toNat?, right.toNat? with
      | some left, some right => program k cap out marks (some (left, right))
      | _, _ => IO.eprintln "cols LEFT RIGHT"; return 2
    | _ => IO.eprintln "usage: solana-lift-last-proof program K CAP OUT.so [marks] [cols LEFT RIGHT]"; return 2
  | _ => IO.eprintln "usage: solana-lift-last-proof plans OUT_DIR | program K CAP OUT.so [marks] [cols LEFT RIGHT]"; return 2
