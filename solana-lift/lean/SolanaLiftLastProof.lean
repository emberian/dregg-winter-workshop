-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Wired

/-! The programs that check last proofs, and what their prover (`dsig-v2/crates/dsig-lastproof`) reads.

* `solana-lift-last-proof plans OUT_DIR`: the files of the plans of `SolanaLift.LastProof.Plan` (`wired-<k>.plan`: a plan's description and
  its proof's bytes, and for a check in several calls how many they are and the bytes of the state account).
* `solana-lift-last-proof program ROWS CAP OUT.so [marks]`: the program of the circuit in the rows file `ROWS` (`LPROWS04`, which
  `ssq-lastproof-emit` writes), whose words `CAP` commits to (`last-proof-wired cap` writes it); with `marks`, a program that logs the units
  left after each part. The circuit's size and, where it has the opening's lanes, the rows of their columns' check are read from `ROWS` as
  `PanZk.Zkvm.LastProofSteps.colsOf` has them: the lanes by columns in the 64 rows from the circuit's base on, by rows in those from the
  lanes' record on. -/

open SolanaLift.Asm SolanaLift.LastProof

/-- Of a rows file: the circuit's `k`, and its columns' rows `(base, right)` where it has lanes. -/
def rowsShape (b : ByteArray) : Except String (Nat × Option (Nat × Nat)) := do
  let at_ := fun (i : Nat) => if i < b.size then pure (b.get! i).toNat else throw "the rows file ends early"
  let u32 := fun (i : Nat) => do
    pure ((← at_ i) + 256 * (← at_ (i + 1)) + 65536 * (← at_ (i + 2)) + 16777216 * (← at_ (i + 3)))
  unless b.extract 0 8 == "LPROWS04".toUTF8 do throw "not a rows file of LPROWS04"
  let k ← u32 8
  let rows ← u32 16
  let mut i := 20 + 25 * rows
  let streams ← u32 i
  i := i + 4
  for _ in [0:streams] do
    i := i + 8 + 4 * (← u32 (i + 4))
  let base ← u32 i
  i := i + 12
  i := i + 4 + 2 * (← u32 i)
  let sponges ← u32 i
  i := i + 4
  for _ in [0:sponges] do
    i := i + 5 + (← u32 (i + 1))
  i := i + 4 + 4 * (← u32 i)
  if (← u32 i) = 0 then return (k, none)
  return (k, some (base, ← u32 (i + 8)))

def program (rowsFile capFile out : String) (marks : Bool) : IO UInt32 := do
  let (k, cols) ← match rowsShape (← IO.FS.readBinFile rowsFile) with
    | .ok r => pure r
    | .error e => IO.eprintln s!"{rowsFile}: {e}"; return 1
  let some p := plans.find? fun p => p.k = k | IO.eprintln s!"no plan of 2^{k} rows"; return 1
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
  | ["program", rows, cap, out] => program rows cap out false
  | ["program", rows, cap, out, "marks"] => program rows cap out true
  | _ => IO.eprintln "usage: solana-lift-last-proof plans OUT_DIR | program ROWS CAP OUT.so [marks]"; return 2
