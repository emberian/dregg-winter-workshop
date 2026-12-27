-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Stage
import SolanaLift.LastProof.Wired
import SolanaLift.LastProof.Cap

/-! The programs that check last proofs, and what their prover (`dsig-v2/crates/dsig-lastproof`) reads.

* `solana-lift-last-proof plans OUT_DIR`: the files of the plans of `SolanaLift.LastProof.Plan` (`wired-<k>.plan`: a plan's description and
  its proof's bytes, and for a check in several calls how many they are and the bytes of the state account).
* `solana-lift-last-proof program ROWS OUT.so [marks]`: the program of the circuit in the rows file `ROWS` (`LPROWS04`, which
  `ssq-lastproof-emit` writes), with the commitment to its fixed words made from the rows (`SolanaLift.LastProof.Cap.capBytes`, which is
  `circuitCap`); with `marks`, a program that logs the units left after each part. The circuit's size and, where it has the opening's lanes,
  the rows of their columns' check are `PanZk.Zkvm.LastProofSteps.colsOf` of the circuit: the lanes by columns in the 64 rows from the
  circuit's base on, by rows in those from the lanes' record on.
* `solana-lift-last-proof network ROWS DIR`: what a network whose vault takes this circuit's receipts is made with, both of one commitment:
  `DIR/last_proof.so`, the program, and `DIR/last_proof.name`, the 32 bytes in hex that it writes at byte 8 of a receipt (`circuitName`), which
  `keygen` puts into the vault.
* `solana-lift-last-proof network-as ROWS OUT.so OUT.name` writes the same two files at explicit paths for another registered room.
* `solana-lift-last-proof cap ROWS OUT`: that commitment alone. -/

open SolanaLift.Asm SolanaLift.LastProof

/-- The circuit of a rows file and its plan, with the columns' rows the circuit has. -/
def planOf (rowsFile : String) : IO (Option (Plan × PanZk.Zkvm.LastProofSteps.Circuit × PanZk.Zkvm.LastProofSteps.Hashing)) := do
  let (C, H) ← match Cap.readRows (← IO.FS.readBinFile rowsFile) with
    | .ok r => pure r
    | .error e => IO.eprintln s!"{rowsFile}: {e}"; return none
  let cols := PanZk.Zkvm.LastProofSteps.colsOf C
  let some p := plans.find? fun p => p.k = C.k | IO.eprintln s!"no plan of 2^{C.k} rows"; return none
  let p := { p with cols }
  if let some (left, right) := cols then
    unless left % 64 = 0 ∧ right % 64 = 0 ∧ left + 64 ≤ 2 ^ p.k ∧ right + 64 ≤ 2 ^ p.k do
      IO.eprintln s!"columns in rows from {left} and {right} on, of 2^{C.k}"; return none
  unless p.sound do IO.eprintln s!"{p.describe}: not at 128 bits"; return none
  let D := (p.rounds[0]!).D
  -- what `Cap.capBytes_eq` asks
  unless 1 ≤ D ∧ D ≤ 27 ∧ 5 + C.k ≤ D ∧ p.fixed.cap ≤ D do IO.eprintln s!"{p.describe}: a first code of 2^{D} points"; return none
  return some (p, C, H)

/-- The commitment to the circuit's fixed words, and the seconds it took. -/
def capOf (p : Plan) (C : PanZk.Zkvm.LastProofSteps.Circuit) (H : PanZk.Zkvm.LastProofSteps.Hashing) : IO ByteArray := do
  let start ← IO.monoMsNow
  let cap ← IO.lazyPure fun _ => Cap.capBytes p C H
  IO.println s!"the commitment to the circuit's words, {cap.size} bytes: {((← IO.monoMsNow) - start).toFloat / 1000} s"
  return cap

/-- The bytes of a circuit's name, in hex. -/
def nameHex (p : Plan) (cap : ByteArray) : String :=
  let digit := fun (n : Nat) => "0123456789abcdef".toList.getD n '0'
  String.ofList <| (circuitName p cap).flatMap fun w => (List.range 8).flatMap fun i =>
    let b := (w.toNat >>> (8 * i)) % 256
    [digit (b / 16), digit (b % 16)]

def program (rowsFile out : String) (marks : Bool) (name : Option String := none) : IO UInt32 := do
  let some (p, C, H) ← planOf rowsFile | return 1
  let cap ← capOf p C H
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
    if let some name := name then IO.FS.writeFile name (nameHex p cap ++ "\n")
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
  | ["program", rows, out] => program rows out false
  | ["program", rows, out, "marks"] => program rows out true
  | ["network", rows, dir] => program rows s!"{dir}/last_proof.so" false s!"{dir}/last_proof.name"
  | ["network-as", rows, outSo, outName] => program rows outSo false (some outName)
  | ["cap", rows, out] =>
    let some (p, C, H) ← planOf rows | return 1
    IO.FS.writeBinFile out (← capOf p C H)
    return 0
  | _ => IO.eprintln "usage: solana-lift-last-proof plans OUT_DIR | program ROWS OUT.so [marks] | network ROWS DIR | network-as ROWS OUT.so OUT.name | cap ROWS OUT"; return 2
