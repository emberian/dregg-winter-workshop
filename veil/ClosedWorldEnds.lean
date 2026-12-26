-- SPDX-License-Identifier: AGPL-3.0-or-later
import ClosedWorld.Search
import ClosedWorld.Ends

/-! `closed-world-ends PROGRAM.so DEPTH [wrongs]`: the search of `ClosedWorld.Ends` over the bytes of a vault program. `wrongs`: each instruction is also sent with each of its accounts another. It
fails where somebody would not get what is due out of the vault, or somebody else more.
`closed-world-ends PROGRAM.so clock` checks that the search reaches both ways a sealed message can settle. -/

open ClosedWorld ClosedWorld.Ends

open ClosedWorld.Vault SolanaLift.Vault in
/-- Search the same transitions and fingerprints, restricting the moves to one sealed
entry, waits and a settlement. Both outcomes become calls. The settled record carries
the message salt when opened in time and the zero salt after expiry (`SealedQueue.turn`). -/
private def checkClock (start : Ends.World) : IO Unit := do
  let choices (w : Ends.World) := (Ends.moves false w).filter fun
    | .seals => w.entries.isEmpty
    | .waits | .round => !w.entries.isEmpty && field w.c vInbox == 0
    | _ => false
  let some posted := Ends.step terms start .seals | throw (IO.userError "SEAL was refused")
  let some (_, msg) := posted.entries[0]?.bind (·.secret) | throw (IO.userError "missing sealed message")
  let label := text "solana-squared.tx/v1"
  let salt := Dsig.Emit.turboShake256 (u64 label.size ++ label ++ u64 msg.size ++ msg) 0x1F 32
  let check (name : String) (tag : Nat) (data : B) (expected : List Ends.Move) : IO Unit := do
    let settled (w : Ends.World) :=
      w.refused.isNone && field w.c vInbox == 1 && field w.c vResolved == 1 &&
      (entryOf w.c 0).kind == kCall && (entryOf w.c 0).data == data
    match ← search [start] choices (Ends.step terms) (fun w => !(settled w)) 4 with
    | .none_ n _ => throw (IO.userError s!"{name} unreachable in {n} states")
    | .broken found =>
      unless found == expected do throw (IO.userError s!"{name} on unexpected trace {repr found}")
      -- A holder's refusal also writes zero salt. Check the actual outcome tag.
      let some before := run (Ends.step terms) start found.dropLast | throw (IO.userError "cannot replay trace")
      let some [_, (_, _, ix)] := resolution terms before | throw (IO.userError "missing resolution")
      unless ix[3 + (rosterOf terms.holders).size]? == some tag.toUInt8 do
        throw (IO.userError s!"expected {name} in RESOLVE")
      IO.println s!"{name} settled after {repr found}"
  check "opened" SealedQueue.tOpened (turbo alice.bytes salt) [.seals, .round]
  check "expired" SealedQueue.tExpired (turbo alice.bytes (zeros 32)) [.seals, .waits, .waits, .round]

def main (args : List String) : IO Unit := do
  let so :: depth :: more := args | throw (IO.userError "PROGRAM.so DEPTH [wrongs] or PROGRAM.so clock")
  let elf ← IO.FS.readBinFile so
  match sharingTooth elf with | .ok () => pure () | .error e => throw (IO.userError s!"SHARING: {e}")
  let w ← match start elf terms with | .ok w => pure w | .error e => throw (IO.userError s!"OPEN: {e}")
  if depth == "clock" then return ← checkClock w
  match ← search [w] (moves (more.contains "wrongs")) (step terms) (fun w => w.refused.isNone && (ends w).isNone) depth.toNat! with
  | .broken found => do
    IO.println s!"after {found.length} moves somebody does not get what is due:"
    let mut w := w
    for a in found do
      IO.println s!"  {tell w a}"
      w := ((step terms) w a).getD w
    IO.println s!"  {w.refused.getD ""} {(ends w).getD ""}"
    throw (IO.userError "the vault does not end well")
  | .none_ n all => IO.println s!"{n} states, {if all then "all there are" else s!"to {depth} moves"}: from each, everybody has what is due"
