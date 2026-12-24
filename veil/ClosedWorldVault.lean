-- SPDX-License-Identifier: AGPL-3.0-or-later
import ClosedWorld.Search
import ClosedWorld.Vault

/-! `closed-world-vault PROGRAM.so GAP|- DEPOSITS DEPTH [messages] [own]`: the search of `ClosedWorld.Vault` over the bytes of a vault program, with a stranger who sends one deposit or `DEPOSITS` of them at once, or a
message. `-` is for a program from before there was a gap between entries, `own` for one that shows a batch's claims itself, as `rustc`'s does. It fails when nothing settles any more. -/

open ClosedWorld ClosedWorld.Vault

def main (args : List String) : IO Unit := do
  let so :: gap :: many :: depth :: more := args | throw (IO.userError "PROGRAM.so GAP|- DEPOSITS DEPTH [messages] [own]")
  let t : Terms := { window := 3, gap := gap.toNat?, room := 2, pace := 2, shows := if more.contains "own" then program else shower }
  let c ← match opened (← IO.FS.readBinFile so) t with | .ok c => pure c | .error e => throw (IO.userError s!"OPEN: {e}")
  let sends := [Sent.deposits 1, .deposits many.toNat!] ++ (if more.contains "messages" then [.message] else [])
  let start : World := ⟨c, false, none⟩
  match ← search [start] (moves sends) (step t) (fun w => w.refused.isNone) depth.toNat! with
  | .broken found => do
    IO.println s!"nothing settles any more, after {found.length} moves:"
    let mut w := start
    for a in found do
      IO.println s!"  slot {w.c.slot}: {tell a}"
      w := ((step t) w a).getD w
    IO.println s!"  {w.refused.getD ""}"
    throw (IO.userError "nothing settles any more")
  | .none_ n all => IO.println s!"{n} states, {if all then "all there are" else s!"to {depth} moves"}: each batch settles"
