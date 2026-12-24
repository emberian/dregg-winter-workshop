-- SPDX-License-Identifier: AGPL-3.0-or-later
import ClosedWorld.Walks

/-! `closed-world-walks PROGRAM.so|lean|without:CHECK WALKS TRIES SEED [wrongs] [own]`: that many random lives of a vault (`ClosedWorld.Walks`), of as many tries each. The program is a file, the one that Lean
writes, or that one without the check of a number. `wrongs`: what is due is also asked for with an account that is another; `own` for a program that shows a batch's claims itself, as `rustc`'s does.
It ends with 1 where a life went wrong, and says how. The same arguments give the same lives. -/

open ClosedWorld.Ends
open ClosedWorld.Vault (Terms program shower)

def elfOf (what : String) : IO ByteArray := do
  let made : Except String ByteArray := if what == "lean" then (·.elf) <$> SolanaLift.Vault.build else SolanaLift.Vault.buildWithout ((what.drop "without:".length).toString.toNat?.getD 0)
  if what == "lean" || what.startsWith "without:" then IO.ofExcept (made.mapError IO.userError) else IO.FS.readBinFile what

def main (args : List String) : IO UInt32 := do
  let what :: walks :: tries :: seed :: more := args | IO.eprintln "PROGRAM.so|lean|without:CHECK WALKS TRIES SEED [wrongs] [own]"; return 2
  let t : Terms := { window := 50, gap := some 1, room := 2, pace := 2, shows := if more.contains "own" then program else shower }
  let w ← match start (← elfOf what) t with | .ok w => pure w | .error e => throw (IO.userError s!"OPEN: {e}")
  let mut g := mkStdGen seed.toNat!
  let mut steps := 0
  for i in List.range walks.toNat! do
    let r := walk t (more.contains "wrongs") tries.toNat! w [] 0 g
    g := r.gen
    steps := steps + r.steps
    if let some (e, path) := r.broken then
      IO.println s!"life {i + 1}, after {path.length} moves: {e.take 600}"
      path.forM fun p => IO.println s!"  {p}"
      return 1
  IO.println s!"{walks} lives, {steps} steps: from each state everybody has what is due"
  return 0
