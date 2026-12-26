-- SPDX-License-Identifier: AGPL-3.0-or-later
import ClosedWorld.Search
import ClosedWorld.Ends

/-! `closed-world-ends PROGRAM.so DEPTH [wrongs]`: the search of `ClosedWorld.Ends` over the bytes of a vault program. `wrongs`: each instruction is also sent with each of its accounts another. It
fails where somebody would not get what is due out of the vault, or somebody else more. -/

open ClosedWorld ClosedWorld.Ends

def main (args : List String) : IO Unit := do
  let so :: depth :: more := args | throw (IO.userError "PROGRAM.so DEPTH [wrongs]")
  let w ← match start (← IO.FS.readBinFile so) terms with | .ok w => pure w | .error e => throw (IO.userError s!"OPEN: {e}")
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
