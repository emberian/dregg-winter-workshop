-- SPDX-License-Identifier: AGPL-3.0-or-later
import ClosedWorld.Ledger

/-! `closed-world-ledger [DEPTH]`: the search of `ClosedWorld.Ledger`. It fails when an address is wronged. -/

open ClosedWorld ClosedWorld.Ledger

def main (args : List String) : IO Unit := do
  let depth := (args.head?.bind (·.toNat?)).getD 4
  match ← search [start] moves step (fun w => !w.wronged) depth with
  | .broken found => do
    IO.println s!"an address is wronged, in {found.length} actions:"
    for a in found do IO.println s!"  {tell a}"
    throw (IO.userError "an address is wronged")
  | .none_ n all => IO.println s!"{n} states, {if all then "all there are" else s!"to {depth} actions"}: no address is wronged"
