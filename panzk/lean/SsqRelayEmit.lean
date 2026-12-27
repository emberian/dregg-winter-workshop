-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3RelayTrace
import PanZk.Zkvm.LastProofBudget
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanProgram

/-! Size a relay before allocating its table. For a complete measurement
use --rows to also build and check every arithmetic and hashing row. -/

open PanZk.Zkvm.LastProofSteps
open PanZk.Zkvm.SolanaSquared.Book.Relay

private def measureRelay (dir : String) (compileRows : Bool) : IO Unit := do
  let sh ← openingShape dir
  let h ← hashing dir sh
  let trees := treeRows sh
  let transcript := chainRows h.calls.length
  let total := h.lead + transcript + trees
  unless total == h.rows do throw (IO.userError "hash layout disagrees with the shape")
  IO.println s!"{h.lead} columns + {transcript} transcript + {trees} tree rows = {total} before arithmetic"
  if compileRows then PanZk.Zkvm.LastProofSteps.emit dir (some shown)

def main (args : List String) : IO Unit :=
  match args with
  | "--span-book" :: rest => PanZk.Zkvm.SolanaSquared.Book.spanEmitMain rest
  | ["--budget", dir] => measureRelay dir false
  | ["--rows", dir] => measureRelay dir true
  | dir :: words => PanZk.Zkvm.SolanaSquared.Book.Relay.emit dir words
  | _ => throw (IO.userError "usage: ssq-relay-emit DIR ROOM_NAME[4] SPAN_NAME[4] | --budget DIR | --rows DIR")
