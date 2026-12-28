-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3RelayTrace
import PanZk.Zkvm.SolanaSquaredBook.SettleV3AnswerBook
import PanZk.Zkvm.LastProofBudget
import PanZk.Zkvm.SolanaSquaredBook.SettleV3RelayRegistry
import PanZk.Zkvm.TransparentMachineEmit

/-! Size a relay before allocating its table. For a complete measurement
use --rows to also build and check every arithmetic and hashing row. -/

open PanZk.Zkvm.LastProofSteps
open PanZk.Zkvm.SolanaSquared.Book.Relay

open PanZk.Zkvm.SolanaSquared.Book (Dg custodyBook custodySpanBook w64)
open PanZk.Zkvm.TransparentMachine (childOf descriptor bytesOf)
open PanZk.Zkvm.SemVmRegionsEmit (SemBook)

/-- Registration uses only the locally emitted child verifiers. Check a
round trip through the descriptor reader, the exact statement projection,
the program words in those segments, and equality to the distributed bytes. -/
private def checkedName (dir : String) (b : SemBook) : IO Dg := do
  let child ← childOf dir
  let some header := child.stated.head? | throw (IO.userError s!"{dir}: missing statement")
  let some data := descriptor child | throw (IO.userError s!"{dir}: no descriptor")
  unless (← IO.FS.readBinFile s!"{dir}/verifier.desc") == bytesOf data do
    throw (IO.userError s!"{dir}: descriptor differs from this recording")
  let some d := register (data.map (BitVec.ofNat 64)) child header b
    | throw (IO.userError s!"{dir}: wrong book, ABI or descriptor")
  return descriptorName d.descriptor

private def emitRegistered (dir room span : String) (words : List String) : IO Unit := do
  let some [a,b,c,d] := words.mapM String.toNat? | throw (IO.userError "expected four key-registry words")
  unless [a,b,c,d].all (· < 2^64) do throw (IO.userError "registry word overflow")
  let fixed : Dg := ⟨w64 a, w64 b, w64 c, w64 d⟩
  let x ← checkedName room custodyBook
  let y ← checkedName span (custodySpanBook fixed)
  PanZk.Zkvm.SolanaSquared.Book.Relay.emit dir ((x.words ++ y.words).map fun w => toString w.toNat)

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
  | "--register" :: dir :: room :: span :: keys => emitRegistered dir room span keys
  | "--answered-book" :: rest => PanZk.Zkvm.SolanaSquared.Book.answeredEmit rest
  | "--span-book" :: rest => PanZk.Zkvm.SolanaSquared.Book.spanEmitMain rest
  | ["--budget", dir] => measureRelay dir false
  | ["--rows", dir] => measureRelay dir true
  | dir :: words => PanZk.Zkvm.SolanaSquared.Book.Relay.emit dir words
  | _ => throw (IO.userError "usage: ssq-relay-emit --answered-book DIR [KEYS[4]] | --register DIR ROOM SPAN KEYS[4] | DIR ROOM_NAME[4] SPAN_NAME[4] | --budget DIR | --rows DIR")
