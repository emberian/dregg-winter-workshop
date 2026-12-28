-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanJointCaller

open PanZk.Zkvm.SolanaSquared PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint.Caller

/-- Emit the isolated entry 24 with the same registry as the installed span.
This creates neither a new descriptor nor a settlement key. -/
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: ssq-joint-caller-emit SEM_VM_DIR")
  let raw ← IO.FS.readFile s!"{dir}/verifier/keys.txt"
  let words := raw.trimAscii.toString.splitOn " "
  let some [a, b, c, d] := words.mapM String.toNat? | throw (IO.userError "expected four decimal registry words")
  unless [a, b, c, d].all (· < 2^64) do throw (IO.userError "registry word overflow")
  let fixed : Dg := ⟨w64 a, w64 b, w64 c, w64 d⟩
  Fold.writeBook dir "ssq_joint_candidate" (book fixed) abi
