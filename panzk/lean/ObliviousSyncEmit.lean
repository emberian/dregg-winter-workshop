-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.ObliviousFrontierSync

open PanZk.Pool.ObliviousFrontierSync PanZk.Zkvm.SemVmState

/-- Emit one locally selected book to stdout. The caller supplies the public
sidecar length for an append or the certified tree depth for an opening. -/
def main (args : List String) : IO Unit := do
  let some b := (match args with
    | ["append", n] => n.toNat?.bind fun len => if len ≤ 8377 then some (book len) else none
    | ["filter", m, i, g] => do filteredBook ⟨← m.toNat?, ← i.toNat?, ← g.toNat?⟩
    | ["spend", n] => n.toNat?.bind fun depth => spendBook depth false
    | ["grow", n] => n.toNat?.bind fun depth => spendBook depth true
    | ["open", n] => n.toNat?.bind walletBook
    | _ => none) | throw (IO.userError "expected append <sidecar bytes>, filter <count> <index> <gamma> or spend, grow or open <global depth>")
  unless valid b do throw (IO.userError "invalid sync book")
  (← IO.getStdout).write (encodeStateBook b abi)
