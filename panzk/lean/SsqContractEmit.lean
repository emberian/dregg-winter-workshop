-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredContract
import PanZk.Zkvm.SolanaSquaredAgile

/-! `ssq-contract-emit <dir>` or `ssq-contract-emit --agile <dir>`:
emits `solana_squared_contract` (or `solana_squared_agile` under `--agile`), which a closing takes in on lane 18. -/

def main (args : List String) : IO Unit := do
  match args with
  | ["--agile", dir] => PanZk.Zkvm.SolanaSquared.Agile.emit dir
  | _ => PanZk.Zkvm.SolanaSquared.Contract.main args
