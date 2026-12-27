-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPayWordLeg

/-! Emit the lane-18 `DRGPAYW/v1` Shielded PayWord leg state book (`pool5_payword_leg.semstate`). -/

def main : List String → IO Unit
  | [dir] => PanZk.Zkvm.SolanaSquared.PayWordLeg.emit s!"{dir}/pool5_payword_leg.semstate"
  | _ => throw (IO.userError "usage: payword-leg-emit <sem_vm-dir>")
