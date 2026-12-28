-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredMaspLeg

/-! Emit the state book used by the registered MASP account. -/
def main : List String → IO Unit
  | [dir] => PanZk.Zkvm.SolanaSquared.MaspLeg.emit s!"{dir}/masp_leg.semstate"
  | _ => throw (IO.userError "usage: masp-leg-emit <sem_vm-dir>")
