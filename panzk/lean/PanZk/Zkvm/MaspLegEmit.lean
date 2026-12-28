-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredMaspLeg
import PanZk.Zkvm.RvCfgWrap

/-! Emit the state book used by the registered MASP account. -/
def main : List String → IO Unit
  | [dir] => do
    PanZk.Zkvm.SolanaSquared.MaspLeg.emit s!"{dir}/masp_leg.semstate"
    PanZk.Zkvm.SolanaSquared.RvCfgWrap.emitBound s!"{dir}/masp_wrap.semstate"
  | _ => throw (IO.userError "usage: masp-leg-emit <sem_vm-dir>")
