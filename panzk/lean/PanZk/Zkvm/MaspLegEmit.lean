-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5Shield
import PanZk.Zkvm.SolanaSquaredMaspLeg
import PanZk.Zkvm.RvCfgWrap

/-! Emit the MASP programs or the isolated v5 Shield receiver for funding tests. -/
def main : List String → IO Unit
  | ["shield", path] => PanZk.Zkvm.SolanaSquared.Pool5Shield.emit path
  | [dir] => do
    PanZk.Zkvm.SolanaSquared.MaspLeg.emit s!"{dir}/masp_leg.semstate"
    PanZk.Zkvm.SolanaSquared.RvCfgWrap.emitBound s!"{dir}/masp_wrap.semstate"
  | _ => throw (IO.userError "usage: masp-leg-emit <sem_vm-dir> | shield <file>")
