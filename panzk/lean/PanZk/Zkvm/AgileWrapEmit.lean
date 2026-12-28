-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgileWrap

/-! Emit the shared wrapper of the two Agile proof rooms. -/
def main : List String → IO Unit
  | [dir] => PanZk.Zkvm.SolanaSquared.AgileWrap.emit s!"{dir}/agile_wrap.semstate"
  | _ => throw (IO.userError "usage: agile-wrap-emit <sem_vm-dir>")
