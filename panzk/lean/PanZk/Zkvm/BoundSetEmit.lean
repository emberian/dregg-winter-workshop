-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.BoundSet

/-! Emit the isolated bound-program set wrapper. -/
def main : List String → IO Unit
  | [dir] => PanZk.Zkvm.SolanaSquared.BoundSet.emit s!"{dir}/bound_set.semstate"
  | _ => throw (IO.userError "usage: bound-set-emit <sem_vm-dir>")
