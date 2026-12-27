-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5Leg
import PanZk.Zkvm.SolanaSquaredCredentialLeg

/-! Emit the two lane-18 hiding-slab leg state books (`pool5_spend_leg.semstate` and
`uniform_vc_leg.semstate`) into a target `sem_vm` directory. -/

def main : List String → IO Unit
  | [dir] => do
    PanZk.Zkvm.SolanaSquared.Pool5Leg.emit s!"{dir}/pool5_spend_leg.semstate"
    PanZk.Zkvm.SolanaSquared.CredentialLeg.emit s!"{dir}/uniform_vc_leg.semstate"
  | _ => throw (IO.userError "usage: hiding-leg-emit <sem_vm-dir>")
