-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5Leg
import PanZk.Zkvm.SolanaSquaredCredentialLeg

/-! Emit the pool spend and the three credential programs into a target `sem_vm` directory. -/

def main : List String → IO Unit
  | [dir] => do
    PanZk.Zkvm.SolanaSquared.Pool5Leg.emit s!"{dir}/pool5_spend_leg.semstate"
    PanZk.Zkvm.SolanaSquared.CredentialLeg.emit s!"{dir}/uniform_vc_leg.semstate"
    PanZk.Zkvm.SolanaSquared.CredentialLeg.emitWord s!"{dir}/credential_word.semstate"
    PanZk.Zkvm.SolanaSquared.CredentialLeg.emitPass s!"{dir}/credential_pass.semstate"
  | _ => throw (IO.userError "usage: hiding-leg-emit <sem_vm-dir>")
