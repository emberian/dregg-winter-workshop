-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowCollect
import PanZk.Zkvm.SolanaSquaredPool5FlowClearOrders
import PanZk.Zkvm.SolanaSquaredCredentialLeg

/-! Emit the pool spend, Flow orders and collection, and the three credential programs into a target `sem_vm` directory. -/

def main : List String → IO Unit
  | ["flow-collect", dir] => PanZk.Zkvm.SolanaSquared.Pool5FlowCollect.emit s!"{dir}/pool5_flow_collect_leg.semstate"
  | ["flow-orders", dir] => PanZk.Zkvm.SolanaSquared.Pool5FlowClear.emitOrders s!"{dir}/pool5_flow_orders.semstate"
  | [dir] => do
    PanZk.Zkvm.SolanaSquared.Pool5Leg.emit s!"{dir}/pool5_spend_leg.semstate"
    PanZk.Zkvm.SolanaSquared.CredentialLeg.emit s!"{dir}/uniform_vc_leg.semstate"
    PanZk.Zkvm.SolanaSquared.CredentialLeg.emitWord s!"{dir}/credential_word.semstate"
    PanZk.Zkvm.SolanaSquared.CredentialLeg.emitPass s!"{dir}/credential_pass.semstate"
  | _ => throw (IO.userError "usage: hiding-leg-emit [flow-orders|flow-collect] <sem_vm-dir>")
