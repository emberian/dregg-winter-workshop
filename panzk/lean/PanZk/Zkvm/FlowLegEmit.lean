-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowCollect
import PanZk.Zkvm.SolanaSquaredPool5FlowInsert

/-! Emit the two keeperless flow lane-18 state books (`pool5_flow_collect_leg.semstate` and
`pool5_flow_insert_leg.semstate`) into a target `sem_vm` directory after verifying `checkBookCosts`,
`checkUniqueRegionIds`, `chainedRegions`, and `SemVmLinks.RegionWF` on every region. -/

def main : List String → IO Unit
  | [dir] => do
    PanZk.Zkvm.SolanaSquared.Pool5FlowCollect.emit s!"{dir}/pool5_flow_collect_leg.semstate"
    PanZk.Zkvm.SolanaSquared.Pool5FlowInsert.emitInsert s!"{dir}/pool5_flow_insert_leg.semstate"
  | _ => throw (IO.userError "usage: flow-leg-emit <sem_vm-dir>")
