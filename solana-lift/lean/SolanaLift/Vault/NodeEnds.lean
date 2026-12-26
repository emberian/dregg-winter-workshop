-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.NodeKept
import SolanaLift.Vault.NodeRuns
import SolanaLift.Vault.NodeBond1
import SolanaLift.Vault.NodeBond2
import SolanaLift.Vault.NodeBond3
import SolanaLift.Vault.NodeBond4
import SolanaLift.Vault.NodeBond5
import SolanaLift.Vault.NodeSend1
import SolanaLift.Vault.NodeSend2
import SolanaLift.Vault.NodeSend3
import SolanaLift.Vault.NodeSend4
import SolanaLift.Vault.NodeUnbond
import SolanaLift.Vault.NodeSlash
import SolanaLift.Vault.NodeSettle1
import SolanaLift.Vault.NodeSettle2
import SolanaLift.Vault.NodeSettle3

/-!
# Every instruction of the node's vault program ends as its way says
-/

namespace SolanaLift.Vault.Node

set_option autoImplicit false

theorem bond_ends : ∀ l ∈ bondWay.shapes_, bondWay.Ends l := by
  rw [show bondWay.shapes_ = [NodeBond1.runsl, NodeBond2.runsl, NodeBond3.runsl, NodeBond4.runsl, NodeBond5.runsl] by decide +kernel]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨NodeBond1.runs, NodeBond2.runs, NodeBond3.runs, NodeBond4.runs, NodeBond5.runs⟩
theorem send_ends : ∀ l ∈ sendWay.shapes_, sendWay.Ends l := by
  rw [show sendWay.shapes_ = [NodeSend1.runsl, NodeSend2.runsl, NodeSend3.runsl, NodeSend4.runsl] by decide +kernel]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨NodeSend1.runs, NodeSend2.runs, NodeSend3.runs, NodeSend4.runs⟩
theorem unbond_ends : ∀ l ∈ unbondWay.shapes_, unbondWay.Ends l := by
  rw [show unbondWay.shapes_ = [NodeUnbond.w0l, NodeUnbond.w1l, NodeUnbond.w2l, NodeUnbond.w3l, NodeUnbond.w4l, NodeUnbond.w5l, NodeUnbond.w6l] by decide +kernel]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨NodeUnbond.w0, NodeUnbond.w1, NodeUnbond.w2, NodeUnbond.w3, NodeUnbond.w4, NodeUnbond.w5, NodeUnbond.w6⟩
theorem slash_ends : ∀ l ∈ slashWay.shapes_, slashWay.Ends l := by
  rw [show slashWay.shapes_ = [NodeSlash.slash0l, NodeSlash.slash1l] by decide +kernel]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨NodeSlash.slash0, NodeSlash.slash1⟩
theorem share_ends : ∀ l ∈ shareWay.shapes_, shareWay.Ends l := by
  rw [show shareWay.shapes_ = [NodeSlash.share0l, NodeSlash.share1l] by decide +kernel]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨NodeSlash.share0, NodeSlash.share1⟩
theorem settle_ends : ∀ l ∈ settleWay.shapes_, settleWay.Ends l := by
  rw [show settleWay.shapes_ = [NodeSettle1.w0l, NodeSettle1.w1l, NodeSettle1.w2l, NodeSettle1.w3l, NodeSettle1.w4l, NodeSettle2.w0l, NodeSettle2.w1l, NodeSettle2.w2l, NodeSettle2.w3l, NodeSettle2.w4l, NodeSettle3.w0l, NodeSettle3.w1l, NodeSettle3.w2l, NodeSettle3.w3l, NodeSettle3.w4l] by decide +kernel]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨NodeSettle1.w0, NodeSettle1.w1, NodeSettle1.w2, NodeSettle1.w3, NodeSettle1.w4, NodeSettle2.w0, NodeSettle2.w1, NodeSettle2.w2, NodeSettle2.w3, NodeSettle2.w4, NodeSettle3.w0, NodeSettle3.w1, NodeSettle3.w2, NodeSettle3.w3, NodeSettle3.w4⟩

/-- The way of each instruction, but for an escape by a key. -/
def ways : List Way := [openWay, depositWay, settleWay, claimWay, bondWay, unbondWay, releaseWay, slashWay, anchorWay, closeCheckWay, flowsWay, checkSettleWay, freezeWay, reclaimWay, leaveWay, closeWay, shareWay,
  sendWay, fetchWay, postWay, readWay, sealWay, takeWay]

theorem ways_fit : ways.all Way.fit = true := by decide +kernel
/-- **Each ends as it is asked, in every way in which its accounts can be the same.** -/
theorem ways_end : ∀ w ∈ ways, ∀ l ∈ w.shapes_, w.Ends l := by
  simp only [ways, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨open_ends, deposit_ends, settle_ends, claim_ends, bond_ends, unbond_ends, release_ends, slash_ends, anchor_ends, closeCheck_ends, flows_ends, checkSettle_ends, freeze_ends, reclaim_ends, leave_ends, close_ends,
    share_ends, send_ends, fetch_ends, post_ends, read_ends, seal_ends, take_ends⟩

end SolanaLift.Vault.Node
