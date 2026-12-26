-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.NodeWays

/-!
# The runs of the node's vault program that the kernel does at once
-/

namespace SolanaLift.Vault.Node

set_option autoImplicit false
-- One after another, for the memory.
set_option Elab.async false

theorem open_ends : ∀ l ∈ openWay.shapes_, openWay.Ends l := Way.ends (by decide +kernel)
theorem deposit_ends : ∀ l ∈ depositWay.shapes_, depositWay.Ends l := Way.ends (by decide +kernel)
theorem release_ends : ∀ l ∈ releaseWay.shapes_, releaseWay.Ends l := Way.ends (by decide +kernel)
theorem anchor_ends : ∀ l ∈ anchorWay.shapes_, anchorWay.Ends l := Way.ends (by decide +kernel)
theorem closeCheck_ends : ∀ l ∈ closeCheckWay.shapes_, closeCheckWay.Ends l := Way.ends (by decide +kernel)
theorem flows_ends : ∀ l ∈ flowsWay.shapes_, flowsWay.Ends l := Way.ends (by decide +kernel)
theorem checkSettle_ends : ∀ l ∈ checkSettleWay.shapes_, checkSettleWay.Ends l := Way.ends (by decide +kernel)
theorem freeze_ends : ∀ l ∈ freezeWay.shapes_, freezeWay.Ends l := Way.ends (by decide +kernel)
theorem reclaim_ends : ∀ l ∈ reclaimWay.shapes_, reclaimWay.Ends l := Way.ends (by decide +kernel)
theorem close_ends : ∀ l ∈ closeWay.shapes_, closeWay.Ends l := Way.ends (by decide +kernel)
theorem fetch_ends : ∀ l ∈ fetchWay.shapes_, fetchWay.Ends l := Way.ends (by decide +kernel)
theorem post_ends : ∀ l ∈ postWay.shapes_, postWay.Ends l := Way.ends (by decide +kernel)
theorem read_ends : ∀ l ∈ readWay.shapes_, readWay.Ends l := Way.ends (by decide +kernel)
theorem seal_ends : ∀ l ∈ sealWay.shapes_, sealWay.Ends l := Way.ends (by decide +kernel)
theorem take_ends : ∀ l ∈ takeWay.shapes_, takeWay.Ends l := Way.ends (by decide +kernel)
theorem claim_ends : ∀ l ∈ claimWay.shapes_, claimWay.Ends l := Way.ends (by decide +kernel)
theorem leave_ends : ∀ l ∈ leaveWay.shapes_, leaveWay.Ends l := Way.ends (by decide +kernel)

end SolanaLift.Vault.Node
