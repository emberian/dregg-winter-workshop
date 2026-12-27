-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.AgileVerifierVault

/-!
# Treasury payment policies

An exact payment has a fixed increment per row. A flexible payment supplies
both the increment and the unused room, whose sum must be that fixed amount.
In either case the payment limit comes from the immutable first circuit.
-/

namespace PanZk.ZkLean.TreasuryPolicy

open PanZk.ZkLean.AgileVerifier (Carries stay ofCircuit Admits treasury circuit_stay vault_admits_agile)
open PanZk.ZkLean.VkRefinement (CircuitDesc)
open PanZk.ZkLean.VaultFloor (FloorSpec VaultAdmits VaultSafe VaultLive Allows capOf mul_eq)
open PanZk.ZkLean.ParetoRatchetFloor (Accepts Chain cost admits_iff ratchet_chain_preserves_floor_and_drops_cost)

set_option autoImplicit false

/-- Positive factors are encoded here by their predecessors. -/
structure Policy where
  unitPred : Nat
  sharePred : Nat
  rowsPred : Nat
  flexible : Bool

def Policy.unit (p : Policy) := p.unitPred.succ
def Policy.share (p : Policy) := p.sharePred.succ
def Policy.rows (p : Policy) := p.rowsPred.succ
def Policy.floor (p : Policy) := FloorSpec.mk p.unit (p.share * p.rows)

/-- The gates committed by the constructor in the client. -/
def Policy.first (p : Policy) : CircuitDesc :=
  .mk p.rows (.cons (.mul (.lit p.unit) (.lit p.share) (.wit 0))
    (if p.flexible then
       .cons (.add (.wit 1) (.wit 2) (.wit 0)) (.cons (.add .inp (.wit 1) .out) .nil)
     else .cons (.add .inp (.wit 0) .out) .nil))

theorem initial (p : Policy) : VaultAdmits (.mk p.floor p.first) := by
  unfold Policy.first Policy.floor
  split
  · exact PanZk.ZkLean.VaultFloor.Proofs.split_admitted _ _ _ _
      ⟨p.unitPred, rfl⟩ ⟨p.sharePred, rfl⟩ ⟨p.rowsPred, rfl⟩ (mul_eq _ _)
  · exact PanZk.ZkLean.ParetoRatchetFloor.Proofs.pay_admitted _ _ _ _
      ⟨p.unitPred, rfl⟩ ⟨p.sharePred, rfl⟩ ⟨p.rowsPred, rfl⟩ (mul_eq _ _)

theorem cap (p : Policy) : capOf p.floor = p.unit * (p.share * p.rows) := mul_eq p.unit (p.share * p.rows)

/-- Every implementation the kernel can put in force remains a verifier
of the same meter. Its state is the original count with no conversion. -/
theorem implements_meter {p : Policy} {vk : CircuitDesc} (h : VaultAdmits (.mk p.floor vk)) :
    Admits (treasury (capOf p.floor)) (ofCircuit vk) ∧ Carries stay (ofCircuit p.first) (ofCircuit vk) := by
  rw [cap]
  exact ⟨vault_admits_agile _ _ _ h, circuit_stay _ _⟩

/-- Every accepted payment by a replacement is also one the first
circuit accepts. Each replacement saves at least one constraint row. -/
theorem replacements {p : Policy} {vk : CircuitDesc} {n : Nat} (h : Chain n p.first vk) :
    Admits (treasury (capOf p.floor)) (ofCircuit vk) ∧
    Carries stay (ofCircuit p.first) (ofCircuit vk) ∧
    VaultSafe p.floor vk ∧ VaultLive vk ∧ cost vk + n ≤ cost p.first ∧
    ∀ i w, Accepts vk i (i + w) → Accepts p.first i (i + w) ∧ w ≤ capOf p.floor := by
  obtain ⟨ok, same, saved, _, _⟩ := ratchet_chain_preserves_floor_and_drops_cost (initial p) h
  obtain ⟨admitted, carry⟩ := implements_meter (p := p) ok
  refine ⟨admitted, carry, ok.1, ok.2, saved, ?_⟩
  intro i w hw
  have a := (admits_iff _ _ |>.1 ok).1 _ _ hw
  have b := (PanZk.ZkLean.VaultFloor.allows_iff.1 a).2
  rw [cap]
  exact ⟨(same _ _).1 hw, Nat.le_of_add_le_add_left b⟩

#assert_std_axioms initial cap implements_meter replacements

end PanZk.ZkLean.TreasuryPolicy
