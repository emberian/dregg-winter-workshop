-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.VaultFloorModel
import PanZk.ZkLean.KernelPreludeConsistency

/-!
# PanZk.ZkLean.VaultFloorConsistency — what a kernel proof of `VaultAdmits` tells whoever checks it

About every derivation of the kernel's judgments over the environment in which the statement about a treasury's floor is exported:

* `vault_consistent_below_three`: none that types only the sorts `Prop`, `Type` and `Type 1` proves `∀ P : Prop, P`.
* `vault_admits_below_three`: **one that proves the statement about a claim makes Lean's `VaultAdmits` of that claim true.** So the kernel proof
  is of the floor and the circuit themselves and not only of a term: no such derivation admits the circuit that goes a lamport over, or
  the one nobody satisfies (`no_proof_over`, `no_proof_dead`).

Neither has a hypothesis: the sets are `KernelSets.threeUniverses`.
-/

namespace PanZk.ZkLean.VaultFloorConsistency

open PanZk.ZkLean PanZk.ZkLean.KernelPrelude PanZk.ZkLean.VaultFloorEnv PanZk.ZkLean.VaultFloorModel PanZk.ZkLean.KernelPreludeModel
open PanZk.ZkLean.KernelModel hiding entries val constVal
open PanZk.ZkLean.KernelConsistency (Below)
open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc)
open PanZk.ZkLean.VaultFloor (FloorSpec Claim Bits num bitsOf num_bitsOf VaultAdmits)

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N} {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

/-! ## The terms of a claim denote it -/

/-- A number written by its bits denotes it. -/
theorem v_num (n : Nat) : V (val M) ℓ ρ (numE n) σ n :=
  h_eq (v_app v_numC (v_bitsE (bitsOf n))) (congrArg Rep.c (num_bitsOf n)) rfl

theorem v_wireE : ∀ x, V (val M) ℓ ρ (wireE x) σ x
  | .inp => v_const rfl
  | .out => v_const rfl
  | .wit i => v_app (v_const (t := Wire.wit) rfl) (v_index i)
  | .lit n => v_app (v_const (t := Wire.lit) rfl) (v_num n)

theorem v_gateE : ∀ g, V (val M) ℓ ρ (gateE g) σ g
  | .mul a b d => v_app (v_app (v_app (v_const (t := Gate.mul) rfl) (v_wireE a)) (v_wireE b)) (v_wireE d)
  | .add a b d => v_app (v_app (v_app (v_const (t := Gate.add) rfl) (v_wireE a)) (v_wireE b)) (v_wireE d)

theorem v_gatesE : ∀ gs, V (val M) ℓ ρ (gatesE gs) σ gs
  | .nil => v_const rfl
  | .cons g gs => v_app (v_app (v_const (t := Gates.cons) rfl) (v_gateE g)) (v_gatesE gs)

theorem v_claimE : ∀ cl, V (val M) ℓ ρ (claimE cl) σ cl
  | .mk (.mk u n) (.mk rows gs) =>
    v_app (v_app (v_const (t := Claim.mk) rfl) (v_app (v_app (v_const (t := FloorSpec.mk) rfl) (v_num u)) (v_num n)))
      (v_app (v_app (v_const (t := CircuitDesc.mk) rfl) (v_num rows)) (v_gatesE gs))

theorem v_goalE (cl : Claim) : V (val M) ℓ ρ (goalE cl) σ (VaultAdmits cl) := v_app (v_const (t := VaultAdmits) rfl) (v_claimE cl)

/-! ## Derivations -/

/-- **No derivation over the floor's environment that types only `Prop`, `Type` and `Type 1` proves every proposition.** -/
theorem vault_consistent_below_three (lps : List Nat) : ¬ ∃ pf, EqIn (Below 3) ⟨env, lps⟩ [] pf pf falseE :=
  falseE_no_proof (vaultModel KernelSets.threeUniverses (by decide)) (by decide) lps

/-- In a model that covers the sorts of a proof of the statement about `cl`, the claim is admitted. -/
theorem vault_admits_of_model (M : SetModel.{w} N) (hN : 0 < N) {lps : List Nat} {cl : Claim} {pf : Expr}
    (h : EqIn (Below N) ⟨env, lps⟩ [] pf pf (goalE cl)) : VaultAdmits cl :=
  prop_of_proof (vaultModel M hN) (fun _ => v_goalE cl) h

/-- **A kernel proof of the statement about a floor and a circuit makes Lean's statement about them true**, if it types only `Prop`, `Type` and
`Type 1`. -/
theorem vault_admits_below_three {lps : List Nat} {cl : Claim} {pf : Expr} (h : EqIn (Below 3) ⟨env, lps⟩ [] pf pf (goalE cl)) : VaultAdmits cl :=
  vault_admits_of_model KernelSets.threeUniverses (by decide) h

/-- The gates `u * c = w0`, `w0 + 1 = w3`, `w1 + w2 = w3`, `inp + w1 = out`, one lamport over the floor `u, c`. -/
def overVk (u n : Nat) : CircuitDesc :=
  .mk 1 (.cons (.mul (.lit u) (.lit n) (.wit 0)) (.cons (.add (.wit 0) (.lit 1) (.wit 3)) (.cons (.add (.wit 1) (.wit 2) (.wit 3))
    (.cons (.add .inp (.wit 1) .out) .nil))))

/-- No derivation admits the circuit that releases one lamport more than its floor. -/
theorem no_proof_over (u n : Nat) (lps : List Nat) (pf : Expr) : ¬ EqIn (Below 3) ⟨env, lps⟩ [] pf pf (goalE (.mk (.mk u n) (overVk u n))) :=
  fun h => VaultFloor.over_not_admitted u n (vault_admits_below_three h)

/-- None admits the circuit nobody satisfies, though it is safe for every floor. -/
theorem no_proof_dead (f : FloorSpec) (lps : List Nat) (pf : Expr) :
    ¬ EqIn (Below 3) ⟨env, lps⟩ [] pf pf (goalE (.mk f (.mk 1 (.cons (.add (.lit 1) (.lit 0) (.lit 0)) .nil)))) := fun h => by
  cases f; exact VaultFloor.dead_not_live (vault_admits_below_three h).2

/-- A certificate that lists only sorts below three and is accepted at the statement makes it true. -/
theorem vault_admits_of_certificate {lps : List Nat} {cl : Claim} {ct : TyCert} {pf : Expr} (hs : sortsT (fun u => decide (Below 3 u)) ct = true)
    (h : checkTy ⟨env, lps⟩ [] ct = some (pf, goalE cl)) : VaultAdmits cl :=
  vault_admits_below_three ((checkTy_in _ _ ct _ _ hs h).mono fun _ hu => of_decide_eq_true hu)

#assert_std_axioms vaultModel vault_consistent_below_three vault_admits_of_model vault_admits_below_three no_proof_over no_proof_dead
  vault_admits_of_certificate

end PanZk.ZkLean.VaultFloorConsistency
