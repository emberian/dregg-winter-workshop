-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelConsistencyBook
import PanZk.ZkLean.VaultFloorConsistency
import Dsig.Tooth

/-!
# PanZk.ZkLean.VaultFloorRun — an accepted run of the CIC book at a treasury's statement admits the circuit

`run_admits`: an accepted run whose header commits to the floor's environment and to the statement about a claim makes Lean's `VaultAdmits` of
that claim true, or it exhibits a hash event among the blocks of the run and of its statement. Nothing is assumed of the kernel or of
sets.
-/

namespace PanZk.ZkLean.VaultFloorRun

open PanZk.ZkLean.SemVmBook PanZk.ZkLean.KernelConsistencyBook
open PanZk.ZkLean.VaultFloor (Claim VaultAdmits)

set_option autoImplicit false

/-- **An accepted run at the statement about a floor and a circuit admits the circuit for the floor**, or exhibits a hash event. -/
theorem run_admits {H : Sponge64} {cl : Claim} (r : AcceptedRun H VaultFloorEnv.env (VaultFloorEnv.goalE cl)) : r.Event ∨ VaultAdmits cl :=
  r.typed.imp_right fun ⟨_, h⟩ => VaultFloorConsistency.vault_admits_below_three h

/-- A run without a hash event is of no circuit that goes a lamport over its floor. -/
#tooth tooth_no_run_admits_one_over : ∀ {H : Sponge64} {u n : Nat}
    (r : AcceptedRun H VaultFloorEnv.env (VaultFloorEnv.goalE (.mk (.mk u n) (VaultFloorConsistency.overVk u n)))), r.Event := by
  intro H u n r
  exact (run_admits r).resolve_right (VaultFloor.over_not_admitted u n)

#assert_std_axioms run_admits tooth_no_run_admits_one_over

end PanZk.ZkLean.VaultFloorRun
