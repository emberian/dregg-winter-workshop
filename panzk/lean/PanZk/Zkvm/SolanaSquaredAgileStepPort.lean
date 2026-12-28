-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileStepBook
import PanZk.Zkvm.SolanaSquaredAgileEntryPort

/-!
# Step gains on the kernel account port

The published words determine both signed gains. The outer leg supplies an
asset id separately. The kernel omits the second movement at asset id zero.
Agreement with both movements at the assets named by the terms therefore
requires a matching nonzero id whenever the second gain is nonzero.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (B comp)
open PanZk.ZkLean.SemVmBook (Sponge64)
open PanZk.ZkLean.SemVmBookSound (SemSponge)

set_option autoImplicit false

/-- Use the signed words at indices 1 and 2 of this run's output. No equality
between the asset on an outer leg and the terms is assumed. -/
theorem agile_step_port {H : Sponge64} {mem : Heap} {rec : SRec}
    (run : BookSem agileBook mem (SemSponge H) rec) (entry : rec.region = 19#64)
    (ok : rec.status = 0#64) (step : (B mem 1).d = 3#64) (p : Balances) (asset : Word) :
    let g0 := spineWord mem (mem rec.ret).2 1
    let g1 := spineWord mem (mem rec.ret).2 2
    let d0 := ((B mem 16).a.toNat : Int) - (B mem 17).a.toNat - (B mem 16).c.toNat
    let d1 := ((B mem 16).b.toNat : Int) - (B mem 17).b.toNat - (B mem 16).d.toNat
    let after := adjust p (ofDeltas (deltasOf g0 asset g1))
    dgAt rec.carry 4 = chain (comp H) (termBlocks mem) ∧
      g0.toInt = d0 ∧ g1.toInt = d1 ∧ PortChange p asset g0 g1 d0 d1 ∧
      ((∀ x, net after x = net p x + ((if native = x then d0 else 0) +
        (if (B mem 4).a = x then d1 else 0))) ↔ (asset ≠ native ∧ asset = (B mem 4).a) ∨ d1 = 0) := by
  obtain ⟨_, _, took, _, _, _, g0, g1, _, _, accepted⟩ := agile_step run entry ok step
  have pub := accepted.settled.published.2
  obtain ⟨_, _, e0, e1⟩ := accepted.checked.amounts
  have h := port_change p asset g0 g1
  rw [e0, e1] at h
  dsimp only
  rw [pub 1 g0 rfl, pub 2 g1 rfl]
  refine ⟨took.terms.1, e0, e1, h, ?_⟩
  constructor
  · intro both
    by_cases id : asset ≠ native ∧ asset = (B mem 4).a
    · exact .inl id
    right
    have e := (h.1 (B mem 4).a).symm.trans (both (B mem 4).a)
    rw [ite_eq_right id, ite_eq_left (Eq.refl (B mem 4).a)] at e
    omega
  · rintro (⟨nz, eq⟩ | z) x
    · rw [← eq]
      exact h.2.mpr (.inl nz) x
    · simpa only [z, ite_self] using h.1 x

/-- The closing rule `bound_leg` supplies equality of movements. This suffices
to transfer the account calculation even if the raw second word is absent. -/
theorem agile_step_bound_port {H : Sponge64} {mem : Heap} {rec : SRec}
    (run : BookSem agileBook mem (SemSponge H) rec) (entry : rec.region = 19#64)
    (ok : rec.status = 0#64) (step : (B mem 1).d = 3#64) (p : Balances)
    (asset outer d0 d1 : Word)
    (same : deltasOf d0 outer d1 = deltasOf (spineWord mem (mem rec.ret).2 1)
      asset (spineWord mem (mem rec.ret).2 2)) :
    let amount0 := ((B mem 16).a.toNat : Int) - (B mem 17).a.toNat - (B mem 16).c.toNat
    let amount1 := ((B mem 16).b.toNat : Int) - (B mem 17).b.toNat - (B mem 16).d.toNat
    let after := adjust p (ofDeltas (deltasOf d0 outer d1))
    (∀ x, net after x = net p x + ((if native = x then amount0 else 0) +
      (if (B mem 4).a = x then amount1 else 0))) ↔
        (asset ≠ native ∧ asset = (B mem 4).a) ∨ amount1 = 0 := by
  rw [same]
  exact (agile_step_port run entry ok step p asset).2.2.2.2

#assert_std_axioms agile_step_port agile_step_bound_port

end PanZk.Zkvm.SolanaSquared.Agile
