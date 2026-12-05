import PanZk.HolMeta.DefModel

/-!
`Sat` for closed sequents is truth at every type instance.

A closed sequent's truth does not depend on the free variables, and its
truth in a model reindexed by `σ` is the truth of its instance by `σ` in the
model. So a model satisfies a set of closed sequents without hypotheses, at
every type instance and under every valuation, exactly when it makes the
sequents and all their type instances true. This lets a definition's
sequents be checked in one model, with no reindexed model in sight.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory

theorem holds_setFvar_closed (M : Model) (φ : (n : OTName) → (ty : HolType) → semTy M.var M.op ty)
    {c : Term} (w : Wt [] c (boolAt 0)) (hc : closedTm c) :
    Holds (M.setFvar φ) c ↔ Holds M c := by
  rw [holds_of_wt _ w, holds_of_wt M w]
  unfold holds
  rw [denote_setFvar_closed M φ w hc ()]
  exact Iff.rfl

/-- A set of closed sequents without hypotheses holds in `M` at every type
instance and under every valuation when every type instance of each is true
in `M`. -/
theorem sat_of_instances {Δ : List (List Term × Term)} {M : Model}
    (hΔ : ∀ q, q ∈ Δ → q.1 = [] ∧ closedTm q.2 ∧ IsBool q.2)
    (h0 : ∀ q, q ∈ Δ → Holds M q.2)
    (hσ : ∀ q, q ∈ Δ → ∀ σ, Holds M (tmTySubst σ q.2)) : Sat Δ M := by
  refine ⟨?_, ?_⟩
  · intro φ q hq _
    obtain ⟨_, hc, ⟨w⟩⟩ := hΔ q hq
    exact (holds_setFvar_closed M φ w hc).mpr (h0 q hq)
  · intro σ φ q hq _
    obtain ⟨_, hc, ⟨w⟩⟩ := hΔ q hq
    exact (holds_setFvar_closed _ φ w hc).mpr ((holds_instTy M σ w).mp (hσ q hq σ))

end PanZk.HolMeta
