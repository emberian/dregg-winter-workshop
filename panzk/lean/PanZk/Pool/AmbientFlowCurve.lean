-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.AmbientFlowPrivacy
import PanZk.Pool.FlowCurve

/-!
# The sum of a batch of flow curves is the view of `AmbientFlowPrivacy`

A schedule of `PanZk.Pool.FlowCurve` is a list of 256 steps (`curve`). A batch of a trader and a cover adds up to the view of the one
under the other (`curve_sum`), and what is published of a batch, the demand and the supply at each price, determines those sums of
steps (`steps_of_published`): so what `AmbientFlowPrivacy` says of a view it says of `AggregateExcessDemand`.
-/

namespace PanZk.Pool.AmbientFlowPrivacy

open PanZk.Pool.FlowCurve (FlowStepSchedule sumSchedules buyDemandByTick sellSupplyByTick suffixSumFrom prefixSumTo)

set_option autoImplicit false

/-- A schedule as a list of its 256 steps. -/
def curve (s : FlowStepSchedule) : List Nat := List.ofFn s.buySteps ++ List.ofFn s.sellSteps

/-- **What a batch of a trader and a cover adds up to** is the view. -/
theorem curve_sum (t c : FlowStepSchedule) : curve (sumSchedules [t, c]) = view (curve t) (curve c) := by
  apply List.ext_getElem (by simp only [curve, view, List.length_append, List.length_ofFn, List.length_zipWith, Nat.min_self])
  intro i h1 h2
  simp only [curve, view, sumSchedules, List.getElem_zipWith, List.getElem_append, List.length_ofFn, List.getElem_ofFn,
    Nat.add_zero]
  split <;> rfl

private theorem steps_of_suffix {f g : Fin 128 → Nat} (h : ∀ r, r ≤ 128 → suffixSumFrom f r = suffixSumFrom g r) : f = g := by
  funext i
  have h1 := h (128 - i.val) (by omega)
  have h0 := h (127 - i.val) (by omega)
  rw [show 128 - i.val = (127 - i.val) + 1 by omega] at h1
  simp only [suffixSumFrom, h0] at h1
  have e : 128 - ((127 - i.val) + 1) = i.val := by omega
  simp only [e, i.isLt, ↓reduceDIte, Fin.eta] at h1
  omega

private theorem steps_of_prefix {f g : Fin 128 → Nat} (h : ∀ k, k < 128 → prefixSumTo f k = prefixSumTo g k) : f = g := by
  funext ⟨i, hi⟩
  cases i with
  | zero => exact h 0 hi
  | succ k =>
    have h1 := h (k + 1) hi
    simp only [prefixSumTo, h k (by omega), hi, ↓reduceDIte] at h1
    omega

/-- **The published demand and supply say the steps**, and so nothing else than the view: two batches that show the same demand
and supply at each price have the same sums of steps. -/
theorem steps_of_published {s s' : FlowStepSchedule} (hb : ∀ t, buyDemandByTick s t = buyDemandByTick s' t)
    (hs : ∀ t, sellSupplyByTick s t = sellSupplyByTick s' t) : curve s = curve s' := by
  have b : s.buySteps = s'.buySteps := steps_of_suffix fun r hr => by
    cases r with
    | zero => rfl
    | succ r =>
      have := hb ⟨128 - (r + 1), by omega⟩
      simp only [buyDemandByTick] at this
      rwa [show 128 - (128 - (r + 1)) = r + 1 by omega] at this
  have e : s.sellSteps = s'.sellSteps := steps_of_prefix fun k hk => hs ⟨k, hk⟩
  rw [curve, curve, b, e]

#assert_std_axioms
  curve_sum
  steps_of_published

end PanZk.Pool.AmbientFlowPrivacy
