-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PartitionMarket
import PanZk.Zkvm.ScoringDealer
import Dsig.Tactics.StdAxioms

/-!
# A market over knots, and the dealer in it

`solana_squared::partition_key::Basis::Knots`: the legs are bumps over knots that need not be evenly apart, and the number is taken for the one under it that is so many times `step`
from the first knot. So there are few outcomes.

* `knots`: the basis. At every number its legs come to a set, and nothing is asked of the knots but that there is a leg.
* `outcome_is_told_apart`: every number is paid as one of `count` numbers.
* `loss_at_every_outcome`: a dealer whose potential is over those numbers loses at most what it was founded with, at **every** number there is. Without the grid this does not follow: the
  bound is at the states of the potential, and between two of them a dealer can lose more.
-/

namespace PanZk.Zkvm.CanonicalMarkets

open PanZk.Zkvm.SolanaSquared.PartitionMarket
open PanZk.Zkvm.ScoringDealer (NurbsSpec nurbsBasisQ62 nurbsBasisQ62_sum_eq_one normalizeToTarget_length valueAt one hullLmsrValue hull_bounded_loss stateInventory subsidyOf)

theorem total_shift (f : Nat → Nat) : ∀ K, total (K + 1) f = f 0 + total K fun i => f (i + 1)
  | 0 => by simp [total]
  | K + 1 => by rw [total, total_shift f K, total]; omega

/-- What a list has in its first `K` places is its sum, when it has no more places. -/
theorem total_valueAt : ∀ (l : List Nat) (K : Nat), l.length ≤ K → total K (valueAt l) = l.sum
  | [], K, _ => (total_congr fun i _ => by simp [valueAt]).trans (total_zero K)
  | a :: l, 0, h => by simp at h
  | a :: l, K + 1, h => by
    rw [total_shift, List.sum_cons, ← total_valueAt l K (by simpa using h)]
    rw [total_congr (g := valueAt l) fun i _ => by simp [valueAt]]
    simp [valueAt]

theorem basis_length (spec : NurbsSpec) (hw : spec.weights.length = spec.numLegs) (x : Int) : (nurbsBasisQ62 spec x).length ≤ spec.numLegs := by
  unfold nurbsBasisQ62
  rw [normalizeToTarget_length, List.length_zipWith, hw]
  exact Nat.min_le_right _ _

theorem legs_total (spec : NurbsSpec) (some : 0 < spec.numLegs) (hw : spec.weights.length = spec.numLegs) (x : Int) :
    total spec.numLegs (valueAt (nurbsBasisQ62 spec x)) = one := by
  rw [total_valueAt _ _ (basis_length spec hw x), nurbsBasisQ62_sum_eq_one spec x some hw]

/-- The number that `x` is taken for: between `lo` and `hi`, and so many times `step` from `lo`. -/
def told (lo hi step x : Nat) : Nat := max lo (min x hi) - (max lo (min x hi) - lo) % step

/-- What the legs of a set are paid at `x` (Rust `Basis::pays` of `Knots`). -/
def knots (Q : Nat) (spec : NurbsSpec) (lo hi step : Nat) (some : 0 < spec.numLegs) (hw : spec.weights.length = spec.numLegs) : Basis Nat spec.numLegs Q :=
  .ofWeights Q one (fun x => valueAt (nurbsBasisQ62 spec (told lo hi step x))) (by decide) fun x => legs_total spec some hw _

/-- How many numbers there are. -/
def count (lo hi step : Nat) : Nat := (hi - lo) / step + 1

/-- **Every number is taken for one of a few** (requiring `0 < step` so `step = 0` cannot collapse
`[lo, hi]` to `count = 1`, and proving the grid bin width `max lo (min x hi) < told + step`). -/
theorem outcome_is_told_apart {lo hi : Nat} (step : Nat) (hStep : 0 < step) (h : lo ≤ hi) (x : Nat) :
    ∃ i < count lo hi step, told lo hi step x = lo + i * step ∧ max lo (min x hi) < told lo hi step x + step := by
  refine ⟨(max lo (min x hi) - lo) / step, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)), ?_, ?_⟩
  · have split := Nat.div_add_mod (max lo (min x hi) - lo) step
    rw [Nat.mul_comm] at split
    unfold told
    omega
  · have hmod : (max lo (min x hi) - lo) % step < step := Nat.mod_lt _ hStep
    unfold told
    omega

/-- What a dealer's potential is over: the legs' parts at each number that is told apart, and `fail` for when nobody could say. -/
def states (spec : NurbsSpec) (lo hi step : Nat) (fail : List Nat) : List (List Nat) :=
  (List.range (count lo hi step)).map (fun i => nurbsBasisQ62 spec ((lo + i * step : Nat) : Int)) ++ [fail]

theorem states_length (spec : NurbsSpec) (lo hi step : Nat) (fail : List Nat) : (states spec lo hi step fail).length = count lo hi step + 1 := by
  simp [states]

/-- What the dealer has for its legs at an outcome. -/
def pays (spec : NurbsSpec) (lo hi step : Nat) (fail : List Nat) : Outcome Nat → List Nat
  | .valid x => nurbsBasisQ62 spec (told lo hi step x)
  | .failure => fail

theorem pays_is_a_state (spec : NurbsSpec) {lo hi : Nat} (step : Nat) (hStep : 0 < step) (h : lo ≤ hi) (fail : List Nat) (ω : Outcome Nat) :
    pays spec lo hi step fail ω ∈ states spec lo hi step fail := by
  cases ω with
  | failure => exact List.mem_append_right _ (List.mem_singleton.2 rfl)
  | valid x =>
    obtain ⟨i, hi', e, _⟩ := outcome_is_told_apart step hStep h x
    exact List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi', by rw [pays, e]⟩)

/-- **A dealer loses at most what it was founded with, at every number there is and when nobody could say**, whatever trades it took: each kept its potential (`hmono`,
`ScoringDealer.potential_life`), and every outcome is one of the states of that potential. -/
theorem loss_at_every_outcome (b : Nat) (spec : NurbsSpec) {lo hi : Nat} (step : Nat) (hStep : 0 < step) (h : lo ≤ hi) (fail : List Nat) (deposit cash : Int) (inventory : List Nat)
    (hmono : deposit + hullLmsrValue b (states spec lo hi step fail) (List.replicate spec.numLegs 0) ≤ cash + hullLmsrValue b (states spec lo hi step fail) inventory)
    (ω : Outcome Nat) :
    deposit - (cash + (stateInventory (pays spec lo hi step fail ω) inventory : Int)) ≤ (subsidyOf b (count lo hi step + 1) : Int) := by
  obtain ⟨m, hm, e⟩ := List.getElem_of_mem (pays_is_a_state spec step hStep h fail ω)
  have := hull_bounded_loss b _ deposit spec.numLegs inventory cash hmono m hm
  rwa [e, states_length] at this

#assert_std_axioms total_valueAt legs_total outcome_is_told_apart pays_is_a_state loss_at_every_outcome

end PanZk.Zkvm.CanonicalMarkets
