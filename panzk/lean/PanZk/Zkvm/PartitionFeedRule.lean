-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PartitionMarket
import PanZk.Zkvm.PartitionFeed

/-! The reading assumed here is the authenticated record in Seen. The
first word is the outcome, while the upper words of the exposed record
contain time and status. This file identifies the rule, step and basis
under that assumption. Enrollment and delivery of Seen are separate. -/

namespace PanZk.Zkvm.GeneralVenueBook.PartitionFeed
open SolanaSquared.MarketRule SolanaSquared.PartitionMarket

set_option autoImplicit false

def ledgerRule (inst feed time : Nat) : Rule :=
  .path ⟨.ledger inst feed 4 [true], .whole ⟨0,64⟩, ⟨time,1,1⟩, .last⟩

theorem says_word {R : Seen} {inst feed time upper : Nat} {x : BitVec 64}
    (seen : R.view (.ledger inst feed 4 [true]) time = some (x.toNat + 2^64 * upper)) :
    (ledgerRule inst feed time).Says R x.toNat := by
  have hx : x.toNat < 2^64 := x.isLt
  have capx : cap x.toNat = x.toNat := by
    unfold cap most
    exact Nat.min_eq_left (by omega)
  have times : Window.times ⟨time,1,1⟩ = [time] := by
    simp [Window.times, List.range_succ]
  simp [ledgerRule, Rule.Says, Path.eval, Path.samples, times, seen, Read.of,
    Bits.of, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, capx, allOf, Stat.of]

def binaryMarket (inst feed time cut q opens deadline : Nat) (positive : 0 < q) : Market Nat :=
  ⟨2, q, positive, ranges q [cut], even q (by decide), ledgerRule inst feed time, id, opens, deadline⟩

/-- A timely observed word resolves the partition and fixes the payoff
of each leg. Equality with the cut pays the upper leg. -/
theorem resolves {R : Seen} {inst feed time cut q opens deadline now upper : Nat}
    {s : State Nat} {x : BitVec 64} (positive : 0 < q)
    (seen : R.view (.ledger inst feed 4 [true]) time = some (x.toNat + 2^64 * upper))
    (first : s.outcome = none) (opened : opens ≤ now) (timely : now < deadline) :
    let M := binaryMarket inst feed time cut q opens deadline positive
    let low := if x.toNat < cut then q else 0
    Step R M now s {s with outcome := some (.valid x.toNat)} ∧
    M.pays.pay (.valid x.toNat) 0 = low ∧ M.pays.pay (.valid x.toNat) 1 = q - low := by
  refine ⟨Step.resolve s x.toNat first opened timely (says_word seen), ?_⟩
  change (ranges q [cut]).pay x.toNat 0 = _ ∧ (ranges q [cut]).pay x.toNat 1 = _
  by_cases h : cut ≤ x.toNat
  · simp [ranges, categorical, List.countP_cons, h, Nat.not_lt.mpr h]
  · simp [ranges, categorical, List.countP_cons, h, Nat.lt_of_not_ge h]

#assert_std_axioms says_word resolves

end PanZk.Zkvm.GeneralVenueBook.PartitionFeed
