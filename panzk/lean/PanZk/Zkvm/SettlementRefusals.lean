-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ObliviousDirectoryAccount
import PanZk.Zkvm.PartitionHall
import PanZk.Zkvm.SovereignAgent

/-! # Changes to a settlement that its account rules reject -/

set_option autoImplicit false

namespace PanZk.Zkvm.ObliviousDirectoryAccount

/-- Dropping the queue head and pointing at an old receipt cannot stand in
for a disposition, even if that receipt matches every field of this request. -/
#tooth tooth_old_receipt_cannot_settle : ∀ (v : Verifier) (item : ForcedRegItem)
    (payload : List UInt8) (s t : DirState),
    t.spentNullifiers.length ≤ s.spentNullifiers.length → t.refusalReceipts.length ≤ s.refusalReceipts.length →
    ¬ ForcedDisposition v item payload s t := by
  rintro v item payload s t spent receipts ⟨_, _, registered | refused⟩
  · rw [registered.2.2, List.length_cons] at spent
    omega
  · obtain ⟨_, _, added⟩ := refused
    rw [added, List.length_cons] at receipts
    omega

#assert_std_axioms tooth_old_receipt_cannot_settle

end PanZk.Zkvm.ObliviousDirectoryAccount

namespace PanZk.Zkvm.SolanaSquared.Sovereign

/-- At the epoch cap itself, the purse passes the same check. -/
theorem AssetSafe.at_cap {M : Type} (T : Terms) (m : Mind M) (a : Asset) :
    AssetSafe T { mind := m, assetVaults := [⟨a, 0, T.epochCapAt a⟩] : Agent M } a := by
  constructor
  · simp [vaultGet]
  · intro c h
    cases h

/-- Spend one too many units in a single non-native purse. The native
invariant still holds, but the per-asset check rejects the new state. -/
#tooth tooth_one_over_asset_cap : ∀ {M : Type} (T : Terms) (m : Mind M) (a : Asset), a ≠ native →
    let s : Agent M := { mind := m, assetVaults := [⟨a, 0, T.epochCapAt a + 1⟩] }
    Good T s ∧ ¬ AssetsSafe T s := by
  intro M T m a ne s
  have g := Good.genesis T m
  refine ⟨⟨g.cap, g.dues, g.inbox, g.cut, g.made, g.apart⟩, ?_⟩
  intro safe
  have cap := (safe a ne).1
  simp [s, vaultGet] at cap
  omega

#assert_std_axioms AssetSafe.at_cap tooth_one_over_asset_cap

end PanZk.Zkvm.SolanaSquared.Sovereign

namespace PanZk.Zkvm.SolanaSquared.PartitionHall

/-- Removing any one occurrence of a deposit with a positive claim
while keeping its port untouched cannot be a reachable settlement. -/
#tooth tooth_entry_without_debit : ∀ {Ω : Type} {M : PartitionMarket.Market Ω}
    (B : PartitionMarket.Batches M) (R : MarketRule.Seen) (s t : State Ω)
    (l r : List BasketMarket.Entry) (e : BasketMarket.Entry) (a : Nat),
    Runs B R .empty s → s.hall.entries = l ++ e :: r → t.hall.entries = l ++ r →
    0 < e.claim B.book a → t.hall.port a = s.hall.port a → ¬ Runs B R .empty t := by
  intro Ω M B R s t l r e a start before after positive kept finish
  have old := (start.sound empty_sound).hall.covered a
  have new := (finish.sound empty_sound).hall.covered a
  rw [before, BasketMarket.claims_append, BasketMarket.claims] at old
  rw [after, BasketMarket.claims_append] at new
  omega

#assert_std_axioms tooth_entry_without_debit

end PanZk.Zkvm.SolanaSquared.PartitionHall

namespace PanZk.Zkvm.SolanaSquared.PartitionMarket

/-- In the intermediate state of the loan, once the lender is paid,
even a one-unit change in the borrower's remaining cover is refused. -/
#tooth tooth_loan_wrong_balance :
    let M := { loan with rule := .path { MarketRule.overPool .last with read := .whole ⟨32, 64⟩ } }
    ∀ left : Int, left ≠ 25 →
      ¬ Runs ⟨loanSeen⟩ M .empty ⟨[⟨1, 1⟩], 1, left, some (.valid 200)⟩ := by
  intro M left changed run
  have exactBalance := hoard_is_claims run (.valid 200) (Or.inr rfl)
  exact changed (exactBalance.trans (show (claims loan (.valid 200) [⟨1, 1⟩] : Int) = 25 by decide))

#assert_std_axioms tooth_loan_wrong_balance

end PanZk.Zkvm.SolanaSquared.PartitionMarket
