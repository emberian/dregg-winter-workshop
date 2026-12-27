-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.FlowReserve
import PanZk.Pool.FlowSelfSettle

/-! # The reserve counter at the word boundary

`FlowCrossing::settle` in `shielded_amm.rs` first checks the ask. It adds
only the surplus or subtracts only the shortfall in the paid asset. The
mathematical balance may require a carry even when the result fits.
-/

namespace PanZk.Pool.FlowReserve

open PanZk.Pool.FlowSelfSettle (Hybrid clearing_invariant)
open PanZk.Pool.FlowKeeperSettle (Clear boughtOf soldOf)

set_option autoImplicit false

/-- Checked operations on the natural values of the counter and payment.
The ask is the one made against this reserve, which gives at most `cap`. -/
def settleWord (owed has paid cap : Nat) : Option Nat :=
  if paid < asked owed has cap then none
  else if owed ≤ paid then
    if has + (paid - owed) < 2 ^ 64 then some (has + (paid - owed)) else none
  else if owed - paid ≤ has then some (has - (owed - paid)) else none

/-- The intermediate sum need not fit. Once the ask has been met the
subtraction cannot underflow, even when the reserve is entirely spent. -/
theorem settleWord_iff {owed has paid cap after : Nat} (fits : has < 2 ^ 64) :
    settleWord owed has paid cap = some after ↔ settle owed has paid cap = some after ∧ after < 2 ^ 64 := by
  have budget := cover_le_has owed has cap
  unfold settleWord settle asked
  by_cases short : paid < owed - cover owed has cap
  · rw [ite_eq_left short, ite_eq_right (by omega : ¬ owed - cover owed has cap ≤ paid)]
    simp
  rw [ite_eq_right short, ite_eq_left (by omega : owed - cover owed has cap ≤ paid)]
  by_cases surplus : owed ≤ paid
  · rw [ite_eq_left surplus, show has + paid - owed = has + (paid - owed) by omega]
    constructor
    · intro h
      split at h
      · cases h
        exact ⟨rfl, by assumption⟩
      · cases h
    · rintro ⟨h, small⟩
      cases h
      rw [ite_eq_left small]
  · rw [ite_eq_right surplus, ite_eq_left (by omega : owed - paid ≤ has),
        show has + paid - owed = has - (owed - paid) by omega]
    refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
    cases h
    exact Nat.lt_of_le_of_lt (Nat.sub_le ..) fits

theorem settleWord_conserves {owed has paid cap after : Nat} (fits : has < 2 ^ 64)
    (ok : settleWord owed has paid cap = some after) :
    has + paid = owed + after ∧ (has - after) * parts ≤ owed * reserveParts ∧ has - after ≤ cap ∧ after < 2 ^ 64 := by
  obtain ⟨done, small⟩ := (settleWord_iff fits).mp ok
  have le := settle_gives_le done
  have most : cover owed has cap ≤ cap := by unfold cover; omega
  exact ⟨settle_conserves done, Nat.le_trans (Nat.mul_le_mul_right parts
    (show has - after ≤ cover owed has cap by omega)) (cover_bound owed has cap), by omega, small⟩

/-! ## The fee check on a reserve-bearing crossing

`OpenedFlow::lends` quotes against zero below one lot's fee. The
settlement still uses the actual reserve, so even a batch with no buyers
can credit a surplus. Set the cover cap to zero to implement exactly
that ask without changing the balance used by `settleWord`. -/

def lendingCap (fee cap : Nat) : Nat := if fee < clearingFee then 0 else cap

theorem asked_lendingCap (fee owed has cap : Nat) :
    asked owed has (lendingCap fee cap) =
      asked owed (if fee < clearingFee then 0 else has) cap := by
  by_cases low : fee < clearingFee
  · simp [asked, cover, lendingCap, low]
  · simp [lendingCap, low]

/-- The bound on the actual debit implies the fee condition even when
the venue pays more than the quote. -/
theorem fundedDraw_of_settleWord {fee owed has paid cap after : Nat} (fits : has < 2 ^ 64)
    (ok : settleWord owed has paid (lendingCap fee cap) = some after) :
    fundedDraw fee has after := by
  by_cases low : fee < clearingFee
  · have bound := (settleWord_conserves fits ok).2.2.1
    rw [lendingCap, ite_eq_left low] at bound
    exact Or.inl (by omega)
  · exact Or.inr (Nat.le_of_not_gt low)

/-- A batch cannot recover its fees from the reserve. Both the fee
condition and the settlement premise now follow from the word check. -/
theorem no_harvest_of_settleWord {l : List FlowKeeperSettle.Order}
    (ht : ∀ o ∈ l, o.tick.toNat < 128) {owed has paid after num den : Nat}
    (hd : 0 < den) (fits : has < 2 ^ 64)
    (ok : settleWord owed has paid (lendingCap (charge l) (drawCap num den)) = some after)
    (draw : after < has) :
    (has - after) * num < (l.map feeOf).sum * den ∧
      (has - after) * num < clearingFee * den := by
  have funded := fundedDraw_of_settleWord fits ok
  have fee : clearingFee ≤ charge l := Or.resolve_left funded (Nat.not_le.mpr draw)
  rw [lendingCap, ite_eq_right (Nat.not_lt.mpr fee)] at ok
  exact no_harvest ht hd ((settleWord_iff fits).mp ok).1 funded draw

#tooth tooth_lending_threshold :
    settleWord 100 9 99 (lendingCap 4999 (drawCap 1 1)) = none ∧
    settleWord 100 9 99 (lendingCap 5000 (drawCap 1 1)) = some 8 ∧
    settleWord 100 9 101 (lendingCap 0 (drawCap 1 1)) = some 10 := by decide

#assert_std_axioms asked_lendingCap fundedDraw_of_settleWord no_harvest_of_settleWord tooth_lending_threshold

/-- The net direction selects the reserve to update. As in flow_ask,
the difference must fit a word and both amounts must be below LIMIT.
An internally matched batch has no venue payment. What a reserve gives is worth
less than one lot's fee: lamports by themselves, tokens at `top`, the ladder's
highest price, or at the batch's own if that is higher. -/
def settleNet (demand supply price size top : Nat) (res : Nat × Nat)
    (payment : Option Nat) : Option (Nat × Nat) :=
  let n := (demand - supply) + (supply - demand)
  if n < 2 ^ 64 ∧ n * price < 2 ^ 62 ∧ n * size < 2 ^ 62 then
    if demand = supply then if payment.isNone then some res else none
    else payment.bind fun paid =>
      if supply < demand then (settleWord (n * size) res.2 paid (drawCap (max top price) size)).map (res.1, ·)
      else (settleWord (n * price) res.1 paid (drawCap 1 1)).map (·, res.2)
  else none

/-- A successful crossing keeps both counters in range. In the paid
asset the reserve has exactly the shortfall or surplus, it gives no more
than its cap, and the other asset is untouched. The quote and the debit use the same reserve. -/
theorem settleNet_counters {d s price size top : Nat} {res out : Nat × Nat} {payment : Option Nat}
    (money : res.1 < 2 ^ 64) (goods : res.2 < 2 ^ 64)
    (ok : settleNet d s price size top res payment = some out) :
    out.1 < 2 ^ 64 ∧ out.2 < 2 ^ 64 ∧
    ((d = s ∧ payment = none ∧ out = res) ∨
      ∃ paid, payment = some paid ∧
        ((s < d ∧ out.1 = res.1 ∧ res.2 + paid = (d - s) * size + out.2 ∧
            (res.2 - out.2) * parts ≤ (d - s) * size * reserveParts ∧ res.2 - out.2 ≤ drawCap (max top price) size) ∨
         (d < s ∧ out.2 = res.2 ∧ res.1 + paid = (s - d) * price + out.1 ∧
            (res.1 - out.1) * parts ≤ (s - d) * price * reserveParts ∧ res.1 - out.1 ≤ drawCap 1 1))) := by
  dsimp only [settleNet] at ok
  split at ok
  · by_cases same : d = s
    · rw [ite_eq_left same] at ok
      cases payment with
      | none =>
        have e : res = out := Option.some.inj ok
        subst out
        exact ⟨money, goods, .inl ⟨same, rfl, rfl⟩⟩
      | some p => cases ok
    rw [ite_eq_right same] at ok
    cases payment with
    | none => cases ok
    | some paid =>
      dsimp only [Option.bind] at ok
      by_cases buy : s < d
      · rw [ite_eq_left buy, Nat.sub_eq_zero_of_le (Nat.le_of_lt buy), Nat.add_zero] at ok
        obtain ⟨z, done, rfl⟩ := Option.map_eq_some_iff.mp ok
        obtain ⟨eq, bound, capped, small⟩ := settleWord_conserves goods done
        exact ⟨money, small, .inr ⟨paid, rfl, .inl ⟨buy, rfl, eq, bound, capped⟩⟩⟩
      · rw [ite_eq_right buy, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt buy), Nat.zero_add] at ok
        obtain ⟨z, done, rfl⟩ := Option.map_eq_some_iff.mp ok
        obtain ⟨eq, bound, capped, small⟩ := settleWord_conserves money done
        exact ⟨small, goods, .inr ⟨paid, rfl, .inr ⟨by omega, rfl, eq, bound, capped⟩⟩⟩
  · cases ok

def settleHybrid (b : Hybrid) (c : Clear) (t : Fin 128) (top : Nat) (res : Nat × Nat)
    (payment : Option Nat) : Option (Nat × Nat) :=
  settleNet (boughtOf b.sums t c.kBuy.toNat) (soldOf b.sums t c.kSell.toNat)
    c.price.toNat c.size.toNat top res payment

/-- The same orders assigned to different keepers and owners give the
same quantity to cross. At fixed price and payment even the overflow
decision is independent of who settles. -/
theorem settleHybrid_perm {b b' : Hybrid} (same : b.orders.Perm b'.orders)
    (c : Clear) (t : Fin 128) (top : Nat) (res : Nat × Nat) (payment : Option Nat) :
    settleHybrid b c t top res payment = settleHybrid b' c t top res payment := by
  unfold settleHybrid
  rw [clearing_invariant same]

/-- A full reserve can take an exact payment. One more unit really
overflows. The last unit of cover can be drawn but no more. -/
#tooth tooth_reserve_carry :
    let full := 2 ^ 64 - 1
    2 ^ 64 ≤ full + 100 ∧ settleWord 100 full 100 (drawCap 1 1) = some full ∧
    settleWord 100 full 101 (drawCap 1 1) = none ∧ settleWord 100 1 99 (drawCap 1 1) = some 0 ∧
    settleWord 100 1 98 (drawCap 1 1) = none := by decide

#tooth tooth_crossing_direction :
    settleNet 3 2 100 200 100 (7, 9) (some 198) = some (7, 7) ∧
    settleNet 2 3 100 200 100 (7, 9) (some 99) = some (6, 9) ∧
    settleNet 3 3 100 200 100 (7, 9) none = some (7, 9) ∧
    settleNet 3 3 100 200 100 (7, 9) (some 1) = none ∧
    settleNet 3 1 (2 ^ 61) 100 100 (7, 9) (some 200) = none := by decide

/-- One grain of 200 tokens is owed and the pool pays 199. At a top price of a
million lamports the missing token is worth 5,000, one lot's fee, and is not given.
One lamport under that it is. -/
#tooth tooth_cap_at_the_top :
    settleNet 1 0 100 200 1000000 (7, 9) (some 199) = none ∧
    settleNet 1 0 100 200 999999 (7, 9) (some 199) = some (7, 8) := by decide

#assert_std_axioms cover_bound asked_pos settle_conserves settle_gives_le
  bought_crossing_conserves sold_crossing_conserves best_le best_first
  settleWord_iff settleWord_conserves settleNet_counters settleHybrid_perm tooth_reserve_carry tooth_crossing_direction tooth_cap_at_the_top

end PanZk.Pool.FlowReserve
