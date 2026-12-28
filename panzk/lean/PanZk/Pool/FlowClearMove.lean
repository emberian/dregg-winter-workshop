-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.FlowReserve

/-!
# What a cleared batch of waiting orders moves, as the ledger computes it

For one shielded account off L1, a batch whose orders all wait (`FlowPaid::waiting_opened`) moves the account by the crossing with the
venue and the orders' fees, and changes the venue's reserve. That is `FlowBatch::moves` over `FlowPaid::moves_at`, `FlowCrossing::with_parts`,
`flow_cover_with_parts`, `FlowCrossing::settle` and `fission::Order::moves` (`panzk-ledger/src/solana_squared/shielded_amm.rs`,
`fission.rs`). `run` is that function, step by step, on the numbers the opened sum gives for the clearing: the grains its orders bought
and sold of each other, the buy lots that paid a fee, the ladder's top price, the reserve before, and what the venue paid.

* `run_none`, `run_buy`, `run_sell`: what an accepted run is, by case.
* `run_conserves`: the reserve and what the venue paid are what the orders are owed and the reserve after (`FlowReserve.settle_conserves`),
  and the reserve gives no more than `cover`.
* `run_moves_nothing`: an account is moved by nothing only by a batch whose orders have all their grains of each other and pay no fee. So a
  clearing whose crossing is not paid cannot publish `d0 = d1 = 0` (the fault of the insert book of 2026-12-27).
-/

namespace PanZk.Pool.FlowClearMove

open PanZk.Pool.FlowReserve (clearingFee cover cover_le_has)

set_option autoImplicit false

/-- `LIMIT` of `panzk-orders` (`1 << 62`): no amount that moves is this or more. -/
def limit : Nat := 2 ^ 62

/-- What the reserve adds at most (`flow_cover_with_parts` with the venue's hundredth): nothing for a unit worth nothing, else `cover` under
`drawCap`. -/
def coverOf (owed has num den : Nat) : Nat :=
  if num = 0 ∨ den = 0 then 0 else cover owed has ((clearingFee * den - 1) / num)

/-- The inputs: the clearing's price and size, the grains the orders bought and sold of each other (`OpenedFlow::bought`, `sold`), the buy lots
that paid a fee (`ZeroLeakOutcome::fee_lots`), the ladder's price at its last tick, the reserve, and what the venue paid (`FlowPaid::pool_paid`). -/
structure In where
  price : Nat
  size : Nat
  bought : Nat
  sold : Nat
  feeLots : Nat
  top : Nat
  reserve : Nat × Nat
  paid : Option Nat

/-- What the account moves, lamports and tokens, and the reserve after. -/
structure Out where
  d0 : Int
  d1 : Int
  reserve : Nat × Nat
  deriving DecidableEq

/-- **`FlowBatch::moves` off L1 for a batch whose orders all wait.** `none` where the ledger refuses the leg. -/
def run (i : In) : Option Out :=
  let into := i.bought - i.sold
  let out := i.sold - i.bought
  let fee := i.feeLots * clearingFee
  let lends := if fee < clearingFee then (0, 0) else i.reserve
  let n := into + out
  if into < 2 ^ 64 ∧ out < 2 ^ 64 ∧ fee < limit ∧ 0 < i.price ∧ 0 < i.size ∧ n * i.price < limit ∧ n * i.size < limit then
    if n = 0 then
      if i.paid = none then some ⟨-(fee : Int), 0, i.reserve⟩ else none
    else
      match i.paid with
      | none => none
      | some p =>
        if out < into then
          -- The orders bought more than they sold each other: the account gives the venue lamports and is paid tokens.
          let owed := n * i.size
          let amount := n * i.price
          let cv := coverOf owed lends.2 (max i.top i.price) i.size
          if owed - cv ≤ p ∧ p < limit ∧ i.reserve.2 + p - owed < 2 ^ 64 ∧ owed ≤ i.reserve.2 + p ∧ amount + fee < limit then
            some ⟨-(amount : Int) - fee, p, (i.reserve.1, i.reserve.2 + p - owed)⟩
          else none
        else
          -- They sold more than they bought: the account gives tokens and is paid lamports.
          let owed := n * i.price
          let amount := n * i.size
          let cv := coverOf owed lends.1 1 1
          if owed - cv ≤ p ∧ p < limit ∧ i.reserve.1 + p - owed < 2 ^ 64 ∧ owed ≤ i.reserve.1 + p then
            some ⟨(p : Int) - fee, -(amount : Int), (i.reserve.1 + p - owed, i.reserve.2)⟩
          else none
  else none

private theorem accepts {α : Type} {p : Prop} [Decidable p] {x : Option α} {y : α}
    (h : (if p then x else none) = some y) : p ∧ x = some y := by
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

variable {i : In} {o : Out}

theorem run_bounds (h : run i = some o) :
    i.bought - i.sold < 2 ^ 64 ∧ i.sold - i.bought < 2 ^ 64 ∧ i.feeLots * clearingFee < limit ∧ 0 < i.price ∧ 0 < i.size ∧
      (i.bought - i.sold + (i.sold - i.bought)) * i.price < limit ∧ (i.bought - i.sold + (i.sold - i.bought)) * i.size < limit := by
  exact (accepts h).1

/-- No crossing: the orders have all their grains of each other; the account pays the fees and the reserve stays. -/
theorem run_none (h : run i = some o) (eq : i.bought = i.sold) :
    i.paid = none ∧ o = ⟨-((i.feeLots * clearingFee : Nat) : Int), 0, i.reserve⟩ := by
  have b := run_bounds h
  unfold run at h
  rw [if_pos b] at h
  have z : i.bought - i.sold + (i.sold - i.bought) = 0 := by omega
  simp only [z, if_true] at h
  split at h
  · exact ⟨by assumption, (Option.some.inj h).symm⟩
  · cases h

/-- **The orders bought `n` grains more than they sold each other.** -/
theorem run_buy (h : run i = some o) (lt : i.sold < i.bought) :
    ∃ p, i.paid = some p ∧
      let n := i.bought - i.sold
      let fee := i.feeLots * clearingFee
      let has := if fee < clearingFee then 0 else i.reserve.2
      n * i.size - coverOf (n * i.size) has (max i.top i.price) i.size ≤ p ∧ p < limit ∧ n * i.price + fee < limit ∧
      n * i.size ≤ i.reserve.2 + p ∧
      o = ⟨-((n * i.price : Nat) : Int) - fee, p, (i.reserve.1, i.reserve.2 + p - n * i.size)⟩ := by
  have b := run_bounds h
  unfold run at h
  rw [if_pos b] at h
  have z : ¬ (i.bought - i.sold + (i.sold - i.bought) = 0) := by omega
  have so : i.sold - i.bought = 0 := by omega
  rw [if_neg z] at h
  split at h
  · cases h
  · rename_i p hp
    refine ⟨p, hp, ?_⟩
    rw [if_pos (show i.sold - i.bought < i.bought - i.sold by omega)] at h
    simp only [so, Nat.add_zero] at h
    obtain ⟨c, h⟩ := accepts h
    · obtain ⟨c1, c2, _, c4, c5⟩ := c
      refine ⟨?_, c2, c5, c4, (Option.some.inj h).symm⟩
      have e : (if i.feeLots * clearingFee < clearingFee then ((0 : Nat), (0 : Nat)) else i.reserve).2 =
          (if i.feeLots * clearingFee < clearingFee then 0 else i.reserve.2) := by split <;> rfl
      rw [e] at c1
      exact c1

/-- **The orders sold `n` grains more than they bought of each other.** -/
theorem run_sell (h : run i = some o) (lt : i.bought < i.sold) :
    ∃ p, i.paid = some p ∧
      let n := i.sold - i.bought
      let fee := i.feeLots * clearingFee
      let has := if fee < clearingFee then 0 else i.reserve.1
      n * i.price - coverOf (n * i.price) has 1 1 ≤ p ∧ p < limit ∧ n * i.price ≤ i.reserve.1 + p ∧
      o = ⟨(p : Int) - fee, -((n * i.size : Nat) : Int), (i.reserve.1 + p - n * i.price, i.reserve.2)⟩ := by
  have b := run_bounds h
  unfold run at h
  rw [if_pos b] at h
  have z : ¬ (i.bought - i.sold + (i.sold - i.bought) = 0) := by omega
  have bo : i.bought - i.sold = 0 := by omega
  rw [if_neg z] at h
  split at h
  · cases h
  · rename_i p hp
    refine ⟨p, hp, ?_⟩
    rw [if_neg (show ¬ (i.sold - i.bought < i.bought - i.sold) by omega)] at h
    simp only [bo, Nat.zero_add] at h
    obtain ⟨c, h⟩ := accepts h
    · obtain ⟨c1, c2, _, c4⟩ := c
      refine ⟨?_, c2, c4, (Option.some.inj h).symm⟩
      have e : (if i.feeLots * clearingFee < clearingFee then ((0 : Nat), (0 : Nat)) else i.reserve).1 =
          (if i.feeLots * clearingFee < clearingFee then 0 else i.reserve.1) := by split <;> rfl
      rw [e] at c1
      exact c1

theorem coverOf_le (owed has num den : Nat) : coverOf owed has num den ≤ has := by
  unfold coverOf; split
  · omega
  · exact cover_le_has _ _ _

theorem coverOf_hundredth (owed has num den : Nat) : coverOf owed has num den * 100 ≤ owed := by
  unfold coverOf cover FlowReserve.reserveParts FlowReserve.parts; split <;> omega

/-- **Nothing is made.** What the venue paid and the reserve before are what the orders are owed at the batch's price and the reserve after,
in the asset the venue paid; the other part of the reserve stays. The reserve gives at most a hundredth of what is owed, and only to orders
that paid a fee. -/
theorem run_conserves (h : run i = some o) :
    (i.bought = i.sold ∧ o.reserve = i.reserve) ∨
    (∃ p, i.paid = some p ∧ i.sold < i.bought ∧ o.reserve.1 = i.reserve.1 ∧ i.reserve.2 + p = (i.bought - i.sold) * i.size + o.reserve.2 ∧
      (i.reserve.2 - o.reserve.2) * 100 ≤ (i.bought - i.sold) * i.size ∧ (i.feeLots = 0 → i.reserve.2 ≤ o.reserve.2)) ∨
    (∃ p, i.paid = some p ∧ i.bought < i.sold ∧ o.reserve.2 = i.reserve.2 ∧ i.reserve.1 + p = (i.sold - i.bought) * i.price + o.reserve.1 ∧
      (i.reserve.1 - o.reserve.1) * 100 ≤ (i.sold - i.bought) * i.price ∧ (i.feeLots = 0 → i.reserve.1 ≤ o.reserve.1)) := by
  rcases Nat.lt_trichotomy i.sold i.bought with lt | eq | gt
  · obtain ⟨p, hp, c1, _, _, c4, rfl⟩ := run_buy h lt
    refine .inr (.inl ⟨p, hp, lt, rfl, by dsimp only; omega, ?_, fun z => ?_⟩)
    · have := coverOf_hundredth ((i.bought - i.sold) * i.size)
        (if i.feeLots * clearingFee < clearingFee then 0 else i.reserve.2) (max i.top i.price) i.size
      dsimp only; omega
    · have c : coverOf ((i.bought - i.sold) * i.size) 0 (max i.top i.price) i.size = 0 :=
        Nat.le_zero.mp (coverOf_le _ _ _ _)
      simp only [z, Nat.zero_mul, show (0 : Nat) < clearingFee from by decide, if_true, c, Nat.sub_zero] at c1
      dsimp only; omega
  · exact .inl ⟨eq.symm, (run_none h eq.symm).2 ▸ rfl⟩
  · obtain ⟨p, hp, c1, _, c3, rfl⟩ := run_sell h gt
    refine .inr (.inr ⟨p, hp, gt, rfl, by dsimp only; omega, ?_, fun z => ?_⟩)
    · have := coverOf_hundredth ((i.sold - i.bought) * i.price)
        (if i.feeLots * clearingFee < clearingFee then 0 else i.reserve.1) 1 1
      dsimp only; omega
    · have c : coverOf ((i.sold - i.bought) * i.price) 0 1 1 = 0 := Nat.le_zero.mp (coverOf_le _ _ _ _)
      simp only [z, Nat.zero_mul, show (0 : Nat) < clearingFee from by decide, if_true, c, Nat.sub_zero] at c1
      dsimp only; omega

/-- **An account is moved by nothing only when nothing crosses and no fee is paid.** -/
theorem run_moves_nothing (h : run i = some o) (z : o.d0 = 0 ∧ o.d1 = 0) : i.bought = i.sold ∧ i.feeLots = 0 := by
  have b := run_bounds h
  rcases Nat.lt_trichotomy i.sold i.bought with lt | eq | gt
  · obtain ⟨p, _, c1, _, _, _, rfl⟩ := run_buy h lt
    have : 0 < (i.bought - i.sold) * i.size := Nat.mul_pos (by omega) b.2.2.2.2.1
    have hc := coverOf_hundredth ((i.bought - i.sold) * i.size)
      (if i.feeLots * clearingFee < clearingFee then 0 else i.reserve.2) (max i.top i.price) i.size
    have p0 : p = 0 := by simpa using z.2
    omega
  · obtain ⟨_, rfl⟩ := run_none h eq.symm
    refine ⟨eq.symm, ?_⟩
    have : ((i.feeLots * clearingFee : Nat) : Int) = 0 := by simpa using z.1
    have : i.feeLots * clearingFee = 0 := by exact_mod_cast this
    unfold clearingFee at this; omega
  · obtain ⟨_, _, _, _, _, rfl⟩ := run_sell h gt
    have : 0 < (i.sold - i.bought) * i.size := Nat.mul_pos (by omega) b.2.2.2.2.1
    have : ((i.sold - i.bought) * i.size : Nat) = 0 := by dsimp at z; omega
    omega

/-- Debit exactly the fee and the net purchase. The reserve is an obligation of the port,
so its change is included on the same side as the change in entitlements. -/
theorem port (h : run i = some o) :
    o.d0 + (i.reserve.1 : Int) + ↑(i.bought * i.price) + ↑(i.feeLots * clearingFee) =
      (o.reserve.1 : Int) + ↑(i.sold * i.price) ∧
    o.d1 + (i.reserve.2 : Int) + ↑(i.sold * i.size) =
      (o.reserve.2 : Int) + ↑(i.bought * i.size) := by
  rcases Nat.lt_trichotomy i.sold i.bought with lt | eq | gt
  · obtain ⟨p, _, _, _, _, le, rfl⟩ := run_buy h lt
    have e : i.bought = i.sold + (i.bought - i.sold) := by omega
    have a := congrArg (· * i.price) e
    have b := congrArg (· * i.size) e
    simp only [Nat.add_mul] at a b
    dsimp only
    omega
  · obtain ⟨_, rfl⟩ := run_none h eq.symm
    rw [eq]
    dsimp only
    omega
  · obtain ⟨p, _, _, _, le, rfl⟩ := run_sell h gt
    have e : i.sold = i.bought + (i.sold - i.bought) := by omega
    have a := congrArg (· * i.price) e
    have b := congrArg (· * i.size) e
    simp only [Nat.add_mul] at a b
    dsimp only
    omega

/-- A one-unit reserve draw is possible at the cap. Underpaying by one more,
omitting the crossing or drawing without a fee fails. -/
#tooth crossing_controls :
    let i : In := ⟨20, 100, 3, 2, 1, 147, (7, 9), some 99⟩
    run i = some ⟨-5020, 99, (7, 8)⟩ ∧ run { i with paid := some 98 } = none ∧
    run { i with paid := none } = none ∧ run { i with feeLots := 0 } = none ∧
    run { i with sold := 3 } = none ∧ run { i with sold := 3, paid := none } = some ⟨-5000, 0, (7, 9)⟩ ∧
    run { i with sold := 4, feeLots := 0, paid := some 21 } = some ⟨21, -100, (8, 9)⟩ := by
  decide

#assert_std_axioms port crossing_controls run_none run_buy run_sell run_conserves run_moves_nothing

end PanZk.Pool.FlowClearMove
