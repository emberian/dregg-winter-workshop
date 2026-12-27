-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PartitionHall
import PanZk.Zkvm.PartitionHallBook

/-! The mathematical certificate for a batch without disposal or conversion.
The row hypotheses are stated on decoded deposits, in lots. There is no
optimality hypothesis and the witness contains no proposed dual values. -/
namespace PanZk.Zkvm.GeneralVenueBook.Hall
open PanZk.Bushel.UnimodularClearing
open SolanaSquared

set_option autoImplicit false

structure FilledRow where
  d : BasketMarket.Deposit
  x : Nat

def orders (rs : List FilledRow) := rs.map (fun r => r.d.order.book)
def allocs (rs : List FilledRow) := rs.map FilledRow.x
def waiting (rs : List FilledRow) := rs.map (fun r => BasketMarket.Entry.waiting r.d)
def filled (p : Nat → Int) (rs : List FilledRow) :=
  rs.map (fun r => BasketMarket.Entry.filled r.d r.x p (fun _ => 0))

/-- A seller's x is the unsold quantity. The two inequalities are
therefore identical for bids and offers. -/
abbrev Demand (m : BasketMarket.Market) (b : Nat) (p : Nat → Int) (r : FilledRow) : Prop :=
  let o := r.d.order
  let y := basketPrice m.K p o.basket
  r.d.batch = b ∧ m.collateral o = some r.d.held ∧ o.basket.span m.K ≠ none ∧
    r.x ≤ o.lots ∧ ((o.limit : Int) ≤ y ∨ r.x = o.lots) ∧ (y ≤ o.limit ∨ r.x = 0)

/-- Optimal Walrasian fill quantity for order `o` at prices `p`, taking `min tie o.lots` at indifference. -/
def walrasianFill (m : BasketMarket.Market) (p : Nat → Int) (o : BasketMarket.Order) (tie : Nat) : Nat :=
  let y := basketPrice m.K p o.basket
  if y < o.limit then o.lots
  else if (o.limit : Int) < y then 0
  else min tie o.lots

/-- Any deposit backed by exact `Market.collateral` for a valid basket span, filled by
`walrasianFill`, satisfies the Walrasian demand condition `Demand`. -/
theorem demand_of_walrasian (m : BasketMarket.Market) (b : Nat) (p : Nat → Int)
    (o : BasketMarket.Order) (owner tie l r : Nat) (hspan : o.basket.span m.K = some (l, r)) :
    let held := if o.sell then m.run l r (m.lot * o.lots) else [(m.money, o.limit * o.lots)]
    Demand m b p ⟨⟨b, held, o, owner⟩, walrasianFill m p o tie⟩ := by
  dsimp only [Demand, walrasianFill, BasketMarket.Market.collateral]
  rw [hspan]
  refine ⟨rfl, rfl, by simp, ?_, ?_, ?_⟩
  · split
    · exact Nat.le_refl _
    · split
      · exact Nat.zero_le _
      · exact Nat.min_le_right _ _
  · split
    · exact .inr rfl
    · rename_i hlt
      exact .inl (by omega)
  · split
    · rename_i hlt
      exact .inl (by omega)
    · split
      · exact .inr rfl
      · rename_i hgt
        exact .inl (by omega)

theorem tight (o : BasketMarket.Order) (x : Nat) (y : Int)
    (bound : x ≤ o.lots) (lo : (o.limit : Int) ≤ y ∨ x = o.lots) (hi : y ≤ o.limit ∨ x = 0) :
    primalUtility o.book.tiers x - (x : Int) * y = indirectUtility o.book.tiers y := by
  simp only [BasketMarket.Order.book, primalUtility, indirectUtility, Nat.min_eq_left bound, Int.add_zero]
  rw [← Int.mul_sub]
  rcases lo with h | rfl
  · rw [Int.max_eq_left (by omega : (o.limit : Int) - y ≤ 0), Int.mul_zero]
    rcases hi with he | he
    · rw [show (o.limit : Int) - y = 0 by omega, Int.mul_zero]
    · simp [he]
  · rcases hi with h | h
    · rw [Int.max_eq_right (by omega : (0 : Int) ≤ o.limit - y)]
    · simp [h]

theorem scan_certificate {m : BasketMarket.Market} {b : Nat} {p : Nat → Int} {rs : List FilledRow}
    (rows : ∀ r ∈ rs, Demand m b p r) :
    BasketMarket.Fills m b p (waiting rs) (filled p rs) (orders rs) (allocs rs) (fun _ => 0) ∧
    OrdersCertOk m.K p (orders rs) (allocs rs) (dualsAt m.K p (orders rs)) := by
  induction rs with
  | nil => exact ⟨.nil, by trivial⟩
  | cons r rs ih =>
    obtain ⟨batch, escrow, span, bound, lo, hi⟩ := rows r (by simp)
    obtain ⟨f, cert⟩ := ih (fun t h => rows t (by simp [h]))
    constructor
    · refine BasketMarket.Fills.fill r.d r.x (fun _ => 0) batch escrow ?_ f
      intro k
      exact Int.mul_nonneg (Int.natCast_nonneg _) (BasketMarket.indicator_nonneg _ _ _)
    · simp only [orders,allocs,List.map_cons,dualsAt,OrdersCertOk]
      exact ⟨span, by simpa [BasketMarket.Order.book, UnimodularOrder.totalLots, tiersLots] using bound,
        trivial, tight _ _ _ bound lo hi, cert⟩

variable {Ω : Type} {M : PartitionMarket.Market Ω} {B : PartitionMarket.Batches M}
  {b now : Nat} {p : Nat → Int} {rs : List FilledRow}

/-- These are the price sum and equality of the physical columns checked
on clearing. Every dual witness is computed from the order and prices. -/
theorem valid (rows : ∀ r ∈ rs, Demand B.book b p r)
    (pos : ∀ k < B.book.K, 0 ≤ p k)
    (total : sumGoods B.book.K p = (B.book.lot : Int) * M.Q)
    (balance : ∀ k < B.book.K,
      aggAlloc B.book.K (orders rs) (allocs rs) k = aggSellSupply B.book.K (orders rs) k) :
    CertValid B.book.K (orders rs) (fun _ => 0) B.book.facility
      ⟨p,allocs rs,dualsAt B.book.K p (orders rs),0,fun _ => 0⟩ := by
  refine ⟨B.legs.symm ▸ M.has_a_leg, pos, by simp, ?_, (scan_certificate rows).2, ?_⟩
  · rw [B.venue]
    exact ⟨Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _),
      by simp, by simp, fun _ => Int.le_of_eq total, fun _ => Int.le_of_eq total.symm⟩
  · intro k hk
    simpa [effectiveSupply, ← balance k hk] using
      PartitionMarket.aggAlloc_nonneg B.book.K k (orders rs) (allocs rs)

theorem clear_step {s : PartitionHall.State Ω} {R : MarketRule.Seen}
    (entries : s.hall.entries = waiting rs) (open_ : s.outcome = none)
    (closed : B.book.closes b ≤ now) (timely : now < B.book.deadline b) (room : 0 < B.max)
    (rows : ∀ r ∈ rs, Demand B.book b p r)
    (pos : ∀ k < B.book.K, 0 ≤ p k)
    (total : sumGoods B.book.K p = (B.book.lot : Int) * M.Q)
    (balance : ∀ k < B.book.K,
      aggAlloc B.book.K (orders rs) (allocs rs) k = aggSellSupply B.book.K (orders rs) k) :
    PartitionHall.Step B R now s {s with hall := ⟨filled p rs, s.hall.port⟩} := by
  have fills := (scan_certificate rows).1
  rw [← entries] at fills
  have h := PartitionHall.Step.resolve (B := B) (R := R) s b _ _ _ _ closed timely open_ fills
    (valid rows pos total balance) (by simp) (by simp [room])
  simpa [BasketMarket.cross, BasketMarket.worth_zero] using h

#assert_std_axioms demand_of_walrasian tight scan_certificate valid clear_step
end PanZk.Zkvm.GeneralVenueBook.Hall
