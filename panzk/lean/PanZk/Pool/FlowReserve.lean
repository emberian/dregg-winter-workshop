-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.FlowKeeperSettle

/-!
# The reserve of a flow curve's venue, and the grains that cross

The orders of a batch trade with each other at one price. The grains that they do not have of each other (fewer than one for each lot at the
clearing tick, `FlowKeeperSettle`) cross with a venue outside of them: the account of the notes gives the venue what the grains cost at the
batch's price and is paid for it, or the other way round. The orders' notes hold the grains **at the batch's price**, whatever the venue paid.

A pool that takes a fee pays nobody the price it stands at, so a batch whose price is within the pool's fee of the pool's own was paid by
nobody, and its orders were opened for nothing. What the venue pays *beyond* the batch's price was in the account and nobody's. Here both
are one counter, the venue's **reserve**: it has what a crossing was paid beyond what the orders are owed, and it gives what is missing,
up to a hundredth of what they are owed and never more than it has. The draw must also be worth strictly less at the clearing
price, and even at the top tick, than the fee for a single buy lot. The fee is set aside in the third output of the spend, outside the escrow. It therefore
does not change either settlement circuit, including what an unfilled order gets back of its escrow.

* `settle_conserves`: the reserve and what the venue paid are what the orders are owed and the reserve after, to the unit.
* `settle_gives_le`, `cover_bound`: the reserve loses at most `cover`, which is no more than a hundredth of what is owed.
* `settle_empty`: with an empty reserve the rule is the one before it: the venue pays the batch's price, or nobody is paid.
* `asked_pos`: the venue is always asked for something.
* `bought_crossing_conserves`, `sold_crossing_conserves`: a batch of funded orders with its crossing makes no money and no goods. The
  notes, what the venue was given and the reserve after are the escrows, the reserve before and what the venue paid.
* `best_le`, `best_first`: of the clearings that the sums make, the one that is paid is a function of them: the one of which the reserve
  gives least, and the first of those. Whoever makes a batch chooses nothing.

Rust: `panzk_zkvm::solana_squared::shielded_amm::{flow_cover, FlowCrossing, flow_route}`, `View::reserve`.
-/

namespace PanZk.Pool.FlowReserve

open PanZk.Pool.SwapClear (Word)
open PanZk.Pool.FlowCurve (sumSchedules buyDemandByTick)
open PanZk.Pool.FlowKeeperSettle

set_option autoImplicit false

/-- Lamports set aside in each submitted buy lot on the reserve-bearing path. -/
def clearingFee : Nat := 5000

def feeOf (o : Order) : Nat := (if o.sell then 0 else o.qty.toNat) * clearingFee

/-- The amount to move from the notes' port into the ledger's fees. -/
def charge (l : List Order) : Nat := buyDemandByTick (sumSchedules (l.map Order.schedule)) 0 * clearingFee

/-- The opened aggregate names the exact sum of the private fee outputs, including partially filled orders. -/
theorem charge_eq {l : List Order} (ht : ∀ o ∈ l, o.tick.toNat < 128) :
    charge l = (l.map feeOf).sum := by
  unfold charge
  rw [(FlowCurve.prefix_sum_excess_demand_exact_and_monotone _).1 0]
  simp only [FlowCurve.sumCurveAt, List.map_map]
  induction l with
  | nil => simp
  | cons o l ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, Nat.add_mul]
    rw [Order.demand (ht o List.mem_cons_self), ih (fun a ha => ht a (List.mem_cons_of_mem _ ha))]
    simp [feeOf]

/-- The original escrows plus the ledger charge are exactly the funded inputs net of change. -/
theorem charge_conserves {l : List Order} (ht : ∀ o ∈ l, o.tick.toNat < 128) :
    (l.map moneyIn).sum + charge l = (l.map fun o => moneyIn o + feeOf o).sum := by
  rw [charge_eq ht]
  clear ht
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega

/-! ## What the reserve adds -/

/-- Rates are parts of this many. -/
def parts : Nat := 10000

/-- Of `parts` parts of what a crossing owes the orders, those that the reserve adds at most. -/
def reserveParts : Nat := 100

/-- What a reserve that has `has` adds at most to a crossing that owes the orders `owed`: a hundredth of it, rounded down, no more than it
has, and not all of it. -/
def cover (owed has cap : Nat) : Nat := min (min (min (owed * reserveParts / parts) has) (owed - 1)) cap

theorem cover_le_has (owed has cap : Nat) : cover owed has cap ≤ has := by
  unfold cover; omega

theorem cover_lt_owed {owed : Nat} (has cap : Nat) (h : 0 < owed) : cover owed has cap < owed := by
  unfold cover; omega

/-- No more than a hundredth. -/
theorem cover_bound (owed has cap : Nat) : cover owed has cap * parts ≤ owed * reserveParts := by
  have h : cover owed has cap ≤ owed * reserveParts / parts := by unfold cover; omega
  have d := Nat.div_mul_le_self (owed * reserveParts) parts
  have m := Nat.mul_le_mul_right parts h
  omega

/-- What the venue is asked for at least: what the orders are owed, less what the reserve adds. -/
def asked (owed has cap : Nat) : Nat := owed - cover owed has cap

/-- The venue is asked for something. -/
theorem asked_pos {owed : Nat} (has cap : Nat) (h : 0 < owed) : 0 < asked owed has cap := by
  have := cover_lt_owed has cap h
  unfold asked; omega

/-- **The rule.** The reserve after the venue paid `paid` for a crossing that owes the orders `owed`. `none`: the venue paid less than it was
asked, and nobody is paid. -/
def settle (owed has paid cap : Nat) : Option Nat := if asked owed has cap ≤ paid then some (has + paid - owed) else none

theorem settle_some {owed has paid cap : Nat} (h : asked owed has cap ≤ paid) : settle owed has paid cap = some (has + paid - owed) := by
  unfold settle; exact ite_eq_left h

theorem settle_none {owed has paid cap : Nat} (h : paid < asked owed has cap) : settle owed has paid cap = none := by
  unfold settle; exact ite_eq_right (by omega)

/-- What a settled crossing was paid, and what the reserve is after. -/
theorem settle_spec {owed has paid after cap : Nat} (h : settle owed has paid cap = some after) :
    asked owed has cap ≤ paid ∧ after = has + paid - owed := by
  unfold settle at h
  split at h
  · exact ⟨by assumption, (Option.some.inj h).symm⟩
  · cases h

/-- **Nothing is made and nothing is lost**: the reserve and what the venue paid are what the orders are owed and the reserve after. So the
notes that hold `owed` are backed, whatever the venue paid. -/
theorem settle_conserves {owed has paid after cap : Nat} (h : settle owed has paid cap = some after) : has + paid = owed + after := by
  obtain ⟨a, e⟩ := settle_spec h
  have := cover_le_has owed has cap
  unfold asked at a
  omega

/-- The reserve gives no more than `cover`. -/
theorem settle_gives_le {owed has paid after cap : Nat} (h : settle owed has paid cap = some after) : has ≤ after + cover owed has cap := by
  obtain ⟨a, e⟩ := settle_spec h
  have := cover_le_has owed has cap
  unfold asked at a
  omega

/-- A venue that pays the batch's price or better takes nothing of the reserve: all it paid beyond is the reserve's. -/
theorem settle_surplus {owed has paid after cap : Nat} (h : settle owed has paid cap = some after) (full : owed ≤ paid) : after = has + (paid - owed) := by
  obtain ⟨_, e⟩ := settle_spec h
  omega

/-- **An empty reserve is the rule before it**: the venue pays the batch's price, or nobody is paid. -/
theorem settle_empty (owed paid cap : Nat) : settle owed 0 paid cap = if owed ≤ paid then some (paid - owed) else none := by
  have c : cover owed 0 cap = 0 := Nat.le_zero.mp (cover_le_has owed 0 cap)
  unfold settle asked
  rw [c]
  simp

/-- A unit of the payout asset is worth num/den lamports. Use 1/1 for lamports and the ladder's
highest price divided by the grain size for tokens. Subtract one before dividing to exclude equality. -/
def drawCap (num den : Nat) : Nat := (clearingFee * den - 1) / num

/-- The port does not release anything from the reserve without at least one fee.
In particular this also covers a no-trade clearing that refunds an all-sell batch. -/
def fundedDraw (fee has after : Nat) : Prop := has ≤ after ∨ clearingFee ≤ fee

theorem zero_charge_no_draw {has after : Nat} (h : fundedDraw 0 has after) : has ≤ after := by
  unfold fundedDraw clearingFee at h
  omega

/-- Even a trader owning *every* order cannot recoup the fee from the reserve, at any order size.
The inequality is in integer cross products, with no rounding of the value of the draw. -/
theorem no_harvest {l : List Order} (ht : ∀ o ∈ l, o.tick.toNat < 128)
    {owed has paid after num den : Nat} (hd : 0 < den)
    (hs : settle owed has paid (drawCap num den) = some after)
    (funded : fundedDraw (charge l) has after) (draw : after < has) :
    (has - after) * num < (l.map feeOf).sum * den ∧ (has - after) * num < clearingFee * den := by
  have one := Or.resolve_left funded (Nat.not_le.mpr draw)
  rw [charge_eq ht] at one
  have bound := settle_gives_le hs
  have loss : has - after ≤ drawCap num den := by unfold cover at bound; omega
  have h := Nat.le_trans (Nat.mul_le_mul_right num loss) (Nat.div_mul_le_self (clearingFee * den - 1) num)
  have strict : (has - after) * num < clearingFee * den := by unfold clearingFee at *; omega
  exact ⟨Nat.lt_of_lt_of_le strict (Nat.mul_le_mul_right den one), strict⟩

/-- Token support is priced at the ladder's last tick, independently of the tick that the
orders select. It is worth less than a single lot fee at *every* tick of this ladder. -/
theorem no_harvest_at_any_tick {l : List Order} (ht : ∀ o ∈ l, o.tick.toNat < 128)
    {owed has paid after base step size : Nat} (size_pos : 0 < size) (tick : Fin 128)
    (hs : settle owed has paid (drawCap (base + step * 127) size) = some after)
    (funded : fundedDraw (charge l) has after) (draw : after < has) :
    (has - after) * (base + step * tick.val) < clearingFee * size := by
  have top := (no_harvest ht size_pos hs funded draw).2
  have le := Nat.add_le_add_left (Nat.mul_le_mul_left step (show tick.val ≤ 127 by omega)) base
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ le) top

/-- Moving the private fee outputs out of the port and into ledger fees is neutral
in lamports. The pool or venue legs have already been included in `beforeFee`. -/
theorem port_and_fees {l : List Order} (ht : ∀ o ∈ l, o.tick.toNat < 128)
    {beforeFee afterPort fees afterFees : Nat}
    (debit : afterPort + charge l = beforeFee) (credit : afterFees = fees + charge l) :
    afterPort + afterFees = beforeFee + fees ∧ afterFees = fees + (l.map feeOf).sum := by
  rw [charge_eq ht] at debit credit
  omega

/-! ## A batch with its crossing -/

/-- **A batch whose orders bought `n` grains more than they sold each other** gives the venue `n` grains' price and is paid goods for it. Its
notes and what the venue was given are the money that was escrowed; its notes and the reserve after are the goods that were escrowed, the
reserve before and what the venue paid. -/
theorem bought_crossing_conserves {c : Clear} {t : Fin 128} (hc : c.tick.toNat = t.val) {l : List Order}
    (ht : ∀ o ∈ l, o.tick.toNat < 128) (funded : ∀ o ∈ l, o.spent c ≤ o.amount.toNat) {n has paid after cap : Nat}
    (hn : boughtOf (sumSchedules (l.map Order.schedule)) t c.kBuy.toNat = soldOf (sumSchedules (l.map Order.schedule)) t c.kSell.toNat + n)
    (hs : settle (n * c.size.toNat) has paid cap = some after) :
    (l.map fun o => (o.mint c).1).sum + n * c.price.toNat = (l.map moneyIn).sum ∧
    (l.map fun o => (o.mint c).2).sum + after = (l.map goodsIn).sum + has + paid := by
  obtain ⟨m, g, _⟩ := exact_fill_or_full_refund_conservation hc ht funded
  have r := settle_conserves hs
  rw [hn, Nat.add_mul] at m g
  exact ⟨by omega, by omega⟩

/-- **A batch whose orders sold `n` grains more than they bought of each other** gives the venue `n` grains of goods and is paid money for
them. -/
theorem sold_crossing_conserves {c : Clear} {t : Fin 128} (hc : c.tick.toNat = t.val) {l : List Order}
    (ht : ∀ o ∈ l, o.tick.toNat < 128) (funded : ∀ o ∈ l, o.spent c ≤ o.amount.toNat) {n has paid after cap : Nat}
    (hn : soldOf (sumSchedules (l.map Order.schedule)) t c.kSell.toNat = boughtOf (sumSchedules (l.map Order.schedule)) t c.kBuy.toNat + n)
    (hs : settle (n * c.price.toNat) has paid cap = some after) :
    (l.map fun o => (o.mint c).2).sum + n * c.size.toNat = (l.map goodsIn).sum ∧
    (l.map fun o => (o.mint c).1).sum + after = (l.map moneyIn).sum + has + paid := by
  obtain ⟨m, g, _⟩ := exact_fill_or_full_refund_conservation hc ht funded
  have r := settle_conserves hs
  rw [hn, Nat.add_mul] at m g
  exact ⟨by omega, by omega⟩

/-! ## Which clearing is paid -/

/-- Of clearings that the venue pays, each with what the reserve gives for it by the batch's price: the one for which it gives least, and
the first of those. -/
def best {A : Type} : List (Nat × A) → Option (Nat × A)
  | [] => none
  | x :: l => match best l with
    | none => some x
    | some y => if x.1 ≤ y.1 then some x else some y

theorem best_none {A : Type} : ∀ {l : List (Nat × A)}, best l = none → l = []
  | [], _ => rfl
  | x :: l, h => by
    unfold best at h
    split at h
    · cases h
    · split at h <;> cases h

theorem best_mem {A : Type} : ∀ {l : List (Nat × A)} {b : Nat × A}, best l = some b → b ∈ l
  | [], _, h => by simp [best] at h
  | x :: l, b, h => by
    unfold best at h
    split at h
    · exact Option.some.inj h ▸ List.mem_cons_self
    · rename_i y e
      split at h
      · exact Option.some.inj h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (best_mem (Option.some.inj h ▸ e))

/-- Of none it gives less. -/
theorem best_le {A : Type} : ∀ {l : List (Nat × A)} {b : Nat × A}, best l = some b → ∀ x ∈ l, b.1 ≤ x.1
  | [], _, h, _, _ => by simp [best] at h
  | x :: l, b, h, z, hz => by
    unfold best at h
    split at h
    · rename_i e
      cases Option.some.inj h
      cases best_none e
      rcases List.mem_cons.1 hz with rfl | hz
      · exact Nat.le_refl _
      · exact absurd hz List.not_mem_nil
    · rename_i y e
      have ih := best_le e
      split at h
      · rename_i le
        cases Option.some.inj h
        rcases List.mem_cons.1 hz with rfl | hz
        · exact Nat.le_refl _
        · exact Nat.le_trans le (ih z hz)
      · rename_i nle
        cases Option.some.inj h
        rcases List.mem_cons.1 hz with rfl | hz
        · omega
        · exact ih z hz

/-- Some clearing is paid as soon as the venue pays one. -/
theorem best_some {A : Type} : ∀ {l : List (Nat × A)}, l ≠ [] → ∃ b, best l = some b
  | [], h => absurd rfl h
  | x :: l, _ => by
    unfold best
    split
    · exact ⟨x, rfl⟩
    · split <;> exact ⟨_, rfl⟩

/-- **The first of the least**: the first clearing is the one that is paid, unless the reserve gives less for a later one. With clearings
that the venue pays the batch's price, for which the reserve gives nothing, this is the first of them, as it was before there was a
reserve. -/
theorem best_first {A : Type} {x : Nat × A} {l : List (Nat × A)} (h : ∀ y ∈ l, x.1 ≤ y.1) : best (x :: l) = some x := by
  unfold best
  split
  · rfl
  · rename_i y e
    exact ite_eq_left (h y (best_mem e))

/-! ## The numbers of the rule, as the node has them -/

example : cover 4096 1000 (drawCap 1000 4096) = 40 := by decide
example : cover 100 1000 (drawCap 1000 4096) = 1 := by decide
example : cover 99 1000 (drawCap 1000 4096) = 0 := by decide
example : cover 4096 7 (drawCap 1000 4096) = 7 := by decide
example : cover 1 1000 (drawCap 1000 4096) = 0 := by decide
example : cover 0 1000 (drawCap 1000 4096) = 0 := by decide
-- A crossing that owes 4096 and is paid 4084, twelve under the batch's price, by a reserve of 1000.
example : settle 4096 1000 4084 (drawCap 1000 4096) = some 988 := by decide
-- The same without a reserve, and with one that is asked for more than a hundredth: nobody is paid.
example : settle 4096 0 4084 (drawCap 1000 4096) = none := by decide
example : settle 4096 1000 4055 (drawCap 1000 4096) = none := by decide
-- A venue that pays above the batch's price: the reserve has the difference.
example : settle 4096 0 4200 (drawCap 1000 4096) = some 104 := by decide

example : drawCap 1 1 = 4999 := by decide
example : drawCap 18176 4096 = 1126 := by decide
example : settle 4096 85147 4077 (drawCap 18176 4096) = some 85128 := by decide
example : settle 1000000 9999 995000 (drawCap 1 1) = none := by decide

end PanZk.Pool.FlowReserve
