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
up to a hundredth of what they are owed and never more than it has.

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
open PanZk.Pool.FlowCurve (sumSchedules)
open PanZk.Pool.FlowKeeperSettle

set_option autoImplicit false

/-! ## What the reserve adds -/

/-- Rates are parts of this many. -/
def parts : Nat := 10000

/-- Of `parts` parts of what a crossing owes the orders, those that the reserve adds at most. -/
def reserveParts : Nat := 100

/-- What a reserve that has `has` adds at most to a crossing that owes the orders `owed`: a hundredth of it, rounded down, no more than it
has, and not all of it. -/
def cover (owed has : Nat) : Nat := min (min (owed * reserveParts / parts) has) (owed - 1)

theorem cover_le_has (owed has : Nat) : cover owed has ≤ has := by
  unfold cover; omega

theorem cover_lt_owed {owed : Nat} (has : Nat) (h : 0 < owed) : cover owed has < owed := by
  unfold cover; omega

/-- No more than a hundredth. -/
theorem cover_bound (owed has : Nat) : cover owed has * parts ≤ owed * reserveParts := by
  have h : cover owed has ≤ owed * reserveParts / parts := by unfold cover; omega
  have d := Nat.div_mul_le_self (owed * reserveParts) parts
  have m := Nat.mul_le_mul_right parts h
  omega

/-- What the venue is asked for at least: what the orders are owed, less what the reserve adds. -/
def asked (owed has : Nat) : Nat := owed - cover owed has

/-- The venue is asked for something. -/
theorem asked_pos {owed : Nat} (has : Nat) (h : 0 < owed) : 0 < asked owed has := by
  have := cover_lt_owed has h
  unfold asked; omega

/-- **The rule.** The reserve after the venue paid `paid` for a crossing that owes the orders `owed`. `none`: the venue paid less than it was
asked, and nobody is paid. -/
def settle (owed has paid : Nat) : Option Nat := if asked owed has ≤ paid then some (has + paid - owed) else none

theorem settle_some {owed has paid : Nat} (h : asked owed has ≤ paid) : settle owed has paid = some (has + paid - owed) := by
  unfold settle; exact ite_eq_left h

theorem settle_none {owed has paid : Nat} (h : paid < asked owed has) : settle owed has paid = none := by
  unfold settle; exact ite_eq_right (by omega)

/-- What a settled crossing was paid, and what the reserve is after. -/
theorem settle_spec {owed has paid after : Nat} (h : settle owed has paid = some after) :
    asked owed has ≤ paid ∧ after = has + paid - owed := by
  unfold settle at h
  split at h
  · exact ⟨by assumption, (Option.some.inj h).symm⟩
  · cases h

/-- **Nothing is made and nothing is lost**: the reserve and what the venue paid are what the orders are owed and the reserve after. So the
notes that hold `owed` are backed, whatever the venue paid. -/
theorem settle_conserves {owed has paid after : Nat} (h : settle owed has paid = some after) : has + paid = owed + after := by
  obtain ⟨a, e⟩ := settle_spec h
  have := cover_le_has owed has
  unfold asked at a
  omega

/-- The reserve gives no more than `cover`. -/
theorem settle_gives_le {owed has paid after : Nat} (h : settle owed has paid = some after) : has ≤ after + cover owed has := by
  obtain ⟨a, e⟩ := settle_spec h
  have := cover_le_has owed has
  unfold asked at a
  omega

/-- A venue that pays the batch's price or better takes nothing of the reserve: all it paid beyond is the reserve's. -/
theorem settle_surplus {owed has paid after : Nat} (h : settle owed has paid = some after) (full : owed ≤ paid) : after = has + (paid - owed) := by
  obtain ⟨_, e⟩ := settle_spec h
  omega

/-- **An empty reserve is the rule before it**: the venue pays the batch's price, or nobody is paid. -/
theorem settle_empty (owed paid : Nat) : settle owed 0 paid = if owed ≤ paid then some (paid - owed) else none := by
  have c : cover owed 0 = 0 := Nat.le_zero.mp (cover_le_has owed 0)
  unfold settle asked
  rw [c]
  simp

/-! ## A batch with its crossing -/

/-- **A batch whose orders bought `n` grains more than they sold each other** gives the venue `n` grains' price and is paid goods for it. Its
notes and what the venue was given are the money that was escrowed; its notes and the reserve after are the goods that were escrowed, the
reserve before and what the venue paid. -/
theorem bought_crossing_conserves {c : Clear} {t : Fin 128} (hc : c.tick.toNat = t.val) {l : List Order}
    (ht : ∀ o ∈ l, o.tick.toNat < 128) (funded : ∀ o ∈ l, o.spent c ≤ o.amount.toNat) {n has paid after : Nat}
    (hn : boughtOf (sumSchedules (l.map Order.schedule)) t c.kBuy.toNat = soldOf (sumSchedules (l.map Order.schedule)) t c.kSell.toNat + n)
    (hs : settle (n * c.size.toNat) has paid = some after) :
    (l.map fun o => (o.mint c).1).sum + n * c.price.toNat = (l.map moneyIn).sum ∧
    (l.map fun o => (o.mint c).2).sum + after = (l.map goodsIn).sum + has + paid := by
  obtain ⟨m, g, _⟩ := exact_fill_or_full_refund_conservation hc ht funded
  have r := settle_conserves hs
  rw [hn, Nat.add_mul] at m g
  exact ⟨by omega, by omega⟩

/-- **A batch whose orders sold `n` grains more than they bought of each other** gives the venue `n` grains of goods and is paid money for
them. -/
theorem sold_crossing_conserves {c : Clear} {t : Fin 128} (hc : c.tick.toNat = t.val) {l : List Order}
    (ht : ∀ o ∈ l, o.tick.toNat < 128) (funded : ∀ o ∈ l, o.spent c ≤ o.amount.toNat) {n has paid after : Nat}
    (hn : soldOf (sumSchedules (l.map Order.schedule)) t c.kSell.toNat = boughtOf (sumSchedules (l.map Order.schedule)) t c.kBuy.toNat + n)
    (hs : settle (n * c.price.toNat) has paid = some after) :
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

example : cover 4096 1000 = 40 := by decide
example : cover 100 1000 = 1 := by decide
example : cover 99 1000 = 0 := by decide
example : cover 4096 7 = 7 := by decide
example : cover 1 1000 = 0 := by decide
example : cover 0 1000 = 0 := by decide
-- A crossing that owes 4096 and is paid 4084, twelve under the batch's price, by a reserve of 1000.
example : settle 4096 1000 4084 = some 988 := by decide
-- The same without a reserve, and with one that is asked for more than a hundredth: nobody is paid.
example : settle 4096 0 4084 = none := by decide
example : settle 4096 1000 4055 = none := by decide
-- A venue that pays above the batch's price: the reserve has the difference.
example : settle 4096 0 4200 = some 104 := by decide

end PanZk.Pool.FlowReserve
