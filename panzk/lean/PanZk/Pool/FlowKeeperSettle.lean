-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.FlowCurve
import PanZk.Pool.SwapClearSlabEmit

/-!
# Settling the orders of a flow curve in the block that clears them

A `FlowCurve` batch opens to the sum of its orders and to nothing else, so the clearing says at which tick everybody trades and which part
of the orders at that tick is served, and pays nobody. `settleCircuit n` pays: it takes the escrow notes of up to `n` orders and makes of each
**two** notes, one of money and one of goods, whether the order was filled, filled in part or not at all.

**An escrow note** (`Order.note`) holds what the order gives. Its `appTag` is the digest of the venue, the order and who is paid (`flowTag`), so
`Pool5Spend`, which takes notes without a tag alone, does not spend it, and this circuit pays nobody else.

**A keeper** settles an order from its opening (`Order`). There is no spend key in an opening, so it can be given away; whoever has it reads the order
and the notes it is paid by, and can do nothing with them (`keeper_zero_theft_authority`).

**The rule** (`Order.mint`). A lot is `256` grains. An order whose limit is past the clearing tick is filled whole, one whose limit is the
tick gets `kBuy` or `kSell` grains of each of its lots, and the others none. A grain has a price in units of money and a size in units of
goods, both whole, so nothing is rounded, and what a batch comes to is linear in its orders: it is a function of the sums that the
batch opens to (`bought_of_aggregate`, `sold_of_aggregate`), whoever settles which order.

* `settleCircuit_sound`, `settleKey_settles`: what a satisfying trace says (`SettleOk`).
* `exact_fill_or_full_refund_conservation`: the notes of a batch and what the venue gave and took are the escrows, to the unit.
* `SettleOk.conserves`: the same of an accepted proof, of which nobody has to believe the orders' ciphertexts.
* `keeper_zero_theft_authority`: the notes beside an order's escrow note are its owner's, for the amounts of the rule.
* `uniform_two_note_batch_timing_hiding`: at a common clearing height, equal-size batches place both outputs of each order in that block, at the same slot index.
* `clearing_tick_exists`, `clears_most`: there is a tick at which rationing the orders of that tick suffices, and no tick trades more.
-/

namespace PanZk.Pool.FlowKeeperSettle

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Pool.PoolSpend (hash32Lo poolDomain SpongeQuery TraceCollision TraceCollision.pair TraceCollision.mono)
open PanZk.Pool.Pool5Spend (note5Tag note5Words note5Commit pool5_distinct_note_openings_collision)
open PanZk.Pool.CoReceiptFill (selectMaskVec selectMaskVec_sound assertZeroWhenMaskZeroW assertZeroWhenMaskZeroW_sound
  assertGatedLeW assertGatedLeW_sound turboShake1Block32_eq_hash32Lo)
open PanZk.Pool.SwapClear (Word Each none4)
open PanZk.Pool.FlowCurve (FlowStepSchedule buyDemandByTick sellSupplyByTick sumSchedules sumCurveAt suffixSumFrom prefixSumTo)

set_option autoImplicit false

/-! ## Orders and what they are paid -/

/-- `"DRGFKEEP/v1"`. -/
def termsTagBytes : List UInt8 := [0x44, 0x52, 0x47, 0x46, 0x4B, 0x45, 0x45, 0x50, 0x2F, 0x76, 0x31]
/-- `"DRGFLOW5/v1"`. -/
def flowTagBytes : List UInt8 := [0x44, 0x52, 0x47, 0x46, 0x4C, 0x4F, 0x57, 0x35, 0x2F, 0x76, 0x31]

/-- Where orders trade: the venue, and the ids of what is paid with and what is bought. -/
structure Market where
  venue : List Word
  money : List Word
  goods : List Word

/-- A mask word. -/
def maskOf (b : Bool) : Word := if b then BitVec.allOnes 64 else 0#64

/-- The opening of an order's escrow note: what a keeper is given. -/
structure Order where
  sell : Bool
  amount : Word
  qty : Word
  tick : Word
  /-- What the escrow holds for each lot at least. -/
  collateral : Word
  owner : List Word
  saltIn : List Word
  moneyOwner : List Word
  goodsOwner : List Word
  /-- The salt of both notes it is paid by. -/
  saltOut : List Word

structure Order.Shaped (o : Order) : Prop where
  owner : o.owner.length = 4
  saltIn : o.saltIn.length = 3
  moneyOwner : o.moneyOwner.length = 4
  goodsOwner : o.goodsOwner.length = 4
  saltOut : o.saltOut.length = 3

structure Market.Shaped (m : Market) : Prop where
  venue : m.venue.length = 4
  money : m.money.length = 4
  goods : m.goods.length = 4
  ne : m.money ≠ m.goods

def Order.termWords (o : Order) : List Word :=
  o.moneyOwner ++ o.goodsOwner ++ o.saltOut ++ [maskOf o.sell, o.tick, o.qty]

/-- The digest of the order and of who is paid. One block: 123 bytes. -/
def Order.terms (o : Order) : List Word := hash32Lo termsTagBytes o.termWords

/-- The escrow note's tag. One block: 83 bytes. -/
def Order.flowTag (m : Market) (o : Order) : List Word := hash32Lo flowTagBytes (m.venue ++ o.terms ++ [o.collateral])

def Market.pick (m : Market) (sell : Bool) : List Word := if sell then m.goods else m.money

/-- The commitment of the escrow note. -/
def Order.note (m : Market) (o : Order) : List Word := note5Commit (m.pick o.sell) o.amount o.owner (o.flowTag m) o.saltIn

/-- The commitments of the two notes it is paid by. -/
def Order.moneyNote (m : Market) (o : Order) (n : Word) : List Word := note5Commit m.money n o.moneyOwner (List.replicate 4 0#64) o.saltOut
def Order.goodsNote (m : Market) (o : Order) (n : Word) : List Word := note5Commit m.goods n o.goodsOwner (List.replicate 4 0#64) o.saltOut

/-- What a batch cleared at. `price` and `size` are what a grain costs and holds; `kBuy` and `kSell` the grains of a lot that the orders at
the tick get. -/
structure Clear where
  tick : Word
  price : Word
  size : Word
  kBuy : Word
  kSell : Word

/-- Grains of a lot. -/
def grains : Nat := 256

/-- The grains of each of its lots that an order gets. -/
def Order.share (c : Clear) (o : Order) : Nat :=
  if o.sell then if o.tick.toNat < c.tick.toNat then grains else if o.tick.toNat = c.tick.toNat then c.kSell.toNat else 0
  else if c.tick.toNat < o.tick.toNat then grains else if o.tick.toNat = c.tick.toNat then c.kBuy.toNat else 0

def Order.fill (c : Clear) (o : Order) : Nat := o.qty.toNat * o.share c
/-- What it gives, of what it escrowed, and what it gets. -/
def Order.spent (c : Clear) (o : Order) : Nat := o.fill c * (if o.sell then c.size.toNat else c.price.toNat)
def Order.got (c : Clear) (o : Order) : Nat := o.fill c * (if o.sell then c.price.toNat else c.size.toNat)

/-- **The rule**: the money and the goods an order is paid. -/
def Order.mint (c : Clear) (o : Order) : Nat × Nat :=
  if o.sell then (o.got c, o.amount.toNat - o.spent c) else (o.amount.toNat - o.spent c, o.got c)

/-- An order that got nothing has back all it gave. -/
theorem Order.mint_unfilled {c : Clear} {o : Order} (h : o.share c = 0) :
    o.mint c = if o.sell then (0, o.amount.toNat) else (o.amount.toNat, 0) := by
  simp only [Order.mint, Order.got, Order.spent, Order.fill, h, Nat.mul_zero, Nat.zero_mul, Nat.sub_zero]

/-- The escrow covers what is taken of it, when each lot has what a lot costs at the order's limit or better. -/
theorem Order.funded {c : Clear} {o : Order} (have_ : o.qty.toNat * o.collateral.toNat ≤ o.amount.toNat) (hk : o.share c ≤ grains)
    (dear : o.share c ≠ 0 → grains * (if o.sell then c.size.toNat else c.price.toNat) ≤ o.collateral.toNat) : o.spent c ≤ o.amount.toNat := by
  unfold Order.spent Order.fill
  generalize (if o.sell then c.size.toNat else c.price.toNat) = u at *
  by_cases z : o.share c = 0
  · rw [z]; simp
  · refine Nat.le_trans ?_ have_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ hk) (dear z))

/-! ## Batches -/

/-- The escrow note, the money note and the goods note of an order. -/
abbrev Slot := List Word × List Word × List Word

def SlotOk (m : Market) (c : Clear) (s : Slot) : Option Order → Prop
  | none => s = (none4, none4, none4)
  | some o => o.Shaped ∧ o.spent c ≤ o.amount.toNat ∧
      ∃ x y : Word, x.toNat = (o.mint c).1 ∧ y.toNat = (o.mint c).2 ∧ s = (o.note m, o.moneyNote m x, o.goodsNote m y)

def total (f : Order → Nat) : List (Option Order) → Nat
  | [] => 0
  | none :: l => total f l
  | some o :: l => f o + total f l

def buys (c : Clear) (o : Order) : Nat := if o.sell then 0 else o.fill c
def sells (c : Clear) (o : Order) : Nat := if o.sell then o.fill c else 0
def moneyIn (o : Order) : Nat := if o.sell then 0 else o.amount.toNat
def goodsIn (o : Order) : Nat := if o.sell then o.amount.toNat else 0

/-- Grains the venue gave to the orders, and took of them. -/
structure Border where
  into : Word
  out : Word

/-- **What an accepted settlement says.** -/
structure SettleOk (m : Market) (c : Clear) (d : Border) (slots : List Slot) (os : List (Option Order)) : Prop where
  each : Each (SlotOk m c) slots os
  even : total (buys c) os + d.out.toNat = total (sells c) os + d.into.toNat

/-- What one order leaves: its notes and what crossed. -/
theorem Order.balance {c : Clear} {o : Order} (h : o.spent c ≤ o.amount.toNat) :
    (o.mint c).1 + buys c o * c.price.toNat = moneyIn o + sells c o * c.price.toNat ∧
    (o.mint c).2 + sells c o * c.size.toNat = goodsIn o + buys c o * c.size.toNat := by
  unfold Order.spent at h
  unfold Order.mint buys sells moneyIn goodsIn Order.got Order.spent
  cases e : o.sell
  · simp only [e, Bool.false_eq_true, ite_false, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at h ⊢
    exact ⟨Nat.sub_add_cancel h, trivial⟩
  · simp only [e, ite_true, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at h ⊢
    exact ⟨trivial, Nat.sub_add_cancel h⟩

theorem total_balance {c : Clear} : ∀ {os : List (Option Order)}, (∀ o, some o ∈ os → o.spent c ≤ o.amount.toNat) →
    total (fun o => (o.mint c).1) os + total (buys c) os * c.price.toNat = total moneyIn os + total (sells c) os * c.price.toNat ∧
    total (fun o => (o.mint c).2) os + total (sells c) os * c.size.toNat = total goodsIn os + total (buys c) os * c.size.toNat
  | [], _ => by simp [total]
  | none :: l, h => total_balance (os := l) fun o m => h o (List.mem_cons_of_mem _ m)
  | some o :: l, h => by
    obtain ⟨a, b⟩ := total_balance (os := l) fun o m => h o (List.mem_cons_of_mem _ m)
    obtain ⟨x, y⟩ := Order.balance (h o List.mem_cons_self)
    simp only [total, Nat.add_mul]
    omega

theorem Each.right {A B : Type} {P : A → B → Prop} {b : B} : ∀ {l : List A} {m : List B}, Each P l m → b ∈ m → ∃ a ∈ l, P a b
  | _, _, .cons h t, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨a, ha, h'⟩ := Each.right t hm; exact ⟨a, List.mem_cons_of_mem _ ha, h'⟩

/-- **An accepted settlement makes no money and no goods**: what its notes hold and the venue took is what the escrows held and the venue gave. -/
theorem SettleOk.conserves {m : Market} {c : Clear} {d : Border} {slots : List Slot} {os : List (Option Order)} (ok : SettleOk m c d slots os) :
    total (fun o => (o.mint c).1) os + d.into.toNat * c.price.toNat = total moneyIn os + d.out.toNat * c.price.toNat ∧
    total (fun o => (o.mint c).2) os + d.out.toNat * c.size.toNat = total goodsIn os + d.into.toNat * c.size.toNat := by
  obtain ⟨a, b⟩ := total_balance (c := c) (os := os) fun o h => by obtain ⟨_, _, s⟩ := Each.right ok.each h; exact s.2.1
  have p := congrArg (· * c.price.toNat) ok.even
  have q := congrArg (· * c.size.toNat) ok.even
  simp only [Nat.add_mul] at p q
  omega

/-! ## The sums that a batch opens to -/

/-- The order as its ciphertext has it. -/
def Order.schedule (o : Order) : FlowStepSchedule where
  buySteps t := if o.sell then 0 else if t.val = o.tick.toNat then o.qty.toNat else 0
  sellSteps t := if o.sell then if t.val = o.tick.toNat then o.qty.toNat else 0 else 0

/-- What is asked for above the tick, and offered below it: the orders filled whole. -/
def demandPast (s : FlowStepSchedule) (t : Fin 128) : Nat := if h : t.val + 1 < 128 then buyDemandByTick s ⟨t.val + 1, h⟩ else 0
def supplyPast (s : FlowStepSchedule) (t : Fin 128) : Nat := if 0 < t.val then sellSupplyByTick s ⟨t.val - 1, by omega⟩ else 0

/-- What a batch with these sums buys and sells, in grains. -/
def boughtOf (s : FlowStepSchedule) (t : Fin 128) (k : Nat) : Nat := grains * demandPast s t + k * (buyDemandByTick s t - demandPast s t)
def soldOf (s : FlowStepSchedule) (t : Fin 128) (k : Nat) : Nat := grains * supplyPast s t + k * (sellSupplyByTick s t - supplyPast s t)

theorem suffix_one (l q : Nat) (hl : l < 128) : ∀ r, r ≤ 128 →
    suffixSumFrom (fun t : Fin 128 => if t.val = l then q else 0) r = if 128 ≤ l + r then q else 0
  | 0, _ => by simp only [suffixSumFrom]; rw [ite_eq_right (by omega)]
  | r + 1, h => by
    simp only [suffixSumFrom, suffix_one l q hl r (by omega)]
    rw [dite_eq_left (by omega : 128 - (r + 1) < 128)]
    by_cases a : 128 - (r + 1) = l
    · rw [ite_eq_left a, ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right a, Nat.zero_add]
      by_cases b : 128 ≤ l + r
      · rw [ite_eq_left b, ite_eq_left (by omega)]
      · rw [ite_eq_right b, ite_eq_right (by omega)]

theorem prefix_one (l q : Nat) : ∀ k, k < 128 → prefixSumTo (fun t : Fin 128 => if t.val = l then q else 0) k = if l ≤ k then q else 0
  | 0, _ => by
    simp only [prefixSumTo]
    by_cases a : 0 = l
    · rw [ite_eq_left a, ite_eq_left (by omega)]
    · rw [ite_eq_right a, ite_eq_right (by omega)]
  | k + 1, h => by
    simp only [prefixSumTo, prefix_one l q k (by omega)]
    rw [dite_eq_left h]
    by_cases a : k + 1 = l
    · rw [ite_eq_left a, ite_eq_right (by omega), ite_eq_left (by omega), Nat.zero_add]
    · rw [ite_eq_right a, Nat.add_zero]
      by_cases b : l ≤ k
      · rw [ite_eq_left b, ite_eq_left (by omega)]
      · rw [ite_eq_right b, ite_eq_right (by omega)]

theorem suffix_none : ∀ r, suffixSumFrom (fun _ : Fin 128 => 0) r = 0
  | 0 => rfl
  | r + 1 => by simp [suffixSumFrom, suffix_none r]

theorem prefix_none : ∀ k, prefixSumTo (fun _ : Fin 128 => 0) k = 0
  | 0 => rfl
  | k + 1 => by simp [prefixSumTo, prefix_none k]

/-- An order's own curves: one step. -/
theorem Order.demand {o : Order} (ht : o.tick.toNat < 128) (t : Fin 128) :
    buyDemandByTick o.schedule t = if o.sell then 0 else if t.val ≤ o.tick.toNat then o.qty.toNat else 0 := by
  unfold buyDemandByTick Order.schedule
  cases o.sell with
  | true => simp only [ite_true]; exact suffix_none _
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [suffix_one _ _ ht _ (by omega)]
    by_cases h : t.val ≤ o.tick.toNat
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem Order.supply (o : Order) (t : Fin 128) :
    sellSupplyByTick o.schedule t = if o.sell then if o.tick.toNat ≤ t.val then o.qty.toNat else 0 else 0 := by
  unfold sellSupplyByTick Order.schedule
  cases o.sell with
  | true => simp only [ite_true]; exact prefix_one _ _ _ t.isLt
  | false => simp only [Bool.false_eq_true, ite_false]; exact prefix_none _

theorem Order.buys_eq {c : Clear} {o : Order} (ht : o.tick.toNat < 128) {t : Fin 128} (hc : c.tick.toNat = t.val) :
    buys c o = boughtOf o.schedule t c.kBuy.toNat := by
  unfold buys boughtOf demandPast Order.fill Order.share
  rw [hc]
  simp only [Order.demand ht]
  cases o.sell with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rcases Nat.lt_trichotomy t.val o.tick.toNat with h | h | h
    · rw [ite_eq_left h, ite_eq_left (by omega : t.val ≤ _), dite_eq_left (by omega : t.val + 1 < 128), ite_eq_left (by omega), Nat.sub_self, Nat.mul_zero,
        Nat.add_zero, Nat.mul_comm]
    · rw [ite_eq_right (by omega), ite_eq_left h.symm, ite_eq_left (by omega : t.val ≤ _)]
      split
      · rw [ite_eq_right (by omega), Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.mul_comm]
      · rw [Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.mul_comm]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega : ¬ t.val ≤ _)]
      split
      · rw [ite_eq_right (by omega)]; simp
      · simp

theorem Order.sells_eq {c : Clear} (o : Order) {t : Fin 128} (hc : c.tick.toNat = t.val) : sells c o = soldOf o.schedule t c.kSell.toNat := by
  unfold sells soldOf supplyPast Order.fill Order.share
  rw [hc]
  simp only [Order.supply]
  cases o.sell with
  | false => simp
  | true =>
    simp only [ite_true]
    rcases Nat.lt_trichotomy o.tick.toNat t.val with h | h | h
    · rw [ite_eq_left h, ite_eq_left (by omega : 0 < t.val), ite_eq_left (by omega), ite_eq_left (by omega), Nat.sub_self, Nat.mul_zero, Nat.add_zero,
        Nat.mul_comm]
    · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_left (by omega : o.tick.toNat ≤ t.val)]
      split
      · rw [ite_eq_right (by omega), Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.mul_comm]
      · rw [Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.mul_comm]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega : ¬ o.tick.toNat ≤ t.val)]
      split
      · rw [ite_eq_right (by omega)]; simp
      · simp

/-- Sums of parts, none of which is above its whole. -/
theorem linear_sum {A : Type} (k₁ k₂ : Nat) (past at_ : A → Nat) : ∀ l : List A, (∀ a ∈ l, past a ≤ at_ a) →
    (l.map fun a => k₁ * past a + k₂ * (at_ a - past a)).sum = k₁ * (l.map past).sum + k₂ * ((l.map at_).sum - (l.map past).sum) ∧
      (l.map past).sum ≤ (l.map at_).sum
  | [], _ => by simp
  | a :: l, h => by
    obtain ⟨e, le⟩ := linear_sum k₁ k₂ past at_ l fun x m => h x (List.mem_cons_of_mem _ m)
    have ha := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, e]
    refine ⟨?_, by omega⟩
    rw [show at_ a + (l.map at_).sum - (past a + (l.map past).sum) = (at_ a - past a) + ((l.map at_).sum - (l.map past).sum) by omega]
    simp only [Nat.mul_add]; omega

theorem Order.demandPast_le {o : Order} (ht : o.tick.toNat < 128) (t : Fin 128) : demandPast o.schedule t ≤ buyDemandByTick o.schedule t := by
  unfold demandPast
  split
  · rw [Order.demand ht, Order.demand ht]; dsimp only; split
    · exact Nat.le_refl _
    · split
      · rw [ite_eq_left (by omega)]; exact Nat.le_refl _
      · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem Order.supplyPast_le (o : Order) (t : Fin 128) : supplyPast o.schedule t ≤ sellSupplyByTick o.schedule t := by
  unfold supplyPast
  split
  · rw [Order.supply, Order.supply]; dsimp only; split
    · split
      · rw [ite_eq_left (by omega)]; exact Nat.le_refl _
      · exact Nat.zero_le _
    · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem demandPast_sum (l : List FlowStepSchedule) (t : Fin 128) : demandPast (sumSchedules l) t = (l.map fun s => demandPast s t).sum := by
  unfold demandPast
  split
  · exact (FlowCurve.prefix_sum_excess_demand_exact_and_monotone l).1 _
  · induction l with
    | nil => rfl
    | cons _ _ ih => simpa using ih

theorem supplyPast_sum (l : List FlowStepSchedule) (t : Fin 128) : supplyPast (sumSchedules l) t = (l.map fun s => supplyPast s t).sum := by
  unfold supplyPast
  split
  · exact (FlowCurve.prefix_sum_excess_demand_exact_and_monotone l).2.1 _
  · induction l with
    | nil => rfl
    | cons _ _ ih => simpa using ih

theorem total_some (f : Order → Nat) : ∀ l : List Order, total f (l.map some) = (l.map f).sum
  | [] => rfl
  | o :: l => by simp [total, total_some f l]

/-- **What a batch buys is a function of the sums it opens to.** -/
theorem bought_of_aggregate {c : Clear} {t : Fin 128} (hc : c.tick.toNat = t.val) {l : List Order} (ht : ∀ o ∈ l, o.tick.toNat < 128) :
    total (buys c) (l.map some) = boughtOf (sumSchedules (l.map Order.schedule)) t c.kBuy.toNat := by
  rw [total_some, List.map_congr_left fun o m => Order.buys_eq (ht o m) hc]
  unfold boughtOf
  rw [demandPast_sum, (FlowCurve.prefix_sum_excess_demand_exact_and_monotone _).1 t]
  simp only [sumCurveAt, List.map_map]
  exact (linear_sum _ _ _ _ l fun o m => Order.demandPast_le (ht o m) t).1

/-- **What it sells is as well.** -/
theorem sold_of_aggregate {c : Clear} {t : Fin 128} (hc : c.tick.toNat = t.val) (l : List Order) :
    total (sells c) (l.map some) = soldOf (sumSchedules (l.map Order.schedule)) t c.kSell.toNat := by
  rw [total_some, List.map_congr_left fun o _ => Order.sells_eq o hc]
  unfold soldOf
  rw [supplyPast_sum, (FlowCurve.prefix_sum_excess_demand_exact_and_monotone _).2.1 t]
  simp only [sumCurveAt, List.map_map]
  exact (linear_sum _ _ _ _ l fun o _ => o.supplyPast_le t).1

/-- **Filled exactly or given back whole, and conserved.** For the orders of a batch, each with an escrow that covers what is taken of it, the
notes the rule makes and what the venue takes and gives are what was escrowed, to the unit. What the venue takes and gives is read off the
sums the batch opens to: `soldOf` grains taken of the sellers and `boughtOf` given to the buyers. -/
theorem exact_fill_or_full_refund_conservation {c : Clear} {t : Fin 128} (hc : c.tick.toNat = t.val) {l : List Order}
    (ht : ∀ o ∈ l, o.tick.toNat < 128) (funded : ∀ o ∈ l, o.spent c ≤ o.amount.toNat) :
    let agg := sumSchedules (l.map Order.schedule)
    (l.map fun o => (o.mint c).1).sum + boughtOf agg t c.kBuy.toNat * c.price.toNat =
      (l.map moneyIn).sum + soldOf agg t c.kSell.toNat * c.price.toNat ∧
    (l.map fun o => (o.mint c).2).sum + soldOf agg t c.kSell.toNat * c.size.toNat =
      (l.map goodsIn).sum + boughtOf agg t c.kBuy.toNat * c.size.toNat ∧
    ∀ o ∈ l, o.share c = 0 → o.mint c = if o.sell then (0, o.amount.toNat) else (o.amount.toNat, 0) := by
  intro agg
  have h := total_balance (c := c) (os := l.map some) fun o m => by
    obtain ⟨o', m', e⟩ := List.mem_map.1 m; exact Option.some.inj e ▸ funded o' m'
  rw [bought_of_aggregate hc ht, sold_of_aggregate hc l] at h
  simp only [total_some] at h
  exact ⟨h.1, h.2, fun o _ z => Order.mint_unfilled z⟩

/-! ## The tick -/

/-- At `t` the orders that are filled whole find their counterpart: only orders of the tick itself are rationed. -/
def Clears (s : FlowStepSchedule) (t : Fin 128) : Prop := demandPast s t ≤ sellSupplyByTick s t ∧ supplyPast s t ≤ buyDemandByTick s t

/-- **No tick trades more** than one that clears. -/
theorem clears_most {l : List FlowStepSchedule} {t : Fin 128} (h : Clears (sumSchedules l) t) (u : Fin 128) :
    min (buyDemandByTick (sumSchedules l) u) (sellSupplyByTick (sumSchedules l) u) ≤
      min (buyDemandByTick (sumSchedules l) t) (sellSupplyByTick (sumSchedules l) t) := by
  have mono := (FlowCurve.prefix_sum_excess_demand_exact_and_monotone l).2.2
  obtain ⟨a, b⟩ := h
  unfold demandPast at a
  unfold supplyPast at b
  rcases Nat.lt_trichotomy u.val t.val with g | g | g
  · rw [ite_eq_left (by omega : 0 < t.val)] at b
    have m := mono u ⟨t.val - 1, by omega⟩ (by show u.val ≤ t.val - 1; omega)
    have m' := mono u t (by omega)
    omega
  · rw [Fin.ext g]; exact Nat.le_refl _
  · rw [dite_eq_left (by omega : t.val + 1 < 128)] at a
    have m := mono ⟨t.val + 1, by omega⟩ u (by show t.val + 1 ≤ u.val; omega)
    have m' := mono t u (by omega)
    omega

/-- **There is one**: the first tick above which no more is asked for than is offered at it. -/
theorem clearing_tick_exists (s : FlowStepSchedule) : ∃ t : Fin 128, Clears s t := by
  suffices h : ∀ n, (hn : n < 128) → demandPast s ⟨n, hn⟩ ≤ sellSupplyByTick s ⟨n, hn⟩ → ∃ t, Clears s t from
    h 127 (by omega) (by unfold demandPast; simp)
  intro n
  induction n with
  | zero => intro hn h; exact ⟨⟨0, hn⟩, h, by unfold supplyPast; simp⟩
  | succ n ih =>
    intro hn h
    by_cases g : demandPast s ⟨n, by omega⟩ ≤ sellSupplyByTick s ⟨n, by omega⟩
    · exact ih _ g
    · refine ⟨⟨n + 1, hn⟩, h, ?_⟩
      unfold demandPast at g
      rw [dite_eq_left hn] at g
      unfold supplyPast
      rw [ite_eq_left (Nat.succ_pos n)]
      exact Nat.le_of_lt (Nat.lt_of_not_le g)

/-! ## The circuit -/

structure PubWires where
  venue : WVec 4
  money : WVec 4
  goods : WVec 4
  tick : WWord
  price : WWord
  size : WWord
  kBuy : WWord
  kSell : WWord
  into : WWord
  out : WWord

def PubWires.words (p : PubWires) (w : Nat → Word) : List Word :=
  p.venue.vals w ++ p.money.vals w ++ p.goods.vals w ++
    [p.tick.val w, p.price.val w, p.size.val w, p.kBuy.val w, p.kSell.val w, p.into.val w, p.out.val w]
def PubWires.market (p : PubWires) (w : Nat → Word) : Market := ⟨p.venue.vals w, p.money.vals w, p.goods.vals w⟩
def PubWires.clear (p : PubWires) (w : Nat → Word) : Clear := ⟨p.tick.val w, p.price.val w, p.size.val w, p.kBuy.val w, p.kSell.val w⟩

def allocPub : SlabM PubWires := do
  let venue ← allocPubVec 4
  let money ← allocPubVec 4
  let goods ← allocPubVec 4
  let tick ← allocPubWord
  let price ← allocPubWord
  let size ← allocPubWord
  let kBuy ← allocPubWord
  let kSell ← allocPubWord
  let into ← allocPubWord
  let out ← allocPubWord
  return { venue, money, goods, tick, price, size, kBuy, kSell, into, out }

structure SlotWires where
  escrow : WVec 4
  money : WVec 4
  goods : WVec 4

def SlotWires.vals (s : SlotWires) (w : Nat → Word) : Slot := (s.escrow.vals w, s.money.vals w, s.goods.vals w)
def slotWords (w : Nat → Word) (l : List SlotWires) : List Word := l.flatMap fun s => s.escrow.vals w ++ s.money.vals w ++ s.goods.vals w

def allocSlots : Nat → SlabM (List SlotWires)
  | 0 => pure []
  | n + 1 => do
    let escrow ← allocPubVec 4
    let money ← allocPubVec 4
    let goods ← allocPubVec 4
    let l ← allocSlots n
    return ⟨escrow, money, goods⟩ :: l

/-- `x * y`, of one word. -/
def mulW (x y : WWord) : SlabM WWord := do
  let q ← allocPrivWord
  emitMulRow ⟨x.lin, y.lin, q.lin, SlabLin.zero⟩
  return q

@[simp] theorem mulW_pubIoRev (x y : WWord) (s : SlabSt) : ((mulW x y).run s).2.pubIoRev = s.pubIoRev := rfl

theorem mulW_sound (w : Nat → Word) (x y : WWord) : SlabSound w (mulW x y) (fun q => (q.val w).toNat = (x.val w).toNat * (y.val w).toNat) := by
  unfold mulW
  apply (allocPrivWord_sound w).step; intro q _
  apply (emitMulRow_sound w _).step; intro _ h
  apply SlabSound.pure
  simp only [SlabMul64Row.Sat, WWord.eval_lin, eval_zero] at h
  simp at h
  omega

/-- The constants a batch uses. -/
structure Consts where
  zero : WWord
  one : WWord
  full : WWord
  none4 : WVec 4

structure Consts.Are (k : Consts) (w : Nat → Word) : Prop where
  zero : k.zero.val w = 0#64
  one : k.one.val w = 1#64
  full : k.full.val w = 256#64
  none4 : k.none4.vals w = List.replicate 4 0#64

/-- An order's masks and the grains it gets. -/
structure Asks where
  live : WWord
  sell : WWord
  qty : WWord
  tick : WWord
  fill : WWord

/-- The order's side and size, and what the tick gives it. -/
def asksM (p : PubWires) (k : Consts) : SlabM Asks := do
  let live ← allocPrivWord
  let sell ← allocPrivWord
  let inside ← allocPrivWord
  let margin ← allocPrivWord
  let outside ← allocPrivWord
  let qty ← allocPrivWord
  let tick ← allocPrivWord
  assertBoolW live
  assertBoolW sell
  assertBoolW inside
  assertBoolW margin
  assertZeroWhenMaskZeroW live inside
  assertZeroWhenMaskZeroW live margin
  emitRow (SlabAndRow.eqLin outside.lin (live.lin.xor (inside.lin.xor margin.lin)))
  -- `far` is past `near` where the order is filled whole.
  let far ← selectMaskW sell p.tick tick
  let near ← selectMaskW sell tick p.tick
  let far1 ← addNoOverflowW far k.one
  let near1 ← addNoOverflowW near k.one
  assertGatedLeW inside near1 far
  assertGatedLeW margin near far
  assertGatedLeW margin far near
  assertGatedLeW outside far1 near
  let ration ← selectMaskW sell p.kSell p.kBuy
  let some_ ← selectMaskW margin ration k.zero
  let share ← selectMaskW inside k.full some_
  let fill ← mulW qty share
  return { live, sell, qty, tick, fill }

structure Sums where
  bought : WWord
  sold : WWord

/-- One slot: an order, its escrow note, the two notes it is paid by, and the sums with it. -/
def slotM (p : PubWires) (k : Consts) (s : SlotWires) (t : Sums) : SlabM Sums := do
  let a ← asksM p k
  let amount ← allocPrivWord
  let collateral ← allocPrivWord
  let left ← allocPrivWord
  let owner ← allocPrivVec 4
  let saltIn ← allocPrivVec 3
  let moneyOwner ← allocPrivVec 4
  let goodsOwner ← allocPrivVec 4
  let saltOut ← allocPrivVec 3
  let unitGives ← selectMaskW a.sell p.size p.price
  let unitGets ← selectMaskW a.sell p.price p.size
  let spent ← mulW a.fill unitGives
  let got ← mulW a.fill unitGets
  assertAddNoOverflowW spent left amount
  let money ← selectMaskW a.sell got left
  let goods ← selectMaskW a.sell left got
  let asset ← selectMaskVec a.sell p.goods p.money
  let terms ← turboShake1BlockW termsTagBytes
    (moneyOwner ++w goodsOwner ++w saltOut ++w WVec.ofSingle a.sell ++w WVec.ofSingle a.tick ++w WVec.ofSingle a.qty) poolDomain
  let tag ← turboShake1BlockW flowTagBytes (p.venue ++w terms ++w WVec.ofSingle collateral) poolDomain
  let cmIn ← turboShake1BlockW note5Tag (asset ++w WVec.ofSingle amount ++w owner ++w tag ++w saltIn) poolDomain
  let cmMoney ← turboShake1BlockW note5Tag (p.money ++w WVec.ofSingle money ++w moneyOwner ++w k.none4 ++w saltOut) poolDomain
  let cmGoods ← turboShake1BlockW note5Tag (p.goods ++w WVec.ofSingle goods ++w goodsOwner ++w k.none4 ++w saltOut) poolDomain
  assertGatedEqVec a.live s.escrow cmIn
  assertGatedEqVec a.live s.money cmMoney
  assertGatedEqVec a.live s.goods cmGoods
  assertZeroWhenMaskZeroVec a.live s.escrow
  assertZeroWhenMaskZeroVec a.live s.money
  assertZeroWhenMaskZeroVec a.live s.goods
  let b ← selectMaskW a.sell k.zero a.fill
  let o ← selectMaskW a.sell a.fill k.zero
  let bought ← addNoOverflowW t.bought b
  let sold ← addNoOverflowW t.sold o
  return { bought, sold }

def slotsM (p : PubWires) (k : Consts) : List SlotWires → Sums → SlabM Sums
  | [], t => pure t
  | s :: l, t => do
    let t' ← slotM p k s t
    slotsM p k l t'

def constsM : SlabM Consts := do
  let zero ← allocPrivWord
  assertEqConstW zero 0#64
  let one ← allocPrivWord
  assertEqConstW one 1#64
  let full ← allocPrivWord
  assertEqConstW full 256#64
  let none4 ← allocPrivVec 4
  assertZeroVec none4
  return { zero, one, full, none4 }

def bodyM (p : PubWires) (slots : List SlotWires) : SlabM Unit := do
  let k ← constsM
  let t ← slotsM p k slots ⟨k.zero, k.zero⟩
  let l ← addNoOverflowW t.bought p.out
  assertAddNoOverflowW t.sold p.into l

def settleM (n : Nat) : SlabM (PubWires × List SlotWires) := do
  let p ← allocPub
  let slots ← allocSlots n
  bodyM p slots
  return (p, slots)

/-- The settlement of up to `n` orders. -/
def settleCircuit (n : Nat) : SlabCircuit := SlabM.build (settleM n)

/-! ## Soundness -/

@[simp] theorem asksM_pub (p : PubWires) (k : Consts) (st : SlabSt) : ((asksM p k).run st).2.pubIoRev = st.pubIoRev := by simp [asksM]
@[simp] theorem slotM_pub (p : PubWires) (k : Consts) (s : SlotWires) (t : Sums) (st : SlabSt) : ((slotM p k s t).run st).2.pubIoRev = st.pubIoRev := by
  simp [slotM]
theorem slotsM_pub (p : PubWires) (k : Consts) : ∀ (l : List SlotWires) (t : Sums) (st : SlabSt), ((slotsM p k l t).run st).2.pubIoRev = st.pubIoRev
  | [], _, _ => rfl
  | s :: l, t, st => by simp [slotsM, slotsM_pub p k l]
@[simp] theorem constsM_pub (st : SlabSt) : (constsM.run st).2.pubIoRev = st.pubIoRev := by simp [constsM]
theorem bodyM_pub (p : PubWires) (slots : List SlotWires) (st : SlabSt) : ((bodyM p slots).run st).2.pubIoRev = st.pubIoRev := by
  simp [bodyM, slotsM_pub]

theorem allocPub_sound (w : Nat → Word) : SlabSoundPub w allocPub (fun p => p.words w) (fun _ => True) where
  pub_map s := by simp [allocPub, allocPubVec, allocPubWord, PubWires.words, WWord.val, List.append_assoc]
  sound := ⟨fun _ _ => trivial⟩

theorem allocSlots_pub (w : Nat → Word) : ∀ (n : Nat) (s : SlabSt),
    (((allocSlots n).run s).2.pubIoRev.reverse).map w = (s.pubIoRev.reverse).map w ++ slotWords w ((allocSlots n).run s).1
  | 0, s => by simp [allocSlots, slotWords]
  | n + 1, s => by
    simp only [allocSlots, SlabM.run_bind, SlabM.run_pure]
    rw [allocSlots_pub w n, (allocPubVec_pubSound w 4).pub_map, (allocPubVec_pubSound w 4).pub_map, (allocPubVec_pubSound w 4).pub_map]
    simp [slotWords, List.append_assoc]

theorem allocSlots_length : ∀ (n : Nat) (s : SlabSt), ((allocSlots n).run s).1.length = n
  | 0, _ => rfl
  | n + 1, s => by simp [allocSlots, allocSlots_length n]

theorem constsM_sound (w : Nat → Word) : SlabSound w constsM (fun k => k.Are w) := by
  unfold constsM
  apply (allocPrivWord_sound w).step; intro zero _
  apply (assertEqConstW_sound w zero 0#64).step; intro _ h₀
  apply (allocPrivWord_sound w).step; intro one _
  apply (assertEqConstW_sound w one 1#64).step; intro _ h₁
  apply (allocPrivWord_sound w).step; intro full _
  apply (assertEqConstW_sound w full 256#64).step; intro _ h₂
  apply (allocPrivVec_sound w 4).step; intro none4 _
  apply (assertZeroVec_sound w none4).step; intro _ h₃
  exact SlabSound.pure w _ ⟨h₀, h₁, h₂, h₃⟩

/-- What the tick gives to an order of this side and limit. -/
def shareOf (c : Clear) (g : Bool) (tick : Word) : Nat := Order.share c ⟨g, 0#64, 0#64, tick, 0#64, [], [], [], [], []⟩

structure Asks.Ok (a : Asks) (w : Nat → Word) (p : PubWires) (g : Bool) : Prop where
  live : a.live.val w = 0#64 ∨ a.live.val w = BitVec.allOnes 64
  sell : a.sell.val w = maskOf g
  fill : a.live.val w = BitVec.allOnes 64 → (a.fill.val w).toNat = (a.qty.val w).toNat * shareOf (p.clear w) g (a.tick.val w)
  dead : a.live.val w = 0#64 → a.fill.val w = 0#64

theorem asksM_sound (w : Nat → Word) (p : PubWires) (k : Consts) (hk : k.Are w) : SlabSound w (asksM p k) (fun a => ∃ g, a.Ok w p g) := by
  unfold asksM
  apply (allocPrivWord_sound w).step; intro live _
  apply (allocPrivWord_sound w).step; intro sell _
  apply (allocPrivWord_sound w).step; intro inside _
  apply (allocPrivWord_sound w).step; intro margin _
  apply (allocPrivWord_sound w).step; intro outside _
  apply (allocPrivWord_sound w).step; intro qty _
  apply (allocPrivWord_sound w).step; intro tick _
  apply (assertBoolW_sound w live).step; intro _ hl
  apply (assertBoolW_sound w sell).step; intro _ hs
  apply (assertBoolW_sound w inside).step; intro _ hi
  apply (assertBoolW_sound w margin).step; intro _ hm
  apply (assertZeroWhenMaskZeroW_sound w live inside).step; intro _ li
  apply (assertZeroWhenMaskZeroW_sound w live margin).step; intro _ lm
  apply (emitRow_sound w _).step; intro _ row
  apply (selectMaskW_sound w sell p.tick tick).step; intro far ⟨_, f₁, f₀⟩
  apply (selectMaskW_sound w sell tick p.tick).step; intro near ⟨_, n₁, n₀⟩
  apply (addNoOverflowW_sound w far k.one).step; intro far1 hf
  apply (addNoOverflowW_sound w near k.one).step; intro near1 hn
  apply (assertGatedLeW_sound w inside near1 far).step; intro _ g₁
  apply (assertGatedLeW_sound w margin near far).step; intro _ g₂
  apply (assertGatedLeW_sound w margin far near).step; intro _ g₃
  apply (assertGatedLeW_sound w outside far1 near).step; intro _ g₄
  apply (selectMaskW_sound w sell p.kSell p.kBuy).step; intro ration ⟨_, r₁, r₀⟩
  apply (selectMaskW_sound w margin ration k.zero).step; intro some_ ⟨_, s₁, s₀⟩
  apply (selectMaskW_sound w inside k.full some_).step; intro share ⟨_, t₁, t₀⟩
  apply (mulW_sound w qty share).step; intro fill hfill
  apply SlabSound.pure
  rw [eqLin_sat_iff] at row
  simp only [eval_xor, WWord.eval_lin] at row
  rw [hk.one] at hf hn
  rw [hk.zero] at s₀
  rw [hk.full] at t₁
  have one : (1#64).toNat = 1 := rfl
  have full : (256#64).toNat = 256 := rfl
  have z : (0#64).toNat = 0 := rfl
  rw [one] at hf hn
  -- The share by the order of the two ticks.
  have key : live.val w = BitVec.allOnes 64 → (share.val w).toNat =
      if (near.val w).toNat < (far.val w).toNat then 256 else if (near.val w).toNat = (far.val w).toNat then (ration.val w).toNat else 0 := by
    intro l
    rcases hi with i | i
    · rw [t₀ i]
      rcases hm with m | m
      · have o : outside.val w = BitVec.allOnes 64 := by rw [row, l, i, m]; decide
        have := g₄ o
        rw [s₀ m, ite_eq_right (by omega), ite_eq_right (by omega), z]
      · have a := g₂ m
        have b := g₃ m
        rw [s₁ m, ite_eq_right (by omega), ite_eq_left (by omega)]
    · have := g₁ i
      rw [t₁ i, ite_eq_left (by omega), full]
  have none_ : live.val w = 0#64 → fill.val w = 0#64 := fun l => by
    rw [t₀ (li l), s₀ (lm l), z, Nat.mul_zero] at hfill
    exact BitVec.eq_of_toNat_eq hfill
  rcases hs with s | s
  · refine ⟨false, hl, s, fun l => ?_, none_⟩
    rw [hfill, key l, f₀ s, n₀ s, r₀ s]
    show _ = (qty.val w).toNat * (if (p.tick.val w).toNat < (tick.val w).toNat then 256
      else if (tick.val w).toNat = (p.tick.val w).toNat then (p.kBuy.val w).toNat else 0)
    congr 2
    by_cases h : (p.tick.val w).toNat = (tick.val w).toNat
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  · refine ⟨true, hl, s, fun l => ?_, none_⟩
    rw [hfill, key l, f₁ s, n₁ s, r₁ s]
    rfl

structure Sums.Are (t : Sums) (w : Nat → Word) (a b : Nat) : Prop where
  bought : (t.bought.val w).toNat = a
  sold : (t.sold.val w).toNat = b

theorem total_cons (f : Order → Nat) (o : Option Order) (l : List (Option Order)) : total f (o :: l) = total f [o] + total f l := by
  cases o <;> simp [total]

theorem slotM_sound (w : Nat → Word) (p : PubWires) (k : Consts) (hk : k.Are w) (s : SlotWires) (t : Sums) {x y : Nat} (ht : t.Are w x y) :
    SlabSound w (slotM p k s t) (fun t' => ∃ o, SlotOk (p.market w) (p.clear w) (s.vals w) o ∧
      t'.Are w (x + total (buys (p.clear w)) [o]) (y + total (sells (p.clear w)) [o])) := by
  unfold slotM
  apply (asksM_sound w p k hk).step; intro a ⟨g, ok⟩
  apply (allocPrivWord_sound w).step; intro amount _
  apply (allocPrivWord_sound w).step; intro collateral _
  apply (allocPrivWord_sound w).step; intro left _
  apply (allocPrivVec_sound w 4).step; intro owner _
  apply (allocPrivVec_sound w 3).step; intro saltIn _
  apply (allocPrivVec_sound w 4).step; intro moneyOwner _
  apply (allocPrivVec_sound w 4).step; intro goodsOwner _
  apply (allocPrivVec_sound w 3).step; intro saltOut _
  apply (selectMaskW_sound w a.sell p.size p.price).step; intro unitGives ⟨_, u₁, u₀⟩
  apply (selectMaskW_sound w a.sell p.price p.size).step; intro unitGets ⟨_, v₁, v₀⟩
  apply (mulW_sound w a.fill unitGives).step; intro spent hspent
  apply (mulW_sound w a.fill unitGets).step; intro got hgot
  apply (assertAddNoOverflowW_sound w spent left amount).step; intro _ hleft
  apply (selectMaskW_sound w a.sell got left).step; intro money ⟨_, m₁, m₀⟩
  apply (selectMaskW_sound w a.sell left got).step; intro goods ⟨_, d₁, d₀⟩
  apply (selectMaskVec_sound w a.sell p.goods p.money).step; intro asset ⟨a₁, a₀⟩
  apply (turboShake1BlockW_sound w termsTagBytes _ poolDomain).step; intro terms hterms
  apply (turboShake1BlockW_sound w flowTagBytes _ poolDomain).step; intro tag htag
  apply (turboShake1BlockW_sound w note5Tag _ poolDomain).step; intro cmIn hin
  apply (turboShake1BlockW_sound w note5Tag _ poolDomain).step; intro cmMoney hmoney
  apply (turboShake1BlockW_sound w note5Tag _ poolDomain).step; intro cmGoods hgoods
  apply (assertGatedEqVec_sound w a.live s.escrow cmIn).step; intro _ e₁
  apply (assertGatedEqVec_sound w a.live s.money cmMoney).step; intro _ e₂
  apply (assertGatedEqVec_sound w a.live s.goods cmGoods).step; intro _ e₃
  apply (assertZeroWhenMaskZeroVec_sound w a.live s.escrow).step; intro _ z₁
  apply (assertZeroWhenMaskZeroVec_sound w a.live s.money).step; intro _ z₂
  apply (assertZeroWhenMaskZeroVec_sound w a.live s.goods).step; intro _ z₃
  apply (selectMaskW_sound w a.sell k.zero a.fill).step; intro b ⟨_, b₁, b₀⟩
  apply (selectMaskW_sound w a.sell a.fill k.zero).step; intro o ⟨_, o₁, o₀⟩
  apply (addNoOverflowW_sound w t.bought b).step; intro bought hb
  apply (addNoOverflowW_sound w t.sold o).step; intro sold ho
  apply SlabSound.pure
  obtain ⟨q₁, q₂⟩ := ht
  simp only [WVec.vals_append, WVec.vals_ofSingle, turboShake1Block32_eq_hash32Lo] at hterms htag hin hmoney hgoods
  rw [hk.none4] at hmoney hgoods
  rw [hterms] at htag
  rw [htag] at hin
  rw [hk.zero] at b₁ o₀
  have z : (0#64).toNat = 0 := rfl
  have side := ok.sell
  rcases ok.live with l | l
  · -- Nobody is in the slot.
    refine ⟨none, by simp only [SlotOk, SlotWires.vals, z₁ l, z₂ l, z₃ l], ?_⟩
    have f := ok.dead l
    cases g with
    | false => rw [b₀ side, f, z] at hb; rw [o₀ side, z] at ho; constructor <;> simp only [total] <;> omega
    | true => rw [b₁ side, z] at hb; rw [o₁ side, f, z] at ho; constructor <;> simp only [total] <;> omega
  · let ord : Order := ⟨g, amount.val w, a.qty.val w, a.tick.val w, collateral.val w, owner.vals w, saltIn.vals w, moneyOwner.vals w, goodsOwner.vals w,
      saltOut.vals w⟩
    have fill : (a.fill.val w).toNat = ord.fill (p.clear w) := ok.fill l
    have shaped : ord.Shaped := ⟨owner.vals_length w, saltIn.vals_length w, moneyOwner.vals_length w, goodsOwner.vals_length w, saltOut.vals_length w⟩
    refine ⟨some ord, ⟨shaped, ?_, money.val w, goods.val w, ?_, ?_, ?_⟩, ?_⟩
    · show ord.spent _ ≤ (amount.val w).toNat
      unfold Order.spent
      rw [← fill]
      cases g with
      | false => rw [u₀ side] at hspent; simp only [ord, PubWires.clear, Bool.false_eq_true, ite_false]; omega
      | true => rw [u₁ side] at hspent; simp only [ord, PubWires.clear, ite_true]; omega
    · unfold Order.mint Order.got Order.spent
      rw [← fill]
      cases g with
      | false => rw [u₀ side] at hspent; rw [m₀ side]; simp only [ord, PubWires.clear, Bool.false_eq_true, ite_false]; omega
      | true => rw [v₁ side] at hgot; rw [m₁ side]; simp only [ord, PubWires.clear, ite_true]; omega
    · unfold Order.mint Order.got Order.spent
      rw [← fill]
      cases g with
      | false => rw [v₀ side] at hgot; rw [d₀ side]; simp only [ord, PubWires.clear, Bool.false_eq_true, ite_false]; omega
      | true => rw [u₁ side] at hspent; rw [d₁ side]; simp only [ord, PubWires.clear, ite_true]; omega
    · have as : asset.vals w = (p.market w).pick g := by
        cases g with
        | false => exact a₀ side
        | true => exact a₁ side
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show s.escrow.vals w = _
        rw [e₁ l, hin, as, side]
        simp only [Order.note, Order.flowTag, Order.terms, Order.termWords, note5Commit, note5Words, ord, PubWires.market, List.append_assoc,
          List.cons_append, List.nil_append]
      · show s.money.vals w = _
        rw [e₂ l, hmoney]
        simp only [Order.moneyNote, note5Commit, note5Words, ord, PubWires.market, List.append_assoc]
      · show s.goods.vals w = _
        rw [e₃ l, hgoods]
        simp only [Order.goodsNote, note5Commit, note5Words, ord, PubWires.market, List.append_assoc]
    · cases g with
      | false =>
        rw [b₀ side] at hb; rw [o₀ side, z] at ho
        constructor
        · simp only [total, buys, ord, Bool.false_eq_true, ite_false]; show _ = x + (ord.fill _ + 0); omega
        · simp only [total, sells, ord, Bool.false_eq_true, ite_false]; omega
      | true =>
        rw [b₁ side, z] at hb; rw [o₁ side] at ho
        constructor
        · simp only [total, buys, ord, ite_true]; omega
        · simp only [total, sells, ord, ite_true]; show _ = y + (ord.fill _ + 0); omega

theorem slotsM_sound (w : Nat → Word) (p : PubWires) (k : Consts) (hk : k.Are w) : ∀ (l : List SlotWires) (t : Sums) {x y : Nat}, t.Are w x y →
    SlabSound w (slotsM p k l t) (fun t' => ∃ os, Each (SlotOk (p.market w) (p.clear w)) (l.map fun s => s.vals w) os ∧
      t'.Are w (x + total (buys (p.clear w)) os) (y + total (sells (p.clear w)) os))
  | [], t, x, y, ht => SlabSound.pure w _ ⟨[], .nil, ht⟩
  | s :: l, t, x, y, ht => by
    unfold slotsM
    apply (slotM_sound w p k hk s t ht).step; intro t' ⟨o, h, ht'⟩
    refine (slotsM_sound w p k hk l t' ht').weaken fun t'' ⟨os, h', hs⟩ => ⟨o :: os, .cons h h', ?_⟩
    rw [total_cons (buys _), total_cons (sells _), ← Nat.add_assoc, ← Nat.add_assoc]
    exact hs

theorem bodyM_sound (w : Nat → Word) (p : PubWires) (slots : List SlotWires) : SlabSound w (bodyM p slots) (fun _ => ∃ os,
    SettleOk (p.market w) (p.clear w) ⟨p.into.val w, p.out.val w⟩ (slots.map fun s => s.vals w) os) := by
  unfold bodyM
  apply (constsM_sound w).step; intro k hk
  have h0 : (k.zero.val w).toNat = 0 := by rw [hk.zero]; rfl
  apply (slotsM_sound w p k hk slots ⟨k.zero, k.zero⟩ (x := 0) (y := 0) ⟨h0, h0⟩).step; intro t ⟨os, each, ht⟩
  apply (addNoOverflowW_sound w t.bought p.out).step; intro l hl
  refine (assertAddNoOverflowW_sound w t.sold p.into l).weaken fun _ h => ⟨os, each, ?_⟩
  have a := ht.bought
  have b := ht.sold
  show _ + (p.out.val w).toNat = _ + (p.into.val w).toNat
  omega

theorem settleM_sound (w : Nat → Word) (n : Nat) : SlabSoundPub w (settleM n) (fun x => x.1.words w ++ slotWords w x.2) (fun x => ∃ os,
    SettleOk (x.1.market w) (x.1.clear w) ⟨x.1.into.val w, x.1.out.val w⟩ (x.2.map fun s => s.vals w) os) := by
  unfold settleM
  refine (allocPub_sound w).step_pub (pub₂ := fun _ x => slotWords w x.2) ?_ ?_ ?_
  · intro p s
    simp only [SlabM.run_bind, SlabM.run_pure, bodyM_pub]
    exact allocSlots_pub w n s
  · intro p s; simp only [SlabM.run_bind, SlabM.run_pure]
  · intro p _
    apply (show SlabSound w (allocSlots n) (fun _ => True) from ⟨fun _ _ => trivial⟩).step
    intro slots _
    apply (bodyM_sound w p slots).step
    intro _ h
    exact SlabSound.pure w _ h

/-- The public words, in order. -/
def publics (m : Market) (c : Clear) (d : Border) (slots : List Slot) : List Word :=
  m.venue ++ m.money ++ m.goods ++ [c.tick, c.price, c.size, c.kBuy, c.kSell, d.into, d.out] ++ slots.flatMap fun s => s.1 ++ s.2.1 ++ s.2.2

def Slot.Shaped (s : Slot) : Prop := s.1.length = 4 ∧ s.2.1.length = 4 ∧ s.2.2.length = 4

theorem slots_inj : ∀ {l m : List Slot}, l.length = m.length → (∀ s ∈ l, Slot.Shaped s) → (∀ s ∈ m, Slot.Shaped s) →
    (l.flatMap fun s => s.1 ++ s.2.1 ++ s.2.2) = (m.flatMap fun s => s.1 ++ s.2.1 ++ s.2.2) → l = m
  | [], [], _, _, _, _ => rfl
  | s :: l, t :: m, len, hl, hm, h => by
    have ⟨a₁, a₂, a₃⟩ := hl s List.mem_cons_self
    have ⟨b₁, b₂, b₃⟩ := hm t List.mem_cons_self
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨e₁, h⟩ := List.append_inj h (a₁.trans b₁.symm)
    obtain ⟨e₂, h⟩ := List.append_inj h (a₂.trans b₂.symm)
    obtain ⟨e₃, h⟩ := List.append_inj h (a₃.trans b₃.symm)
    rw [slots_inj (Nat.succ.inj len) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (fun x hx => hm x (List.mem_cons_of_mem _ hx))
      (by simpa only [List.append_assoc] using h), Prod.ext e₁ (Prod.ext e₂ e₃)]

/-- **A satisfying trace is a settlement.** No hash is assumed anything of. -/
theorem settleCircuit_sound {n : Nat} {m : Market} {c : Clear} {d : Border} {slots : List Slot} (hm : m.Shaped) (hn : slots.length = n)
    (hs : ∀ s ∈ slots, Slot.Shaped s) {w : Nat → Word} (sat : (settleCircuit n).Sat (publics m c d slots) w) : ∃ os, SettleOk m c d slots os := by
  obtain ⟨hio, os, ok⟩ := SlabM.run_sound (settleM_sound w n) sat
  generalize hx : ((settleM n).run SlabSt.empty).1 = x at hio ok
  have len : x.2.length = n := by
    rw [← hx]; simp only [settleM, SlabM.run_bind, SlabM.run_pure]; exact allocSlots_length n _
  simp only [publics, PubWires.words, List.append_assoc] at hio
  obtain ⟨e₁, hio⟩ := List.append_inj hio (by simp [hm.venue])
  obtain ⟨e₂, hio⟩ := List.append_inj hio (by simp [hm.money])
  obtain ⟨e₃, hio⟩ := List.append_inj hio (by simp [hm.goods])
  obtain ⟨e₄, hio⟩ := List.append_inj hio rfl
  simp only [List.cons.injEq, and_true] at e₄
  obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇⟩ := e₄
  have e₅ : slots = x.2.map fun s => s.vals w := by
    refine slots_inj (by simp [hn, len]) hs ?_ ?_
    · intro s m; obtain ⟨v, _, rfl⟩ := List.mem_map.1 m; exact ⟨v.escrow.vals_length w, v.money.vals_length w, v.goods.vals_length w⟩
    · simpa only [slotWords, SlotWires.vals, List.flatMap_map, List.append_assoc] using hio
  obtain ⟨mv, mm, mg⟩ := m; obtain ⟨ct, cp, cs, cb, ck⟩ := c; obtain ⟨di, dout⟩ := d
  simp only at e₁ e₂ e₃ q₁ q₂ q₃ q₄ q₅ q₆ q₇
  subst e₁ e₂ e₃ q₁ q₂ q₃ q₄ q₅ q₆ q₇ e₅
  exact ⟨os, ok⟩

/-! ## What a keeper cannot do -/

/-- What is hashed to commit to an order. -/
def Order.queries (m : Market) (o : Order) : List SpongeQuery :=
  [(termsTagBytes, o.termWords), (flowTagBytes, m.venue ++ o.terms ++ [o.collateral]),
   (note5Tag, note5Words (m.pick o.sell) o.amount o.owner (o.flowTag m) o.saltIn)]

theorem Order.termWords_length {o : Order} (h : o.Shaped) : o.termWords.length = 14 := by
  simp [Order.termWords, h.moneyOwner, h.goodsOwner, h.saltOut]

theorem maskOf_inj {a b : Bool} (h : maskOf a = maskOf b) : a = b := by
  revert h; cases a <;> cases b <;> decide

/-- **One escrow note, one order**: another with the same commitment is the same, or two of the blocks they hash collide. -/
theorem Order.note_inj {m : Market} (hm : m.Shaped) {i j : Order} (hi : i.Shaped) (hj : j.Shaped) (h : i.note m = j.note m) :
    i = j ∨ TraceCollision (i.queries m ++ j.queries m) := by
  have pl : ∀ b, (m.pick b).length = 4 := fun b => by cases b <;> simp [Market.pick, hm.money, hm.goods]
  have tagLen : termsTagBytes.length = 11 := rfl
  have flowLen : flowTagBytes.length = 11 := rfl
  by_cases same : ((m.pick i.sell, i.amount, i.owner, i.flowTag m, i.saltIn) : List Word × Word × List Word × List Word × List Word) =
      (m.pick j.sell, j.amount, j.owner, j.flowTag m, j.saltIn)
  · simp only [Prod.mk.injEq] at same
    obtain ⟨_, ea, eo, et, es⟩ := same
    by_cases inner : m.venue ++ i.terms ++ [i.collateral] = m.venue ++ j.terms ++ [j.collateral]
    · obtain ⟨inner, ec⟩ := List.append_inj inner (by simp [Order.terms, hash32Lo])
      have ed := (List.append_inj inner rfl).2
      have ec : i.collateral = j.collateral := by simpa using ec
      by_cases terms : i.termWords = j.termWords
      · unfold Order.termWords at terms
        obtain ⟨t, el⟩ := List.append_inj terms (by simp [hi.moneyOwner, hi.goodsOwner, hi.saltOut, hj.moneyOwner, hj.goodsOwner, hj.saltOut])
        obtain ⟨t, eu⟩ := List.append_inj t (by simp [hi.moneyOwner, hi.goodsOwner, hj.moneyOwner, hj.goodsOwner])
        obtain ⟨em, eg⟩ := List.append_inj t (hi.moneyOwner.trans hj.moneyOwner.symm)
        simp only [List.cons.injEq, and_true] at el
        obtain ⟨esell, etick, eqty⟩ := el
        have esell := maskOf_inj esell
        left
        cases i; cases j
        simp only [Order.mk.injEq]
        exact ⟨esell, ea, eqty, etick, ec, eo, es, em, eg, eu⟩
      · have li := i.termWords_length hi
        have lj := j.termWords_length hj
        refine .inr ((TraceCollision.pair (tag := termsTagBytes) (by omega) (by omega) terms ed).mono fun q hq => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp [Order.queries]
    · have li : (m.venue ++ i.terms ++ [i.collateral]).length = 9 := by simp [hm.venue, Order.terms, hash32Lo]
      have lj : (m.venue ++ j.terms ++ [j.collateral]).length = 9 := by simp [hm.venue, Order.terms, hash32Lo]
      refine .inr ((TraceCollision.pair (tag := flowTagBytes) (by omega) (by omega) inner et).mono fun q hq => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp [Order.queries]
  · refine .inr ((pool5_distinct_note_openings_collision _ _ _ _ _ _ _ _ _ _ (pl _) hi.owner rfl hi.saltIn (pl _) hj.owner rfl hj.saltIn h same).mono
      fun q hq => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp [Order.queries]

theorem Each.left {A B : Type} {P : A → B → Prop} {a : A} : ∀ {l : List A} {m : List B}, Each P l m → a ∈ l → ∃ b ∈ m, P a b
  | _, _, .cons h t, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, h'⟩ := Each.left t hm; exact ⟨b, List.mem_cons_of_mem _ hb, h'⟩

/-- An opening of a note. -/
structure Opened where
  asset : List Word
  amount : Word
  owner : List Word
  tag : List Word
  salt : List Word

structure Opened.Shaped (n : Opened) : Prop where
  asset : n.asset.length = 4
  owner : n.owner.length = 4
  tag : n.tag.length = 4
  salt : n.salt.length = 3

def Opened.commit (n : Opened) : List Word := note5Commit n.asset n.amount n.owner n.tag n.salt
def Opened.query (n : Opened) : SpongeQuery := (note5Tag, note5Words n.asset n.amount n.owner n.tag n.salt)

/-- The notes an order is paid by, for the amounts of the rule. -/
def Order.paidMoney (m : Market) (c : Clear) (o : Order) : Opened :=
  ⟨m.money, BitVec.ofNat 64 (o.mint c).1, o.moneyOwner, List.replicate 4 0#64, o.saltOut⟩
def Order.paidGoods (m : Market) (c : Clear) (o : Order) : Opened :=
  ⟨m.goods, BitVec.ofNat 64 (o.mint c).2, o.goodsOwner, List.replicate 4 0#64, o.saltOut⟩

theorem Opened.commit_inj {a b : Opened} (ha : a.Shaped) (hb : b.Shaped) (h : a.commit = b.commit) : a = b ∨ TraceCollision [a.query, b.query] := by
  by_cases e : ((a.asset, a.amount, a.owner, a.tag, a.salt) : List Word × Word × List Word × List Word × List Word) =
      (b.asset, b.amount, b.owner, b.tag, b.salt)
  · left; cases a; cases b; simp only [Prod.mk.injEq] at e; simpa using e
  · exact .inr (pool5_distinct_note_openings_collision _ _ _ _ _ _ _ _ _ _ ha.asset ha.owner ha.tag ha.salt hb.asset hb.owner hb.tag hb.salt h e)

/-- **A keeper has no authority over what it settles.** Whatever trace it finds for public words in which the escrow note of `o` has the notes
`x` and `y` beside it, these are the notes of `o` for the amounts of the rule, and an opening of either with another owner, amount, asset, tag or
salt is a collision of two blocks named here. Otherwise the escrow's own commitment is zero, or two of the blocks hashed for `o` and for another order collide. -/
theorem keeper_zero_theft_authority {n : Nat} {m : Market} {c : Clear} {d : Border} {slots : List Slot} (hm : m.Shaped) (hn : slots.length = n)
    (hs : ∀ s ∈ slots, Slot.Shaped s) {w : Nat → Word} (sat : (settleCircuit n).Sat (publics m c d slots) w) {o : Order} (ho : o.Shaped)
    {x y : List Word} (mem : (o.note m, x, y) ∈ slots) :
    (x = (o.paidMoney m c).commit ∧ y = (o.paidGoods m c).commit ∧
      (∀ z : Opened, z.Shaped → z.commit = x → z = o.paidMoney m c ∨ TraceCollision [z.query, (o.paidMoney m c).query]) ∧
      (∀ z : Opened, z.Shaped → z.commit = y → z = o.paidGoods m c ∨ TraceCollision [z.query, (o.paidGoods m c).query])) ∨
    o.note m = none4 ∨ ∃ j : Order, TraceCollision (o.queries m ++ j.queries m) := by
  obtain ⟨os, ok⟩ := settleCircuit_sound hm hn hs sat
  obtain ⟨f, _, h⟩ := Each.left ok.each mem
  cases f with
  | none => exact .inr (.inl (Prod.mk.inj h).1)
  | some j =>
    obtain ⟨hj, _, a, b, ha, hb, e⟩ := h
    obtain ⟨e₁, e⟩ := Prod.mk.inj e
    obtain ⟨e₂, e₃⟩ := Prod.mk.inj e
    rcases Order.note_inj hm ho hj e₁ with rfl | t
    · have a' : a = BitVec.ofNat 64 (o.mint c).1 := by rw [← ha, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have b' : b = BitVec.ofNat 64 (o.mint c).2 := by rw [← hb, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      subst a' b' e₂ e₃
      exact .inl ⟨rfl, rfl, fun z hz h => Opened.commit_inj hz ⟨hm.money, ho.moneyOwner, rfl, ho.saltOut⟩ h,
        fun z hz h => Opened.commit_inj hz ⟨hm.goods, ho.goodsOwner, rfl, ho.saltOut⟩ h⟩
    · exact .inr (.inr ⟨j, t⟩)

/-! ## What an observer sees of who was filled -/

/-- The slot of an order in the block that clears at `c`. -/
def Order.slot (m : Market) (c : Clear) (o : Order) : Slot := (o.note m, (o.paidMoney m c).commit, (o.paidGoods m c).commit)

/-- Equal-size lists give equal public shapes, independently of their fills. -/
theorem uniform_two_note_batch_shape (m m' : Market) (c c' : Clear) (d d' : Border) (hm : m.Shaped) (hm' : m'.Shaped) (l l' : List Order)
    (B : Nat) (h : l.length = B) (h' : l'.length = B) :
    (∀ o ∈ l, Slot.Shaped (o.slot m c)) ∧
    ((l.map (Order.slot m c)).flatMap fun s => [s.2.1, s.2.2]).length = 2 * B ∧
    ((l.map (Order.slot m c)).map fun s => (s.1.length, s.2.1.length, s.2.2.length)) =
      ((l'.map (Order.slot m' c')).map fun s => (s.1.length, s.2.1.length, s.2.2.length)) ∧
    (publics m c d (l.map (Order.slot m c))).length = (publics m' c' d' (l'.map (Order.slot m' c'))).length := by
  have shape : ∀ (m : Market) (c : Clear) (o : Order), Slot.Shaped (o.slot m c) := fun _ _ _ => ⟨rfl, rfl, rfl⟩
  have words : ∀ (m : Market) (c : Clear) (l : List Order),
      ((l.map (Order.slot m c)).flatMap fun s => s.1 ++ s.2.1 ++ s.2.2).length = 12 * l.length := by
    intro m c l
    induction l with
    | nil => rfl
    | cons o l ih =>
      obtain ⟨a, b, e⟩ := shape m c o
      simp only [List.map_cons, List.flatMap_cons, List.length_append, ih, a, b, e, List.length_cons]; omega
  have pairs : ∀ l : List Order, ((l.map (Order.slot m c)).flatMap fun s => [s.2.1, s.2.2]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons o l ih => simp only [List.map_cons, List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]; omega
  refine ⟨fun o _ => shape m c o, by rw [pairs, h], ?_, ?_⟩
  · simp only [List.map_map]
    have const : ∀ (m : Market) (c : Clear) (l : List Order),
        l.map ((fun s : Slot => (s.1.length, s.2.1.length, s.2.2.length)) ∘ Order.slot m c) = List.replicate l.length (4, 4, 4) := by
      intro m c l
      induction l with
      | nil => rfl
      | cons o l ih => rw [List.map_cons, ih]; rfl
    rw [const, const, h, h']
  · simp only [publics, List.length_append, words, hm.venue, hm.money, hm.goods, hm'.venue, hm'.money, hm'.goods, h, h', List.length_cons, List.length_nil]

/-- A clearing step appends one settlement to the block history. The tick clears
the aggregate and the slots settle the given orders without padding. -/
inductive ClearingStep (m : Market) (c : Clear) (d : Border) (orders : List Order)
    (before : List (List Word)) : List (List Word) → Prop where
  | post {tick : Fin 128} {slots : List Slot}
      (atTick : c.tick.toNat = tick.val) (clears : Clears (sumSchedules (orders.map Order.schedule)) tick)
      (ok : SettleOk m c d slots (orders.map some)) :
      ClearingStep m c d orders before (before ++ [publics m c d slots])

/-- Recover the actual sequence of output pairs from the settlement relation. -/
theorem slots_of_orders {m : Market} {c : Clear} {l : List Order} {slots : List Slot}
    (ok : Each (SlotOk m c) slots (l.map some)) : slots = l.map (Order.slot m c) := by
  induction l generalizing slots with
  | nil => cases ok; rfl
  | cons o l ih =>
    cases ok with
    | cons h tail =>
      obtain ⟨_, _, a, b, ha, hb, rfl⟩ := h
      have ea : a = BitVec.ofNat 64 (o.mint c).1 := by rw [← ha, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have eb : b = BitVec.ofNat 64 (o.mint c).2 := by rw [← hb, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [ea, eb, ih tail]
      rfl

/-- At height h the block serializes all slots. Slot i contains the escrow
commitment and both output commitments of order i. -/
def PlacedAt (chain : List (List Word)) (h : Nat) (m : Market) (c : Clear) (d : Border) (l : List Order) : Prop :=
  ∃ slots : List Slot, chain[h]? = some (publics m c d slots) ∧ slots = l.map (Order.slot m c) ∧
    ∀ (i : Nat) (o : Order), l[i]? = some o → slots[i]? = some (o.note m, (o.paidMoney m c).commit, (o.paidGoods m c).commit)

theorem ClearingStep.placed {m c d l before after} (step : ClearingStep m c d l before after) :
    PlacedAt after before.length m c d l := by
  cases step with
  | post _ _ ok =>
    refine ⟨_, ?_, slots_of_orders ok.each, ?_⟩
    · simp
    · intro i o e
      rw [slots_of_orders ok.each, List.getElem?_map, e]
      rfl

/-- Extract the twelve words of a slot from the published block. The first
nineteen words identify the market, clearing parameters and border. -/
theorem PlacedAt.words {chain h m c d l} (posted : PlacedAt chain h m c d l) (hm : m.Shaped)
    {i : Nat} {o : Order} (atIndex : l[i]? = some o) :
    (chain[h]?.map fun block => (block.drop (19 + 12 * i)).take 12) =
      some (o.note m ++ (o.paidMoney m c).commit ++ (o.paidGoods m c).commit) := by
  obtain ⟨slots, published, rfl, byIndex⟩ := posted
  have header : (m.venue ++ m.money ++ m.goods ++
      [c.tick, c.price, c.size, c.kBuy, c.kSell, d.into, d.out]).length = 19 := by
    simp [hm.venue, hm.money, hm.goods]
  rw [published, Option.map_some, publics, ← List.drop_drop, List.drop_left' header]
  apply congrArg some
  let pack (s : Slot) := s.1 ++ s.2.1 ++ s.2.2
  have width : ∀ x : Order, (pack (x.slot m c)).length = 12 := by
    intro x
    unfold pack
    rw [List.length_append, List.length_append]
    rfl
  change (((l.map (Order.slot m c)).flatMap pack).drop (12 * i)).take 12 = pack (o.slot m c)
  clear published byIndex
  induction l generalizing i with
  | nil => simp at atIndex
  | cons x l ih =>
    rw [List.map_cons, List.flatMap_cons]
    cases i with
    | zero =>
      obtain rfl := Option.some.inj atIndex
      rw [Nat.mul_zero, List.drop_zero, List.take_left' (width _)]
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (width _)]
      exact ih atIndex

/-- Given clearing steps at equal heights, the placements of the two outputs
coincide in height and slot across both batches. Scheduling a clearing step
and hiding the contents of commitments are separate questions. -/
theorem uniform_two_note_batch_timing_hiding {m m' : Market} {c c' : Clear} {d d' : Border}
    {l l' : List Order} {a b a' b' : List (List Word)} (hm : m.Shaped) (hm' : m'.Shaped)
    (x : ClearingStep m c d l a b) (y : ClearingStep m' c' d' l' a' b')
    (height : a.length = a'.length) (size : l.length = l'.length) :
    PlacedAt b a.length m c d l ∧ PlacedAt b' a.length m' c' d' l' ∧
    (b[a.length]?.map List.length) = (b'[a.length]?.map List.length) ∧
    ((l.map (Order.slot m c)).flatMap fun s => [s.2.1, s.2.2]).length = 2 * l.length := by
  have yp : PlacedAt b' a.length m' c' d' l' := height.symm ▸ y.placed
  obtain ⟨_, pairs, _, words⟩ := uniform_two_note_batch_shape m m' c c' d d' hm hm' l l' l.length rfl size.symm
  refine ⟨x.placed, yp, ?_, pairs⟩
  obtain ⟨_, e, rfl, _⟩ := x.placed
  obtain ⟨_, e', rfl, _⟩ := yp
  simp [e, e', words]

/-! ## The circuit that is proved -/

/-- `settleCircuit n` without the words that are linear in others, and for each of its words the word of `settleCircuit n` it is. -/
def settleKey (n : Nat) : Option (SlabCircuit × Array Nat) :=
  match Dsig.Compiler.SlabLinElim.elimCompact [] ⟨settleCircuit n, []⟩ with
  | some (c, kept) => if c.calls.isEmpty then some (c.base, kept) else none
  | none => none

theorem settleKey_spec {n : Nat} {key : SlabCircuit} {kept : Array Nat} (h : settleKey n = some (key, kept)) :
    Dsig.Compiler.SlabLinElim.elimCompact [] ⟨settleCircuit n, []⟩ = some (⟨key, []⟩, kept) := by
  unfold settleKey at h
  split at h
  · next c k e =>
    split at h
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨base, calls⟩ := c
      obtain rfl : calls = [] := by simpa using hc
      exact e
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem settleKey_sound {n : Nat} {key : SlabCircuit} {kept : Array Nat} (h : settleKey n = some (key, kept)) {pubIo : List Word} {w : Nat → Word}
    (sat : key.Sat pubIo w) : ∃ v, (settleCircuit n).Sat pubIo v :=
  ⟨_, (Dsig.Compiler.SlabLinElim.elimCompact_sound (settleKey_spec h) pubIo w ⟨sat, by simp⟩).1⟩

/-- A trace of `settleCircuit`, read at the kept words, satisfies the key: what the prover does. -/
theorem settleKey_complete {n : Nat} {key : SlabCircuit} {kept : Array Nat} (h : settleKey n = some (key, kept)) {pubIo : List Word}
    {w : Nat → Word} (sat : (settleCircuit n).Sat pubIo w) : key.Sat pubIo fun k => w (kept.getD k 0) :=
  (Dsig.Compiler.SlabLinElim.elimCompact_complete (settleKey_spec h) pubIo w ⟨sat, by simp⟩).1

/-- **An accepted key's trace is a settlement.** -/
theorem settleKey_settles {n : Nat} {key : SlabCircuit} {kept : Array Nat} (h : settleKey n = some (key, kept)) {m : Market} {c : Clear} {d : Border}
    {slots : List Slot} (hm : m.Shaped) (hn : slots.length = n) (hs : ∀ s ∈ slots, Slot.Shaped s) {w : Nat → Word}
    (sat : key.Sat (publics m c d slots) w) : ∃ os, SettleOk m c d slots os :=
  let ⟨_, v⟩ := settleKey_sound h sat
  settleCircuit_sound hm hn hs v

/-! ## An example -/

namespace Example

def owner (n : Nat) : List Word := List.replicate 4 (BitVec.ofNat 64 n)
def market : Market := ⟨owner 9, owner 0, owner 7⟩
def order (sell : Bool) (amount qty tick n : Nat) : Order :=
  ⟨sell, .ofNat 64 amount, .ofNat 64 qty, .ofNat 64 tick, 2560#64, owner n, List.replicate 3 0#64, owner n, owner n, List.replicate 3 0#64⟩
/-- Two lots wanted at 70 or less, one of them at 60 or less, two offered at 50 or more, one wanted at 40. At 60 the second gets half. -/
def orders : List Order := [order false 2560 1 70 1, order false 5120 2 60 2, order true 5120 2 50 3, order false 2560 1 40 4]
def clear : Clear := ⟨60#64, 10#64, 10#64, 128#64, 256#64⟩

/-- The first is filled, the second in part, the third sells all it has, and the fourth has its money back; nothing crosses the border. -/
theorem settles : SettleOk market clear ⟨0#64, 0#64⟩ (orders.map (Order.slot market clear)) (orders.map some) ∧
    orders.map (Order.mint clear) = [(0, 2560), (2560, 2560), (5120, 0), (2560, 0)] := by
  have one : ∀ o ∈ orders, SlotOk market clear (o.slot market clear) (some o) := by
    intro o h
    refine ⟨?_, ?_, _, _, ?_, ?_, rfl⟩ <;> simp only [orders, List.mem_cons, List.not_mem_nil, or_false] at h <;> rcases h with rfl | rfl | rfl | rfl
    all_goals first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | decide
  refine ⟨⟨?_, by decide⟩, by decide⟩
  have all : ∀ l : List Order, (∀ o ∈ l, SlotOk market clear (o.slot market clear) (some o)) →
      Each (SlotOk market clear) (l.map (Order.slot market clear)) (l.map some) := by
    intro l
    induction l with
    | nil => intro _; exact .nil
    | cons o l ih => intro h; exact .cons (h o List.mem_cons_self) (ih fun o m => h o (List.mem_cons_of_mem _ m))
  exact all orders one

/-- All four orders, including the refund, can settle in the clearing block.
Delaying the same words by one block preserves their length but loses that placement. -/
#tooth clearing_refuses_delayed_batch :
    let d : Border := ⟨0#64, 0#64⟩
    let block := publics market clear d (orders.map (Order.slot market clear))
    ClearingStep market clear d orders [] [block] ∧
    ¬ PlacedAt [[], block] 0 market clear d orders := by
  intro d block
  refine ⟨.post (tick := ⟨60, by decide⟩) rfl ?_ settles.1, ?_⟩
  · unfold Clears
    constructor <;> decide +kernel
  · rintro ⟨slots, e, _⟩
    have h := congrArg List.length (Option.some.inj (show some [] = some (publics market clear d slots) from e))
    simp only [publics, List.length_append, List.length_nil, List.length_cons] at h
    omega

end Example

end PanZk.Pool.FlowKeeperSettle

#assert_std_axioms
  PanZk.Pool.FlowKeeperSettle.exact_fill_or_full_refund_conservation
  PanZk.Pool.FlowKeeperSettle.SettleOk.conserves
  PanZk.Pool.FlowKeeperSettle.keeper_zero_theft_authority
  PanZk.Pool.FlowKeeperSettle.PlacedAt.words
  PanZk.Pool.FlowKeeperSettle.slots_of_orders PanZk.Pool.FlowKeeperSettle.ClearingStep.placed
  PanZk.Pool.FlowKeeperSettle.uniform_two_note_batch_shape PanZk.Pool.FlowKeeperSettle.uniform_two_note_batch_timing_hiding
  PanZk.Pool.FlowKeeperSettle.settleCircuit_sound
  PanZk.Pool.FlowKeeperSettle.settleKey_settles
  PanZk.Pool.FlowKeeperSettle.settleKey_complete
  PanZk.Pool.FlowKeeperSettle.Order.note_inj
  PanZk.Pool.FlowKeeperSettle.Order.funded
  PanZk.Pool.FlowKeeperSettle.bought_of_aggregate
  PanZk.Pool.FlowKeeperSettle.sold_of_aggregate
  PanZk.Pool.FlowKeeperSettle.clearing_tick_exists
  PanZk.Pool.FlowKeeperSettle.clears_most
  PanZk.Pool.FlowKeeperSettle.Example.clearing_refuses_delayed_batch
  PanZk.Pool.FlowKeeperSettle.Example.settles
