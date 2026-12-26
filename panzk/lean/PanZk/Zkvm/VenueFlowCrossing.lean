-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.FlowReserve

/-!
# A batch's residual crosses with a self-funding venue

The orders of a flow curve's batch trade with each other at one price. The grains that they do not have of each other cross with a
venue outside of them (`PanZk.Pool.FlowReserve`). Here that venue is a self-funding one (`PanZk.Zkvm.AutopoieticVenue`): its ladder
buys whole lots back or sells them, or its dealer fills out of its own book, and the fill is one trade of the venue's with its fee.

The fee is over and above what the ladder or the dealer takes (`raw`). It is cut into the part for a lighter circuit, the part for
batches in time, and the rest for the shares; whoever brings the batch has some of the first two back. So:

* `fee_is_somebodys`: the venue's three pots after the trade, and what came back, are the pots before and the fee. Nothing of it is lost
  and nothing is made.
* `back_lt_fee`: what comes back is less than the fee wherever the shares have a part of it, so a batch that trades with the venue to have
  its own fee back loses by it.
* `sale_of_a_batch_conserves`, `purchase_of_a_batch_conserves`: a batch with its crossing makes no lamports and no tokens. What the orders'
  account gave is what the ladder or the dealer took, what the pots gained, and of a purchase what its whole lots did not take, which is
  the proposer's; the orders' notes and the reserve after are the reserve before and what the venue gave (`FlowReserve.settle`). They hold for any `cap` on what the reserve gives. The node's is zero here: only
  the public pool is helped out of the reserve, and a venue pays the batch's price in full.
* `most_is_one`: a purchase takes as many lots as its lamports pay for. Where what the venue takes grows with the number, there is one
  such number: whoever makes a batch and whoever checks it find the same.
* `better_ge`, `better_first`: of the ladder's fill and the dealer's the one that pays the orders more is taken, and the ladder's where
  they pay alike.
* `premises_of_a_purchase`, `premises_of_a_sale`: the premises hold together, with the batch and the venues of the tests.

Rust: `panzk_zkvm::solana_squared::autopoietic_venue::{AutopoieticVenue::flow_fill, FlowFill}`, and in the node
`markets::venue_for_flow_ask` and `book.rs` `pay_flow`.
-/

namespace PanZk.Zkvm.VenueFlowCrossing

set_option autoImplicit false

open PanZk.Pool.FlowReserve (settle settle_conserves)

/-! ## The fee and its parts -/

/-- A trade's fee: the part for a lighter circuit, the part for batches in time, and what whoever brings the batch has back. The rest is
the shares'. Rust `AutopoieticVenue::split`. -/
structure Split where
  fee : Nat
  compile : Nat
  keeper : Nat
  back : Nat
  parts : compile + keeper ≤ fee
  returned : back ≤ compile + keeper

/-- What the shares have of a fee. -/
def Split.shares (s : Split) : Nat := s.fee - s.compile - s.keeper

/-- The venue's lamports beside its reserves: the fees that its shares earned, the bounty for a lighter circuit, and the pot for batches
in time. -/
structure Pots where
  feePot : Nat
  bounty : Nat
  keeperPot : Nat
  deriving DecidableEq

/-- All three. -/
def Pots.all (p : Pots) : Nat := p.feePot + p.bounty + p.keeperPot

/-- The pots after a trade with the fee `s`. What comes back is out of the pot for batches, with this trade's part in it. -/
def Pots.after (p : Pots) (s : Split) : Option Pots :=
  if s.back ≤ p.keeperPot + s.keeper then
    some ⟨p.feePot + s.shares, p.bounty + s.compile, p.keeperPot + s.keeper - s.back⟩
  else none

theorem after_spec {p q : Pots} {s : Split} (h : p.after s = some q) :
    s.back ≤ p.keeperPot + s.keeper ∧ q = ⟨p.feePot + s.shares, p.bounty + s.compile, p.keeperPot + s.keeper - s.back⟩ := by
  unfold Pots.after at h
  by_cases c : s.back ≤ p.keeperPot + s.keeper
  · rw [if_pos c] at h
    exact ⟨c, (Option.some.inj h).symm⟩
  · rw [if_neg c] at h
    exact absurd h (by simp)

/-- **All of a fee is somebody's.** The pots after the trade and what came back are the pots before and the fee. -/
theorem fee_is_somebodys {p q : Pots} {s : Split} (h : p.after s = some q) : q.all + s.back = p.all + s.fee := by
  obtain ⟨c, rfl⟩ := after_spec h
  have a := s.parts
  simp only [Pots.all, Split.shares]
  omega

/-- The shares have what the two pots do not. -/
theorem shares_have_the_rest {p q : Pots} {s : Split} (h : p.after s = some q) : q.feePot + s.compile + s.keeper = p.feePot + s.fee := by
  obtain ⟨_, rfl⟩ := after_spec h
  have a := s.parts
  simp only [Split.shares]
  omega

/-- **Nobody has its whole fee back.** Where the shares have a part of the fee, what comes back is less than the fee. -/
theorem back_lt_fee {s : Split} (h : 0 < s.shares) : s.back < s.fee := by
  have a := s.parts
  have b := s.returned
  unfold Split.shares at h
  omega

/-! ## A sale and a purchase -/

/-- **A sale to the venue.** The ladder or the dealer pays `raw` for what it is given, and the fee comes off that. -/
structure Sale where
  raw : Nat
  s : Split
  covered : s.fee ≤ raw + s.back

/-- What the orders' account has for its tokens. -/
def Sale.paid (x : Sale) : Nat := x.raw + x.s.back - x.s.fee

/-- **A purchase of the venue.** The ladder or the dealer takes `raw` for what it gives, and the fee is on top of that. -/
structure Purchase where
  raw : Nat
  s : Split

/-- What the orders' account gives for its tokens. -/
def Purchase.gave (x : Purchase) : Nat := x.raw + x.s.fee - x.s.back

theorem sale_paid (x : Sale) : x.paid + x.s.fee = x.raw + x.s.back := by
  have c := x.covered
  unfold Sale.paid
  omega

theorem purchase_gave (x : Purchase) : x.gave + x.s.back = x.raw + x.s.fee := by
  have a := x.s.parts
  have b := x.s.returned
  unfold Purchase.gave
  omega

/-- **A batch whose orders sold more than they bought, with the venue.** Lamports: what the ladder or the dealer paid and the pots
before are what the orders' account has and the pots after. And of what the account has, the notes are owed `owed` and the reserve has
the rest, or gives what is missing. -/
theorem sale_of_a_batch_conserves {x : Sale} {p q : Pots} {owed has after cap : Nat}
    (hp : p.after x.s = some q) (hs : settle owed has x.paid cap = some after) :
    x.raw + p.all = x.paid + q.all ∧ has + x.paid = owed + after := by
  have f := fee_is_somebodys hp
  have g := sale_paid x
  exact ⟨by omega, settle_conserves hs⟩

/-- **A batch whose orders bought more than they sold, with the venue.** Lamports: the grains' price `amount` that the orders' account
gives, and the pots before, are what the ladder or the dealer took, the pots after, and what the whole lots did not take, which is the
proposer's. Tokens: the reserve before and what the venue gave are what the notes are owed and the reserve after. -/
theorem purchase_of_a_batch_conserves {x : Purchase} {p q : Pots} {amount over owed has tokens after cap : Nat}
    (hp : p.after x.s = some q) (ho : amount = x.gave + over) (hs : settle owed has tokens cap = some after) :
    amount + p.all = x.raw + q.all + over ∧ has + tokens = owed + after := by
  have f := fee_is_somebodys hp
  have g := purchase_gave x
  exact ⟨by omega, settle_conserves hs⟩

/-! ## As many lots as the lamports pay for -/

/-- What fits at a number fits at every lesser one, where it fits at the one before whenever it fits. -/
theorem fits_below {fits : Nat → Bool} (anti : ∀ n, fits (n + 1) = true → fits n = true) :
    ∀ (n m : Nat), m ≤ n → fits n = true → fits m = true := by
  intro n
  induction n with
  | zero =>
    intro m h hn
    have e : m = 0 := by omega
    rw [e]
    exact hn
  | succ k ih =>
    intro m h hn
    by_cases e : m = k + 1
    · rw [e]
      exact hn
    · exact ih m (by omega) (anti k hn)

/-- **There is one such number.** `fits n`: the purchase's lamports pay for `n` lots with their fee. Where that holds at fewer lots
whenever it holds at more, the number of lots that fits while one more does not is the same for whoever looks for it. -/
theorem most_is_one {fits : Nat → Bool} (anti : ∀ n, fits (n + 1) = true → fits n = true) {a b : Nat}
    (ha : fits a = true) (ha' : fits (a + 1) = false) (hb : fits b = true) (hb' : fits (b + 1) = false) : a = b := by
  by_cases h : a < b
  · have c := fits_below anti b (a + 1) (by omega) hb
    rw [ha'] at c
    exact absurd c (by simp)
  · by_cases h' : b < a
    · have c := fits_below anti a (b + 1) (by omega) ha
      rw [hb'] at c
      exact absurd c (by simp)
    · omega

/-! ## The ladder or the dealer -/

/-- Of what the ladder and the dealer pay the orders, the more, and the ladder's where they pay alike. `none`: neither fills the order. -/
def better : Option Nat → Option Nat → Option Nat
  | some l, some d => if l < d then some d else some l
  | some l, none => some l
  | none, d => d

theorem better_ge {l d : Option Nat} {x : Nat} (h : better l d = some x) : (∀ y, l = some y → y ≤ x) ∧ (∀ y, d = some y → y ≤ x) := by
  cases l with
  | none =>
    simp only [better] at h
    exact ⟨fun y e => absurd e (by simp), fun y e => by rw [h] at e; exact Nat.le_of_eq (Option.some.inj e).symm⟩
  | some a =>
    cases d with
    | none =>
      simp only [better] at h
      exact ⟨fun y e => by rw [h] at e; exact Nat.le_of_eq (Option.some.inj e).symm, fun y e => absurd e (by simp)⟩
    | some b =>
      simp only [better] at h
      by_cases c : a < b
      · rw [if_pos c] at h
        have e := Option.some.inj h
        exact ⟨fun y e' => by have := Option.some.inj e'; omega, fun y e' => by have := Option.some.inj e'; omega⟩
      · rw [if_neg c] at h
        have e := Option.some.inj h
        exact ⟨fun y e' => by have := Option.some.inj e'; omega, fun y e' => by have := Option.some.inj e'; omega⟩

/-- Where the dealer pays no more than the ladder, the ladder fills the order. -/
theorem better_first {a b : Nat} (h : b ≤ a) : better (some a) (some b) = some a := by
  have c : ¬ a < b := by omega
  simp only [better]
  rw [if_neg c]

/-! ## The premises hold together -/

/-- The fee of fifteen lots at 120,000 lamports: 2 parts in 100 and one lamport, of which 15 in 100 are for a lighter circuit and 5 in 100
for batches in time. As many lamports come back as slots went by since the venue's last batch, ten at the most: here six. -/
def feeOfFifteen : Split := ⟨36001, 5400, 1800, 6, by decide, by decide⟩

/-- Fifteen lots of the ladder for 1,800,000 lamports, and that fee. -/
def purchaseOfFifteen : Purchase := ⟨1800000, feeOfFifteen⟩

/-- **A purchase, with the batch and the venue of the node's test.** Orders that bought 80 grains more than they sold give 1,840,320
lamports and are owed 327,680 tokens. The venue's ladder sells fifteen lots for 1,800,000 and the fee: with six lamports back it takes
1,835,995 and gives 1,500,000 tokens, the proposer has the 4,325 lamports that no whole lot took, and the reserve, which was empty, has
the 1,172,320 tokens beyond what the notes are owed. -/
theorem premises_of_a_purchase :
    (⟨0, 0, 0⟩ : Pots).after purchaseOfFifteen.s = some ⟨28801, 5400, 1794⟩ ∧ purchaseOfFifteen.gave = 1835995 ∧
      1840320 = purchaseOfFifteen.gave + 4325 ∧ settle 327680 0 1500000 0 = some 1172320 ∧ 0 < purchaseOfFifteen.s.shares := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Three lots back into a ladder that stands at 145,000 lamports: it pays 435,000, and the fee of 3 parts in 1,000 and one lamport comes
off. Nothing comes back so soon after the last batch. -/
def saleOfThree : Sale := ⟨435000, ⟨1306, 195, 65, 0, by decide, by decide⟩, by decide⟩

/-- **A sale, as the engine's test has it**, into a batch whose notes are owed 400,000 lamports. -/
theorem premises_of_a_sale :
    (⟨0, 0, 0⟩ : Pots).after saleOfThree.s = some ⟨1046, 195, 65⟩ ∧ saleOfThree.paid = 433694 ∧
      settle 400000 0 saleOfThree.paid 0 = some 33694 := by
  refine ⟨by decide, by decide, by decide⟩

#assert_std_axioms after_spec fee_is_somebodys shares_have_the_rest back_lt_fee sale_paid purchase_gave sale_of_a_batch_conserves
  purchase_of_a_batch_conserves fits_below most_is_one better_ge better_first premises_of_a_purchase premises_of_a_sale

end PanZk.Zkvm.VenueFlowCrossing
