-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Std

/-!
# Choosing competing service quotes

A wallet compares authenticated fixed offers for one proof and one bank
snapshot. It observes the balances independently and supplies its own costs
and outcome weights. In a race the winning third party takes the closer
share. The named capital and upload shares still go to their original
recipients. Expiry assumes a distinct sweeper, a lost writer bond and
10,000 lamports returned to the reserve beyond principal. Costs are
lamports. "lost" includes all unreimbursed work in a losing attempt.

This is an offline selection rule. The time window is a feasibility
check. Balances, timely landing, exclusivity, repeatability and the
accuracy of risk forecasts are outside this theorem. Each role must
participate separately even if one operator could supply multiple roles.
-/

namespace Dreggference.RowService.Quotes

set_option autoImplicit false

structure Offer where
  id : Nat
  total : Nat
  capitalBps : Nat
  uploadBps : Nat
  deadline : Nat
  reserve : Nat
  writerFloat : Nat
  closerFloat : Nat
  deriving Repr, DecidableEq

structure Request where
  budget : Nat
  now : Nat
  minSlots : Nat
  rent : Nat
  setup : Nat
  perSlot : Nat
  upload : Nat
  finish : Nat
  lost : Nat
  sweep : Nat
  wins : Nat
  races : Nat
  expiries : Nat
  deriving Repr, DecidableEq

def Offer.capitalShare (q : Offer) := q.total * q.capitalBps / 10000
def Offer.uploadShare (q : Offer) := q.total * q.uploadBps / 10000
def Offer.closerShare (q : Offer) := q.total - q.capitalShare - q.uploadShare

def Request.paid (r : Request) := r.wins + r.races
def Request.attempts (r : Request) := r.paid + r.expiries

/-- The principal is recovered, its opportunity cost is charged for the
entire lease. The setup fee can be amortized in a wallet's cost forecast. -/
def capitalCovers (r : Request) (q : Offer) : Prop :=
  r.attempts * (r.setup + r.perSlot * (q.deadline - r.now)) ≤
    r.paid * q.capitalShare + r.expiries * 10000

def uploadCovers (r : Request) (q : Offer) : Prop :=
  r.attempts * r.upload + r.expiries * 25000 ≤ r.paid * q.uploadShare

/-- Retain one lamport per win for the possibility that both named
shares round up simultaneously when a pot receives an extra deposit. -/
def finishCovers (r : Request) (q : Offer) : Prop :=
  r.wins * r.finish + (r.races + r.expiries) * r.lost ≤
    r.wins * (q.closerShare - 1)

def eligible (r : Request) (q : Offer) : Prop :=
  0 < q.total ∧ q.total ≤ r.budget ∧ q.capitalBps + q.uploadBps < 10000 ∧
  0 < r.wins ∧ 0 < r.minSlots ∧ r.now + r.minSlots < q.deadline ∧
  r.rent ≤ q.reserve ∧ r.upload + 25000 ≤ q.writerFloat ∧
  max r.finish r.lost ≤ q.closerFloat ∧ r.sweep < 15000 ∧
  capitalCovers r q ∧ uploadCovers r q ∧ finishCovers r q

instance (r : Request) (q : Offer) : Decidable (eligible r q) := by
  unfold eligible capitalCovers uploadCovers finishCovers
  infer_instance

/-- Lowest eligible fixed quote in the supplied book, breaking ties by
first appearance. The wallet pays exactly the selected bid. -/
def choose (r : Request) : List Offer → Option Offer
  | [] => none
  | q :: qs =>
    let tail := choose r qs
    if eligible r q then
      match tail with
      | none => some q
      | some o => if q.total ≤ o.total then some q else some o
    else tail

variable {r : Request} {q : Offer} {xs : List Offer}

theorem choose_none_iff :
    choose r xs = none ↔ ∀ o ∈ xs, ¬ eligible r o := by
  induction xs with
  | nil => simp [choose]
  | cons a xs ih =>
    by_cases ha : eligible r a
    · cases h : choose r xs with
      | none => simp [choose, ha, h]
      | some b => simp [choose, ha, h]; split <;> simp
    · simp [choose, ha, ih]

theorem choose_spec (h : choose r xs = some q) :
    q ∈ xs ∧ eligible r q ∧ ∀ o ∈ xs, eligible r o → q.total ≤ o.total := by
  induction xs generalizing q with
  | nil => simp [choose] at h
  | cons a xs ih =>
    by_cases ha : eligible r a
    · cases ht : choose r xs with
      | none =>
        simp [choose, ha, ht] at h
        subst q
        refine ⟨by simp, ha, ?_⟩
        intro o ho he
        rcases List.mem_cons.mp ho with rfl | hmem
        · exact Nat.le_refl _
        · exact (choose_none_iff.mp ht o hmem he).elim
      | some b =>
        obtain ⟨hb, eb, cheap⟩ := ih ht
        by_cases le : a.total ≤ b.total
        · simp [choose, ha, ht, le] at h
          subst q
          refine ⟨by simp, ha, ?_⟩
          intro o ho he
          rcases List.mem_cons.mp ho with rfl | hmem
          · exact Nat.le_refl _
          · exact Nat.le_trans le (cheap o hmem he)
        · simp [choose, ha, ht, le] at h
          subst q
          refine ⟨List.mem_cons_of_mem _ hb, eb, ?_⟩
          intro o ho he
          rcases List.mem_cons.mp ho with rfl | hmem
          · omega
          · exact cheap o hmem he
    · simp [choose, ha] at h
      obtain ⟨hb, eb, cheap⟩ := ih h
      refine ⟨List.mem_cons_of_mem _ hb, eb, ?_⟩
      intro o ho he
      rcases List.mem_cons.mp ho with rfl | hmem
      · exact (ha he).elim
      · exact cheap o hmem he

theorem choose_budget (h : choose r xs = some q) :
    0 < q.total ∧ q.total ≤ r.budget ∧ r.now + r.minSlots < q.deadline ∧
      r.rent ≤ q.reserve := by
  obtain ⟨a,b,_,_,_,c,d,_⟩ := (choose_spec h).2.1
  exact ⟨a,b,c,d⟩

theorem choose_participation (h : choose r xs = some q) :
    capitalCovers r q ∧ uploadCovers r q ∧ finishCovers r q ∧ r.sweep < 15000 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,s,a,b,c⟩ := (choose_spec h).2.1
  exact ⟨a,b,c,s⟩

/-- The observed prices and cash requirements with an illustrative
10:9:1 outcome mix and no time premium. Only the cash amounts were measured. -/
def demo : Offer := ⟨1,3500000,200,600,500,1500000000,10000000,10000000⟩
def ordinary : Request := ⟨4000000,0,100,1129329720,5000,0,105000,3071080,145000,5000,10,9,1⟩

def discount : Offer := {demo with id := 2, total := 3400000}
def premium : Offer := {demo with id := 3, total := 3600000}

theorem discount_only_covers_success :
    discount.closerShare > ordinary.finish ∧ ¬ eligible ordinary discount ∧
    choose ordinary [discount, premium, demo] = some demo := by decide

theorem missed_close_changes_selection :
    choose {ordinary with wins := 9, races := 10} [discount, demo, premium] =
      some premium := by decide

/-- A bidder cannot make the wallet pay more by merely adding an offer.
This statement requires the previous winner to stay in the new book. -/
theorem add_competition {ys : List Offer} (h : choose r xs = some q)
    (retain : q ∈ ys) : ∃ b, choose r ys = some b ∧ b.total ≤ q.total := by
  have he := (choose_spec h).2.1
  cases hy : choose r ys with
  | none => exact (choose_none_iff.mp hy q retain he).elim
  | some b => exact ⟨b, rfl, (choose_spec hy).2.2 q retain he⟩

theorem first_on_tie {o : Offer} (he : eligible r q) (h : choose r xs = some o)
    (tie : q.total = o.total) : choose r (q :: xs) = some q := by
  simp [choose, he, h, tie]

/-- A selected operator's cash requirement on a successful fill is
covered even after the one-lamport safety margin. -/
theorem win_covers_finish (h : choose r xs = some q) :
    r.finish ≤ q.closerShare - 1 := by
  have hw := (choose_spec h).2.1.2.2.2.1
  have hf := (choose_participation h).2.2.1
  unfold finishCovers at hf
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) hf) hw

/-- With positive win weight and nonnegative per-win margin, participation
is equivalent to covering all lost work out of the per-win margin. -/
theorem risk_limit (h : r.finish ≤ q.closerShare - 1) :
    finishCovers r q ↔
      (r.races + r.expiries) * r.lost ≤ r.wins * (q.closerShare - 1 - r.finish) := by
  have hs := Nat.mul_le_mul_left r.wins h
  unfold finishCovers
  rw [Nat.mul_sub r.wins (q.closerShare - 1) r.finish]
  omega

/-- At the fixture costs the close operator must win at least
145000 / 293919 of attempts. These are counts, with no real division
or probabilistic assumptions in the proof. -/
theorem fixture_risk_limit (w r e : Nat) :
    finishCovers {ordinary with wins := w, races := r, expiries := e} demo ↔
      (w + r + e) * 145000 ≤ w * 293919 := by
  change w * 3071080 + (r + e) * 145000 ≤ w * 3219999 ↔ _
  omega

/-- Exact rates matter even with the buffer. The closer's income can drop
by one when both floor payouts increase at once. A binary search on the
total alone may miss the cheapest viable quote. -/
theorem increasing_price_can_disqualify :
    let tight := {ordinary with wins := 1, races := 0, expiries := 0, finish := 3220000}
    eligible tight {demo with total := 3499999} ∧
    ¬ eligible tight demo ∧ eligible tight {demo with total := 3500001} := by decide

/-- Gross revenue for one operator supplying all three roles. In the
race case the original operator loses the completion share. All other
costs, recovered principal and any expiry payments cancel when comparing
two successful bids with identical terms and risk. -/
def gross (r : Request) (q : Offer) : Nat :=
  r.paid * (q.capitalShare + q.uploadShare) + r.wins * q.closerShare

/-- A fixed first-price selector cannot promise truthful bidding. A
provider raises its ask by 50,000 while retaining the business and
strictly increases its gross receipts at the same costs. -/
theorem bid_shading :
    let raised := {demo with total := 3550000}
    choose ordinary [premium, demo] = some demo ∧
    choose ordinary [premium, raised] = some raised ∧
    gross ordinary raised = gross ordinary demo + 536000 := by decide

/-- At the exact grant deadline settlement is disabled, even when
the spare capital and quote price are otherwise sufficient. -/
theorem boundary_reject :
    choose {ordinary with now := 400} [demo] = none ∧
    choose {ordinary with now := 399} [demo] = some demo ∧
    choose {ordinary with sweep := 15000} [demo] = none ∧
    choose {ordinary with budget := 3499999} [demo] = none := by decide

/-- A booked operator can replace lost closes by wins without losing
eligibility. The number of attempts and all other terms stay fixed. -/
theorem replace_races {n : Nat} (h : eligible {r with races := r.races + n} q) :
    eligible {r with wins := r.wins + n} q := by
  rcases h with ⟨a,b,c,d,e,f,g,i,j,k,l,m,w⟩
  simp only [capitalCovers, uploadCovers, finishCovers, Request.attempts, Request.paid] at l m w
  have cov : r.finish ≤ q.closerShare - 1 :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) w) d
  refine ⟨a,b,c,Nat.lt_of_lt_of_le d (Nat.le_add_right _ _),e,f,g,i,j,k,?_,?_,?_⟩
  · simpa only [capitalCovers, Request.attempts, Request.paid, Nat.add_right_comm r.wins n,
      Nat.add_assoc] using l
  · simpa only [uploadCovers, Request.attempts, Request.paid, Nat.add_right_comm r.wins n,
      Nat.add_assoc] using m
  · have credit := Nat.mul_le_mul_left n cov
    simp only [finishCovers, Nat.add_mul] at w ⊢
    omega

/-- A capital premium is measurable separately from execution. At 124
lamports per slot the example provider just breaks even on the assumed
mix. At 125 only the more expensive bid remains viable. -/
theorem fixture_capital_threshold :
    choose {ordinary with perSlot := 124} [premium,demo] = some demo ∧
    choose {ordinary with perSlot := 125} [premium,demo] = some premium ∧
    choose {ordinary with perSlot := 128} [premium,demo] = none := by decide

end Dreggference.RowService.Quotes
