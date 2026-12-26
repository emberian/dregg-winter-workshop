-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# Lamports of the ledger for a payment on another chain

A user locks lamports in an account of the ledger that no key moves (`reverse_order.rs`). They leave to whoever a receipt on the other chain names, or back to the
user when a block later than the last time has no receipt. The receipt is written by `OrderDelivery.deliver` (`CrosschainOrders.sol`), which refuses a payment after
the last time and a second one under the same terms.

The other chain is its blocks in order (`History`), of which the ledger has some as final. Two blocks that the ledger has as final are of one chain: that is what
following it means, and nothing here proves it. A receipt's slot is the hash of the order's terms, so it is a function of the order here (`K`); that two orders do not
share one is the hash's.

* `receipt_or_never`: a receipt that is in any block is in every block later than the last time. So there is never evidence for both ways out (`one_way_out`).
* `paid_has_receipt`, `refund_was_never_paid`: what the ledger did, the other chain agrees with, in the blocks it had then and in all that came since.
* `settles_once`, `holds_what_was_locked`: an order leaves by one way, once, and until then its account has what the terms say.
* `payer_can_collect`: whoever paid in time has a move that pays it for as long as the order is not settled, and nobody has one that pays the user back.
* `user_can_leave`: with no receipt in a block later than the last time, the user has its move.
* `tooth_no_deadline`, `tooth_early_block`: without the contract's deadline, or with a refund on a block still in time, both ways are open.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.ReverseOrder

set_option autoImplicit false

variable {K C : Type}

/-- The other chain after a block: the block's time, and the receipts. -/
structure World (K C : Type) where
  time : Nat
  receipt : K → Option C

/-- The next block. A receipt that is there stays, and a new one is of a payment that `inTime` lets in. -/
structure Next (inTime : K → Nat → Prop) (w w' : World K C) : Prop where
  later : w.time ≤ w'.time
  writes : ∀ k, w'.receipt k = w.receipt k ∨ (w.receipt k = none ∧ ∃ c, w'.receipt k = some c ∧ inTime k w'.time)

/-- A chain that begins before anybody paid. -/
structure History (inTime : K → Nat → Prop) (h : Nat → World K C) : Prop where
  first : ∀ k, (h 0).receipt k = none
  next : ∀ n, Next inTime (h n) (h (n + 1))

/-- The contract's rule: until the last time, and in it. -/
def Until (last : K → Nat) (k : K) (now : Nat) : Prop := now ≤ last k

variable {inTime : K → Nat → Prop} {last : K → Nat} {h : Nat → World K C} {k : K} {c : C}

theorem time_mono (H : History inTime h) {i j : Nat} (le : i ≤ j) : (h i).time ≤ (h j).time := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (H.next _).later

theorem receipt_stays (H : History inTime h) {i j : Nat} (le : i ≤ j) (r : (h i).receipt k = some c) : (h j).receipt k = some c := by
  induction le with
  | refl => exact r
  | @step m _ ih =>
    rcases (H.next m).writes k with e | ⟨e, _⟩
    · exact e.trans ih
    · rw [ih] at e; cases e

/-- A receipt was written in a block that was in time. -/
theorem receipt_in_time (H : History inTime h) : ∀ {i : Nat}, (h i).receipt k = some c → ∃ m, m ≤ i ∧ inTime k (h m).time ∧ (h m).receipt k = some c
  | 0, r => by rw [H.first k] at r; cases r
  | i + 1, r => by
    rcases (H.next i).writes k with e | ⟨_, c', e, t⟩
    · obtain ⟨m, le, t, r'⟩ := receipt_in_time H (e.symm.trans r)
      exact ⟨m, Nat.le_succ_of_le le, t, r'⟩
    · obtain rfl : c' = c := Option.some.inj (e.symm.trans r)
      exact ⟨i + 1, Nat.le_refl _, t, e⟩

/-- **A payment that was ever made is in every block later than the last time.** -/
theorem receipt_or_never (H : History (Until last) h) {i j : Nat} (r : (h i).receipt k = some c) (late : last k < (h j).time) :
    (h j).receipt k = some c := by
  obtain ⟨m, _, t, r'⟩ := receipt_in_time H r
  rcases Nat.le_total m j with le | le
  · exact receipt_stays H le r'
  · exact absurd (Nat.lt_of_lt_of_le late (Nat.le_trans (time_mono H le) t)) (Nat.lt_irrefl _)

/-- **Never both ways out**, whichever blocks they are shown in; and never two payees. -/
theorem one_way_out (H : History (Until last) h) {i j : Nat} (r : (h i).receipt k = some c) :
    ¬ (last k < (h j).time ∧ (h j).receipt k = none) ∧ ∀ c', (h j).receipt k = some c' → c' = c := by
  refine ⟨fun x => (by have no := x.2; rw [receipt_or_never H r x.1] at no; cases no), fun c' r' => ?_⟩
  rcases Nat.le_total i j with le | le
  · exact Option.some.inj (r'.symm.trans (receipt_stays H le r))
  · exact Option.some.inj ((receipt_stays H le r').symm.trans r)

/-! ## The ledger -/

inductive Stage where
  | open_ | funded | closed
  deriving DecidableEq

/-- Where an order's lamports went. -/
inductive Way (C : Type) where
  | paid (to : C)
  | back

/-- The orders' accounts, and what left them. -/
structure Desk (K C : Type) where
  stage : K → Stage
  holds : K → Nat
  left : List (K × Way C)

variable [DecidableEq K]

def set {A : Type} (f : K → A) (k : K) (a : A) : K → A := fun j => if j = k then a else f j

/-- One move, when the ledger follows the blocks in `seen`. `late` is what is asked of a refund's block. -/
inductive Moves (lamports : K → Nat) (late : K → Nat → Prop) (h : Nat → World K C) (seen : Nat → Prop) : Desk K C → Desk K C → Prop where
  | fund (d : Desk K C) (k : K) (new : d.stage k = .open_) :
      Moves lamports late h seen d ⟨set d.stage k .funded, set d.holds k (d.holds k + lamports k), d.left⟩
  | paid (d : Desk K C) (k : K) (c : C) (n : Nat) (at_ : seen n) (is : d.stage k = .funded) (receipt : (h n).receipt k = some c) :
      Moves lamports late h seen d ⟨set d.stage k .closed, set d.holds k (d.holds k - lamports k), (k, .paid c) :: d.left⟩
  | back (d : Desk K C) (k : K) (n : Nat) (at_ : seen n) (is : d.stage k = .funded) (after : late k (h n).time) (none_ : (h n).receipt k = none) :
      Moves lamports late h seen d ⟨set d.stage k .closed, set d.holds k (d.holds k - lamports k), (k, .back) :: d.left⟩

/-- From a desk where nothing happened, by moves of which each had its own blocks to look at. -/
inductive Reached (lamports : K → Nat) (late : K → Nat → Prop) (h : Nat → World K C) : Desk K C → Prop where
  | new : Reached lamports late h ⟨fun _ => .open_, fun _ => 0, []⟩
  | then_ {d d' : Desk K C} (seen : Nat → Prop) (r : Reached lamports late h d) (m : Moves lamports late h seen d d') : Reached lamports late h d'

/-- A refund's block has to be later than the last time. -/
def After (last : K → Nat) (k : K) (time : Nat) : Prop := last k < time

variable {lamports : K → Nat} {late : K → Nat → Prop} {d d' : Desk K C} {seen : Nat → Prop}

/-- What every move keeps. -/
structure Kept (lamports : K → Nat) (late : K → Nat → Prop) (h : Nat → World K C) (d : Desk K C) : Prop where
  once : (d.left.map (·.1)).Nodup
  closed : ∀ k, d.stage k = .closed ↔ k ∈ d.left.map (·.1)
  holds : ∀ k, d.holds k = if d.stage k = .funded then lamports k else 0
  paid : ∀ k c, (k, Way.paid c) ∈ d.left → ∃ n, (h n).receipt k = some c
  back : ∀ k, (k, Way.back) ∈ d.left → ∃ n, late k (h n).time ∧ (h n).receipt k = none

private theorem closes {k : K} {w : Way C} (K' : Kept lamports late h d) (is : d.stage k = .funded)
    (shown : (∀ c, w = .paid c → ∃ n, (h n).receipt k = some c) ∧ (w = .back → ∃ n, late k (h n).time ∧ (h n).receipt k = none)) :
    Kept lamports late h ⟨set d.stage k .closed, set d.holds k (d.holds k - lamports k), (k, w) :: d.left⟩ := by
  have out : k ∉ d.left.map (·.1) := fun m => by rw [← K'.closed, is] at m; cases m
  refine ⟨List.nodup_cons.2 ⟨out, K'.once⟩, fun j => ?_, fun j => ?_, fun j c m => ?_, fun j m => ?_⟩
  · by_cases e : j = k
    · simp [set, e]
    · simp only [set, e, ↓reduceIte, List.map_cons, List.mem_cons, false_or]; exact K'.closed j
  · by_cases e : j = k
    · subst e; simp [set, K'.holds, is]
    · simp only [set, e, ↓reduceIte]; exact K'.holds j
  · rcases List.mem_cons.1 m with e | m
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact shown.1 c rfl
    · exact K'.paid j c m
  · rcases List.mem_cons.1 m with e | m
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact shown.2 rfl
    · exact K'.back j m

theorem kept (r : Reached lamports late h d) : Kept lamports late h d := by
  induction r with
  | new => exact ⟨List.nodup_nil, by simp, by simp, by simp, by simp⟩
  | then_ _ _ m ih =>
    cases m with
    | fund k new =>
      refine ⟨ih.once, fun j => ?_, fun j => ?_, ih.paid, ih.back⟩
      · by_cases e : j = k
        · subst e
          have := ih.closed j
          simp only [set, ↓reduceIte, reduceCtorEq, false_iff]
          rw [← this, new]; simp
        · simp only [set, e, ↓reduceIte]; exact ih.closed j
      · by_cases e : j = k
        · subst e; simp [set, ih.holds, new]
        · simp only [set, e, ↓reduceIte]; exact ih.holds j
    | paid k c n _ is receipt => exact closes ih is ⟨fun _ e => by cases e; exact ⟨n, receipt⟩, fun e => nomatch e⟩
    | back k n _ is after no => exact closes ih is ⟨fun _ e => (nomatch e), fun _ => ⟨n, after, no⟩⟩

/-- **An order leaves by one way, once.** -/
theorem settles_once (r : Reached lamports late h d) {k : K} {a b : Way C} (ha : (k, a) ∈ d.left) (hb : (k, b) ∈ d.left) : a = b := by
  have n := (kept r).once
  generalize d.left = l at ha hb n
  induction l with
  | nil => cases ha
  | cons x l ih =>
    obtain ⟨f, n⟩ := List.nodup_cons.1 n
    have off : ∀ {w}, (k, w) ∈ l → x.1 ≠ k := fun m e => f (List.mem_map.2 ⟨_, m, e.symm⟩)
    rcases List.mem_cons.1 ha with ea | ma <;> rcases List.mem_cons.1 hb with eb | mb
    · exact (Prod.mk.inj (ea.trans eb.symm)).2
    · exact absurd (ea ▸ rfl) (off mb)
    · exact absurd (eb ▸ rfl) (off ma)
    · exact ih ma mb n

/-- **Until it is settled the account has what the terms say**, and nothing after. -/
theorem holds_what_was_locked (r : Reached lamports late h d) (k : K) :
    d.holds k = if d.stage k = .funded then lamports k else 0 := (kept r).holds k

/-- **Whom the ledger paid, a receipt names**, and every block later than the last time has it. -/
theorem paid_has_receipt (H : History (Until last) h) (r : Reached lamports (After last) h d) {k : K} {c : C} (m : (k, Way.paid c) ∈ d.left) :
    (∃ n, (h n).receipt k = some c) ∧ ∀ j, last k < (h j).time → (h j).receipt k = some c := by
  obtain ⟨n, e⟩ := (kept r).paid k c m
  exact ⟨⟨n, e⟩, fun _ late => receipt_or_never H e late⟩

/-- **What went back to the user was never paid**, in no block of the other chain, before or since. -/
theorem refund_was_never_paid (H : History (Until last) h) (r : Reached lamports (After last) h d) {k : K} (m : (k, Way.back) ∈ d.left) (j : Nat) :
    (h j).receipt k = none := by
  obtain ⟨n, late, no⟩ := (kept r).back k m
  cases e : (h j).receipt k with
  | none => rfl
  | some c => exact absurd ⟨late, no⟩ (one_way_out H e).1

/-- **Whoever paid can collect**: with its receipt in a block that the ledger follows, there is a move that pays it while the order is funded, and no move of anybody's
gives the lamports back to the user or pays somebody else. -/
theorem payer_can_collect (H : History (Until last) h) {k : K} {c : C} {n : Nat} (at_ : seen n) (is : d.stage k = .funded) (r : (h n).receipt k = some c) :
    (∃ d', Moves lamports (After last) h seen d d' ∧ (k, Way.paid c) ∈ d'.left ∧ d'.stage k = .closed) ∧
    ∀ (seen' : Nat → Prop) (d' : Desk K C), Moves lamports (After last) h seen' d d' → d'.stage k = .funded ∨ (k, Way.paid c) ∈ d'.left := by
  refine ⟨⟨_, .paid d k c n at_ is r, List.mem_cons_self, by simp [set]⟩, fun seen' d' m => ?_⟩
  cases m with
  | fund j new =>
    refine .inl ?_
    by_cases e : k = j
    · simp [set, e]
    · simp [set, e, is]
  | paid j c' n' _ _ r' =>
    by_cases e : k = j
    · subst e; rw [(one_way_out H r).2 c' r']; exact .inr List.mem_cons_self
    · exact .inl (by simp [set, e, is])
  | back j n' _ _ late no =>
    by_cases e : k = j
    · subst e; exact absurd ⟨late, no⟩ (one_way_out H r).1
    · exact .inl (by simp [set, e, is])

omit [DecidableEq K] in
/-- **The user has its lamports back when nobody paid**: a block that the ledger follows, later than the last time and without a receipt, is all it takes. -/
theorem user_can_leave [DecidableEq K] {k : K} {n : Nat} (at_ : seen n) (is : d.stage k = .funded) (after : last k < (h n).time) (no : (h n).receipt k = none) :
    ∃ d', Moves lamports (After last) h seen d d' ∧ (k, Way.back) ∈ d'.left := ⟨_, .back d k n at_ is after no, List.mem_cons_self⟩

/-! ## Teeth -/

/-- Block `n` is at time `n`, and the one order is paid in block 2. -/
private def paidAtTwo (n : Nat) : World Unit Bool := ⟨n, fun _ => if 2 ≤ n then some true else none⟩

private theorem paidAtTwo_history {inTime : Unit → Nat → Prop} (two : inTime () 2) : History inTime paidAtTwo := by
  refine ⟨fun _ => rfl, fun n => ⟨Nat.le_succ n, fun _ => ?_⟩⟩
  by_cases e : n = 1
  · subst e; exact .inr ⟨rfl, true, rfl, two⟩
  · refine .inl ?_
    simp only [paidAtTwo]
    by_cases le : 2 ≤ n
    · rw [ite_eq_left le, ite_eq_left (Nat.le_succ_of_le le)]
    · rw [ite_eq_right le, ite_eq_right (by omega)]

/-- **Were the contract to take a payment after the last time** (0 here), the block between would give the user its lamports back and the later one would pay. -/
#tooth tooth_no_deadline : ∃ h : Nat → World Unit Bool, History (fun _ _ => True) h ∧
    (0 < (h 1).time ∧ (h 1).receipt () = none) ∧ (h 2).receipt () = some true :=
  ⟨paidAtTwo, paidAtTwo_history trivial, ⟨by decide, rfl⟩, rfl⟩

/-- **Were a refund to be had on a block that is still in time** (the last time is 2), the payment could come after it. -/
#tooth tooth_early_block : ∃ h : Nat → World Unit Bool, History (Until fun _ => 2) h ∧
    ((h 1).time ≤ 2 ∧ (h 1).receipt () = none) ∧ (h 2).receipt () = some true :=
  ⟨paidAtTwo, paidAtTwo_history (Nat.le_refl 2), ⟨by decide, rfl⟩, rfl⟩

#assert_std_axioms receipt_or_never one_way_out settles_once holds_what_was_locked paid_has_receipt refund_was_never_paid payer_can_collect user_can_leave
  tooth_no_deadline tooth_early_block

end PanZk.Zkvm.SolanaSquared.Book.ReverseOrder
