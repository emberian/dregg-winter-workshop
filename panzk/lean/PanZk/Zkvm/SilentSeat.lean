-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.EpochKeyReplenishment
import PanZk.Zkvm.LockOpens
import PanZk.Zkvm.Samasika.Finality

/-!
# A seat is dropped by the signed words of those that it did not answer

A ticket is sealed to every seat of its slab, so a seat that sends no key of it stops every ticket, and a batch may drop
such a seat from the slab (`EpochKeyReplenishment`, section 5). If each member judged that when it votes, by what it
knows then, a seat that was away for some seconds would have answered them by that time. They would refuse the batch,
`a_seat_that_answers_is_not_dropped` says that it is never locked, and where there are many producers each of them has
built on it: the network would stand still, and nobody would have broken a rule.

So a batch that drops a seat brings the words of those that the seat did not answer, each signed by its member. A member
signs such a word once it has asked the seat and waited (Rust `core::committee`, `Seat::asks_for`). Whether the batch
drops the seat is then a function of the batch and of the table of stakes (`Good`). Everybody who reads it finds the
same, before anything is built on it, and what the seat does later changes nothing.

* `a_good_claim_has_ruled_witnesses`: stakers with more than a third of the stake that keep to the rules were not
  answered.
* `a_seat_that_answers_has_no_good_claim`: no maker, with a third of the stake to help it, drops a seat that answers.
* `a_silent_seat_has_a_good_claim`: when the seat answers nobody, those that are up have the words.
* `tooth_a_third_drops_a_seat_that_answers`: words of more than a third of the stake would not do.

The witnesses say that the seat was silent, and not that those that are left are honest. Of the public network's stakes
the last can be dropped, and three of the others open an envelope whoever of them lies (`without_the_last_three_open`).
Without the fourth they do not (`tooth_without_the_fourth_a_batch_stays_shut`): a batch that holds an envelope of that
slab is locked and never opens. So a good claim drops a seat only where the others bear it (Rust `tickets::bears`).
-/

namespace PanZk.Zkvm.SilentSeat

set_option autoImplicit false

open PanZk.Zkvm.LockOpens (publicStakes)
open PanZk.Zkvm.Samasika.Finality (Table weight weight_nil weight_cons weight_split weight_mono)

variable {ι : Type}

/-- **A batch that drops a seat is good**: members with more than two thirds of the stake signed that the seat did not
answer them (Rust `book::Seats::drops`). -/
abbrev Good (T : Table ι) (signed : ι → Bool) : Prop := T.Quorum signed

/-- **Those that a dropped seat did not answer have more than a third of the stake, and keep to the rules.** At most a
third of the stake is off the rules (`off`), and may sign anything. Whoever keeps to them signs only when the seat did
not answer it (`signs`). -/
theorem a_good_claim_has_ruled_witnesses {T : Table ι} {off signed lacks : ι → Bool} (few : T.Third off)
    (good : Good T signed) (signs : ∀ i, i ∈ T.voters → signed i = true → off i = false → lacks i = true) :
    T.total < 3 * T.signed (fun i => lacks i && !off i) := by
  have split := weight_split T.stake T.voters signed off
  have ruled : weight T.stake T.voters (fun i => signed i && !off i) ≤ weight T.stake T.voters (fun i => lacks i && !off i) :=
    weight_mono _ fun i hi h => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      exact ⟨signs i hi h.1 h.2, h.2⟩
  unfold Good Table.Quorum Table.Third Table.signed at *
  omega

/-- **A seat that answers is dropped by nobody.** It answers whoever keeps to the rules and asks it. Then there is no
good claim against it, whoever makes the batch and whatever those sign that are off the rules. -/
theorem a_seat_that_answers_has_no_good_claim {T : Table ι} {off signed lacks : ι → Bool} (few : T.Third off)
    (signs : ∀ i, i ∈ T.voters → signed i = true → off i = false → lacks i = true)
    (answers : ∀ i, i ∈ T.voters → off i = false → lacks i = false) : ¬ Good T signed := by
  intro good
  have witnesses := a_good_claim_has_ruled_witnesses few good signs
  have nobody : weight T.stake T.voters (fun i => lacks i && !off i) ≤ weight T.stake T.voters (fun _ => false) :=
    weight_mono _ fun i hi h => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      rw [answers i hi h.2] at h
      exact absurd h.1 (by decide)
  have zero : ∀ l : List ι, weight T.stake l (fun _ => false) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp [weight_cons, ih]
  unfold Table.signed at witnesses
  rw [zero] at nobody
  omega

/-- **A seat that is silent is dropped.** Stakers with more than two thirds of the stake are up, and each that the seat
does not answer signs so. The words are then enough. -/
theorem a_silent_seat_has_a_good_claim {T : Table ι} {up signed : ι → Bool} (there : T.Quorum up)
    (signs : ∀ i, i ∈ T.voters → up i = true → signed i = true) : Good T signed := by
  have more : weight T.stake T.voters up ≤ weight T.stake T.voters signed := weight_mono _ fun i hi h => signs i hi h
  unfold Good Table.Quorum Table.signed at *
  omega

/-- Four stakers with a quarter of the stake each. -/
def four : Table Nat := ⟨[0, 1, 2, 3], fun _ => 1, 4, by decide, by decide⟩

/-- **A third is too few.** Staker 0 is off the rules, and seat 3 was slow to answer staker 1 alone. The words of those
two are more than a third of the stake and no quorum. Seat 3 has answered staker 2, and would be dropped: the slab would
go on with the seats 0, 1 and 2, of which two keep to the rules, and three open an envelope. -/
#tooth tooth_a_third_drops_a_seat_that_answers :
    let off : Nat → Bool := fun i => decide (i = 0)
    let signed : Nat → Bool := fun i => decide (i ≤ 1)
    let left : Nat → Bool := fun i => decide (i ≠ 3)
    four.Third off ∧ four.total < 3 * four.signed signed ∧ ¬ Good four signed ∧
      four.signed (fun i => left i && !off i) = 2 := by
  decide

/-- **Without the last of the public network's stakes three open, whoever lies.** `D` has a third of the stake or less.
Of the members 0 to 3, one share each, three at the least are not in it. -/
theorem without_the_last_three_open (D : Nat → Bool) (h : publicStakes.Third D) :
    3 ≤ weight (fun _ => 1) [0, 1, 2, 3] (fun i => !D i) := by
  revert h
  simp only [Table.Third, Table.signed, publicStakes, weight_cons, weight_nil]
  cases D 0 <;> cases D 1 <;> cases D 2 <;> cases D 3 <;> cases D 4 <;> decide

/-- **Without the fourth they do not.** Members 2 and 4 have 30 of 100 and lie, and of the members 0, 1, 2 and 4 two are
left. Three open. -/
#tooth tooth_without_the_fourth_a_batch_stays_shut :
    let liars : Nat → Bool := fun i => decide (i = 2 ∨ i = 4)
    publicStakes.Third liars ∧ weight (fun _ => 1) [0, 1, 2, 4] (fun i => !liars i) = 2 := by
  decide

/-- The premises of the theorems hold together: of the four, staker 0 is off the rules, seat 3 answers nobody, and the
other three sign. -/
theorem premises_hold : four.Third (fun i => decide (i = 0)) ∧ Good four (fun i => decide (i ≠ 3)) ∧
    four.Quorum (fun i => decide (i ≠ 3)) := by
  decide

#assert_std_axioms a_good_claim_has_ruled_witnesses a_seat_that_answers_has_no_good_claim a_silent_seat_has_a_good_claim
  tooth_a_third_drops_a_seat_that_answers without_the_last_three_open tooth_without_the_fourth_a_batch_stays_shut premises_hold

end PanZk.Zkvm.SilentSeat
