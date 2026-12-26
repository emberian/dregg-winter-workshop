-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# What strangers can make an operator spend

A batch costs whoever settles it the same whatever is in it, so a deposit of one lamport can cost its receiver what a hundred transfers do. The operator settles out of an allowance: `burst` batches at
once, and one more every `every` milliseconds (Rust `core::purse::Purse`). A batch in which somebody pays for the settling (an exit to `settlerName`, `SolanaSquaredBook/SettlerPay`) takes nothing out of
it, and is made at once. So is one that L1's window asks for, since a vault whose entries wait too long settles nothing any more (`SolanaSquaredBook/Boundary`: `Pressed`). Any other batch waits for the
allowance.

* `spent_is_bounded`: whoever sends whatever, by time `t` the operator settled at most `burst + t / every` batches out of the allowance. Beside those there is at most one in as many slots of L1 as the entries
  of a full batch lie apart, and none before entries have waited for half a window (`Boundary.pressed_are_bounded`).
* `nobody_waits_longer`: a batch is made after at most `every`, whoever else sends what. It takes in as much of what waits as it has room for.
* `waits_for_those_ahead`: with positive capacity `most` and `n` ahead in the queue, one FIFO batch per refill includes the request after `n / most + 1` times `every`. A stranger who sends much makes everybody behind it wait, or
  pay for a batch.
-/

namespace PanZk.Zkvm.SettlingPurse

set_option autoImplicit false

structure Terms where
  burst : Nat
  every : Nat
  pos : 0 < every

/-- `ready` batches are allowed, as reckoned at `at_`; time less than `every` past that has not counted yet. -/
structure Purse where
  ready : Nat
  at_ : Nat

/-- The purse at a later time. A full one keeps no time over. -/
def Purse.now (t : Terms) (p : Purse) (now : Nat) : Purse :=
  let more := (now - p.at_) / t.every
  if t.burst ≤ p.ready + more then ⟨t.burst, max now p.at_⟩ else ⟨p.ready + more, p.at_ + more * t.every⟩

/-- A batch at `now`: `paid` when it takes nothing out of the purse, because somebody pays for its settling or L1's window asks for it. `none`: it waits. -/
def Purse.batch (t : Terms) (p : Purse) (now : Nat) (paid : Bool) : Option Purse :=
  let q := p.now t now
  if paid then some q else if q.ready = 0 then none else some ⟨q.ready - 1, q.at_⟩

/-- Batches that are asked for at some times, in order: the purse after them, and how many were taken out of it. -/
def run (t : Terms) : Purse → List (Nat × Bool) → Purse × Nat
  | p, [] => (p, 0)
  | p, (now, paid) :: l =>
    match p.batch t now paid with
    | none => run t p l
    | some q => ((run t q l).1, (run t q l).2 + if paid then 0 else 1)

/-- What the purse has, and what was spent, against the time there was. -/
theorem now_le (t : Terms) (p : Purse) (now : Nat) :
    (p.now t now).ready * t.every + p.at_ ≤ p.ready * t.every + (p.now t now).at_ ∧ (p.now t now).at_ ≤ max now p.at_ ∧ p.at_ ≤ (p.now t now).at_ := by
  have d := Nat.div_mul_le_self (now - p.at_) t.every
  unfold Purse.now
  simp only
  split
  · rename_i h
    have m := Nat.mul_le_mul_right t.every h
    rw [Nat.add_mul] at m
    dsimp only
    omega
  · dsimp only
    rw [Nat.add_mul]
    omega

theorem run_bound (t : Terms) : ∀ (l : List (Nat × Bool)) (p : Purse) (end_ : Nat), (∀ x ∈ l, x.1 ≤ end_) → p.at_ ≤ end_ →
    (run t p l).2 * t.every + p.at_ ≤ p.ready * t.every + end_
  | [], p, end_, _, h => by simp only [run]; omega
  | (now, paid) :: l, p, end_, all, h => by
    have rest := fun x m => all x (List.mem_cons_of_mem _ m)
    have hn : now ≤ end_ := all _ List.mem_cons_self
    obtain ⟨a, b, c⟩ := now_le t p now
    have b' : (p.now t now).at_ ≤ end_ := by omega
    simp only [run, Purse.batch]
    cases paid with
    | true =>
      have ih := run_bound t l (p.now t now) end_ rest b'
      simp only [ite_true, Nat.add_zero]
      omega
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      by_cases z : (p.now t now).ready = 0
      · simp only [z, ite_true]
        exact run_bound t l p end_ rest h
      · simp only [z, ite_false]
        have ih := run_bound t l ⟨(p.now t now).ready - 1, (p.now t now).at_⟩ end_ rest b'
        have e : ((p.now t now).ready - 1) * t.every + t.every = (p.now t now).ready * t.every := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero z)]
        dsimp only at ih
        rw [Nat.add_mul, Nat.one_mul]
        omega

/-- **Strangers spend no more than the allowance.** From a full purse at time 0, of any requests up to time `end_`, whoever made them and in whatever order: the batches taken out of the allowance are at most
`burst` and one for every `every` of the time. -/
theorem spent_is_bounded (t : Terms) (l : List (Nat × Bool)) (end_ : Nat) (h : ∀ x ∈ l, x.1 ≤ end_) : (run t ⟨t.burst, 0⟩ l).2 ≤ t.burst + end_ / t.every := by
  have b := run_bound t l ⟨t.burst, 0⟩ end_ h (Nat.zero_le _)
  dsimp only at b
  have : (run t ⟨t.burst, 0⟩ l).2 ≤ (t.burst * t.every + end_) / t.every := (Nat.le_div_iff_mul_le t.pos).2 (by omega)
  rwa [Nat.mul_comm, Nat.mul_add_div t.pos] at this

/-- **No batch waits longer than one allowance.** `every` after a purse was reckoned, there is one for what waits. How much of that it holds is `waits_for_those_ahead`. -/
theorem nobody_waits_longer (t : Terms) (some_ : 0 < t.burst) (p : Purse) (now : Nat) (h : p.at_ + t.every ≤ now) : (p.batch t now false).isSome = true := by
  have more : 1 ≤ (now - p.at_) / t.every := (Nat.le_div_iff_mul_le t.pos).2 (by omega)
  have ready : (p.now t now).ready ≠ 0 := by
    unfold Purse.now
    simp only
    split <;> dsimp only <;> omega
  simp [Purse.batch, ready]

/-- With nothing paid, the next batch is at the latest `every` after the purse was reckoned, and the purse is reckoned anew then. -/
theorem next_batch (t : Terms) (some_ : 0 < t.burst) (p : Purse) : ∃ q, p.batch t (p.at_ + t.every) false = some q ∧ q.at_ = p.at_ + t.every := by
  have more : (p.at_ + t.every - p.at_) / t.every = 1 := by rw [Nat.add_sub_cancel_left, Nat.div_self t.pos]
  refine ⟨⟨(p.now t (p.at_ + t.every)).ready - 1, (p.now t (p.at_ + t.every)).at_⟩, ?_, ?_⟩
  · have ready : (p.now t (p.at_ + t.every)).ready ≠ 0 := by
      unfold Purse.now
      simp only [more]
      split <;> dsimp only <;> omega
    simp [Purse.batch, ready]
  · unfold Purse.now
    simp only [more]
    split <;> dsimp only <;> omega

/-- `n` requests in a queue that is taken in order, and a batch with room for `most` of them each time the allowance has one more: the purse and the queue after `k` batches. Whoever comes later is
behind these and changes nothing for them. `none` would be a batch that was not there. -/
def drained (t : Terms) (most : Nat) : Nat → Purse → Nat → Option (Purse × Nat)
  | 0, p, n => some (p, n)
  | k + 1, p, n => (p.batch t (p.at_ + t.every) false).bind fun q => drained t most k q (n - most)

variable {α : Type}

/-- At the next refill, settle the initial segment that fits. Return the purse, the batch and the queue left. -/
def fifoBatch (t : Terms) (most : Nat) (p : Purse) (xs : List α) : Option (Purse × List α × List α) :=
  (p.batch t (p.at_ + t.every) false).map fun q => (q, xs.take most, xs.drop most)

/-- The queue left after `k` successful FIFO batches, one per refill. -/
def fifo (t : Terms) (most : Nat) : Nat → Purse → List α → Option (Purse × List α)
  | 0, p, xs => some (p, xs)
  | k + 1, p, xs => (fifoBatch t most p xs).bind fun (q, _, rest) => fifo t most k q rest

/-- The ordered run agrees with the purse and count of `drained`. -/
theorem fifo_drained (t : Terms) (some_ : 0 < t.burst) (most : Nat) :
    ∀ (k : Nat) (p : Purse) (xs : List α), ∃ q,
      fifo t most k p xs = some (q, xs.drop (k * most)) ∧
      drained t most k p xs.length = some (q, xs.length - k * most) ∧ q.at_ = p.at_ + k * t.every
  | 0, p, xs => ⟨p, by simp [fifo], by simp [drained], by simp⟩
  | k + 1, p, xs => by
    obtain ⟨q, made, at_⟩ := next_batch t some_ p
    obtain ⟨r, left, rest, at'⟩ := fifo_drained t some_ most k q (xs.drop most)
    refine ⟨r, ?_, ?_, ?_⟩
    · simp only [fifo, fifoBatch, made, Option.map_some, Option.bind_some, left]
      rw [List.drop_drop, Nat.succ_mul, Nat.add_comm most]
    · rw [List.length_drop] at rest
      simp only [drained, made, Option.bind_some, rest]
      rw [Nat.sub_sub, Nat.succ_mul, Nat.add_comm most]
    · rw [at', at_, Nat.succ_mul]
      omega

/-- With positive capacity, the specified occurrence is still waiting after the full batches
ahead of it. The very next batch includes it at the exact offset and time shown, for any tail. -/
theorem waits_for_those_ahead (t : Terms) (some_ : 0 < t.burst) (most : Nat) (room : 0 < most)
    (p : Purse) (ahead : List α) (request : α) (behind : List α) :
    let k := ahead.length / most
    let waiting := ahead.drop (k * most) ++ request :: behind
    ∃ q r batch rest, fifo t most k p (ahead ++ request :: behind) = some (q, waiting) ∧
      fifoBatch t most q waiting = some (r, batch, rest) ∧
      batch[ahead.length % most]? = some request ∧ r.at_ = p.at_ + (k + 1) * t.every := by
  dsimp only
  have div := Nat.div_add_mod' ahead.length most
  have offset := Nat.mod_lt ahead.length room
  obtain ⟨q, left, _, time⟩ := fifo_drained t some_ most (ahead.length / most) p (ahead ++ request :: behind)
  rw [List.drop_append_of_le_length (Nat.div_mul_le_self _ _)] at left
  obtain ⟨r, made, at'⟩ := next_batch t some_ q
  let waiting := ahead.drop (ahead.length / most * most) ++ request :: behind
  refine ⟨q, r, waiting.take most, waiting.drop most, left, ?_, ?_, ?_⟩
  · rw [fifoBatch, made, Option.map_some]
  · unfold waiting
    rw [List.getElem?_take_of_lt offset, List.getElem?_append_right (by rw [List.length_drop]; omega)]
    rw [List.length_drop, show ahead.length % most - (ahead.length - ahead.length / most * most) = 0 by omega]
    rfl
  · rw [at', time, Nat.succ_mul]
    omega

/-- Zero room permits spending the allowance while the entire queue waits. -/
#tooth tooth_no_room_no_service :
    let next := fun most => (fifoBatch ⟨1, 10, by decide⟩ most ⟨0, 0⟩ [7, 8, 9]).map (·.2)
    next 0 = some ([], [7, 8, 9]) ∧ next 2 = some ([7, 8], [9]) := by
  decide +kernel

/-- **An empty purse is a long wait**: with the terms of a public network and four deposits a batch, whoever comes behind 400 deposits is in the batch after 101 times four minutes, 6.7 hours, and in none before. -/
#tooth tooth_behind_four_hundred_deposits :
    let after := fun k => (drained ⟨50, 240000, by decide⟩ 4 k ⟨0, 0⟩ 401).map (·.2)
    after 1 = some 397 ∧ after 100 = some 1 ∧ after 101 = some 0 := by
  decide +kernel

/-- A payment for the settling is no request of the allowance: with none left the batch is made, and the purse is as it was. -/
theorem who_pays_does_not_wait (t : Terms) (p : Purse) (now : Nat) : p.batch t now true = some (p.now t now) := by simp [Purse.batch]

/-- **Without an allowance one lamport after another is a batch after another**: with a purse that is full again at once, a thousand deposits a thousand milliseconds apart are a thousand batches; with
ten at once and one in ten minutes they are eleven. -/
#tooth tooth_a_batch_for_every_lamport :
    let asks := (List.range 1000).map fun i => (1000 * i, false)
    (run ⟨1, 1, Nat.one_pos⟩ ⟨1, 0⟩ asks).2 = 1000 ∧ (run ⟨10, 600000, by decide⟩ ⟨10, 0⟩ asks).2 = 11 := by
  decide +kernel

#assert_std_axioms now_le run_bound spent_is_bounded nobody_waits_longer next_batch fifo_drained waits_for_those_ahead who_pays_does_not_wait
  tooth_no_room_no_service

end PanZk.Zkvm.SettlingPurse
