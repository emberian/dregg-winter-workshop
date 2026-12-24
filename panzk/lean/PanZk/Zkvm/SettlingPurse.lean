-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# What strangers can make an operator spend

A batch costs whoever settles it the same whatever is in it, so a deposit of one lamport can cost its receiver what a hundred transfers do. The operator settles out of an allowance: `burst` batches at
once, and one more every `every` milliseconds (Rust `core::purse::Purse`). A batch in which somebody pays for the settling (an exit to `settlerName`, `SolanaSquaredBook/SettlerPay`) takes nothing out of
it, and is made at once. A batch that nobody pays for waits for the allowance.

* `spent_is_bounded`: whoever sends whatever, by time `t` the operator settled at most `burst + t / every` batches that nobody paid for.
* `nobody_waits_longer`: what comes in when the allowance is used up is in a batch after at most `every`, whoever else sends what: all that waits is in that batch.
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

/-- A batch at `now`: `paid` when somebody pays for its settling. `none`: it waits. -/
def Purse.batch (t : Terms) (p : Purse) (now : Nat) (paid : Bool) : Option Purse :=
  let q := p.now t now
  if paid then some q else if q.ready = 0 then none else some ⟨q.ready - 1, q.at_⟩

/-- Batches that are asked for at some times, in order: the purse after them, and how many were made that nobody paid for. -/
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

/-- **Strangers spend no more than the allowance.** From a full purse at time 0, of any requests up to time `end_`, whoever made them and in whatever order: the batches that nobody paid for are at most
`burst` and one for every `every` of the time. -/
theorem spent_is_bounded (t : Terms) (l : List (Nat × Bool)) (end_ : Nat) (h : ∀ x ∈ l, x.1 ≤ end_) : (run t ⟨t.burst, 0⟩ l).2 ≤ t.burst + end_ / t.every := by
  have b := run_bound t l ⟨t.burst, 0⟩ end_ h (Nat.zero_le _)
  dsimp only at b
  have : (run t ⟨t.burst, 0⟩ l).2 ≤ (t.burst * t.every + end_) / t.every := (Nat.le_div_iff_mul_le t.pos).2 (by omega)
  rwa [Nat.mul_comm, Nat.mul_add_div t.pos] at this

/-- **Nobody waits longer than one allowance.** `every` after a purse was reckoned, a batch is made of whatever waits. -/
theorem nobody_waits_longer (t : Terms) (some_ : 0 < t.burst) (p : Purse) (now : Nat) (h : p.at_ + t.every ≤ now) : (p.batch t now false).isSome = true := by
  have more : 1 ≤ (now - p.at_) / t.every := (Nat.le_div_iff_mul_le t.pos).2 (by omega)
  have ready : (p.now t now).ready ≠ 0 := by
    unfold Purse.now
    simp only
    split <;> dsimp only <;> omega
  simp [Purse.batch, ready]

/-- A payment for the settling is no request of the allowance: with none left the batch is made, and the purse is as it was. -/
theorem who_pays_does_not_wait (t : Terms) (p : Purse) (now : Nat) : p.batch t now true = some (p.now t now) := by simp [Purse.batch]

/-- **Without an allowance one lamport after another is a batch after another**: with a purse that is full again at once, a thousand deposits a thousand milliseconds apart are a thousand batches; with
ten at once and one in ten minutes they are eleven. -/
#tooth tooth_a_batch_for_every_lamport :
    let asks := (List.range 1000).map fun i => (1000 * i, false)
    (run ⟨1, 1, Nat.one_pos⟩ ⟨1, 0⟩ asks).2 = 1000 ∧ (run ⟨10, 600000, by decide⟩ ⟨10, 0⟩ asks).2 = 11 := by
  decide +kernel

#assert_std_axioms now_le run_bound spent_is_bounded nobody_waits_longer who_pays_does_not_wait

end PanZk.Zkvm.SettlingPurse
