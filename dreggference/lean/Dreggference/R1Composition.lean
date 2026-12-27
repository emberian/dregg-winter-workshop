-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Bushel.R1Authorization
import Dreggference.R1Schedule
import Dreggference.R1Delivery

/-!
# From selected Bushel observations to the R1 worker's one-shot claim

One funded channel, primary or replacement. `Leg` indexes private commit
witnesses by the number of groups already paid. A new Bushel is opened
for each group. Nat encodes the opaque buyer identifiers losslessly so
the same worker and leaf index the session predicates.

The host must supply the authenticated order and selected history for
this job, including the R1Authorization host checks and an exact event
cut for this terminal answer and frame. Funding, hash preimage access,
proof admission and atomic consumption of the same unspent leaf remain
external. Settlement is conditional on this claim landing first. No
assumption of a reply to the buyer, an acknowledgment, or a live buyer.
-/

namespace Dreggference.R1Composition
open R1Session R1Delivery
open PanZk.Bushel.AgentContinuation.R1Authorization
set_option autoImplicit false

structure Leg (D E : Type) where
  order : Order Nat
  host : Nat → Host D Nat E
  rows : Nat → List (Row Nat E)
  winner : Nat → Decision D Nat
  release : Nat → Release Nat
  terminal : Nat

variable {D E : Type} [DecidableEq D] (b : Leg D E)

def accepted (k : Nat) : Prop :=
  authorize (b.host k) b.order k (k+1) (b.rows k) (b.winner k) b.terminal =
    some (b.release k)

/-- Replay the selected groups in cursor order. Compare every field of
the recorded release with what the host authorized for that group. -/
def checkReleases (tick : Nat) : Bool :=
  (List.range tick).all fun k =>
    match authorize (b.host k) b.order k (k+1) (b.rows k) (b.winner k) b.terminal with
    | none => false
    | some r => r.leaf == (b.release k).leaf && r.tick == (b.release k).tick &&
        r.increment == (b.release k).increment

theorem accepted_of_check {tick k : Nat} (ok : checkReleases b tick = true) (lt : k < tick) :
    accepted b k := by
  unfold checkReleases at ok
  have pass := List.all_eq_true.mp ok k (List.mem_range.mpr lt)
  unfold accepted
  split at pass
  · contradiction
  next r eq =>
    simp only [Bool.and_eq_true, beq_iff_eq] at pass
    rw [eq]
    exact congrArg some (by
      have ext : ∀ x y : Release Nat, x.leaf = y.leaf → x.tick = y.tick →
          x.increment = y.increment → x = y := by
        rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl rfl
        rfl
      exact ext _ _ pass.1.1 pass.1.2 pass.2)

/-- Evidence at an absolute matrix index, including its position in the
actual selected image and both commitment folds. -/
def Checked (worker leaf matrix : Nat) : Prop :=
  worker = b.order.worker ∧ leaf = b.order.leaf ∧
  ∃ k, ∃ i : Fin 24, ∃ x, accepted b k ∧
    matrix = first b.order k + i.val ∧ (b.rows k)[i.val]? = some x ∧
    Bound (b.host k) b.order k i.val x ∧
    (b.winner k).state = replay (b.host k) b.order k 0
      (initial (b.host k) b.order k) (b.rows k) ∧ (b.winner k).state.spent = 0

def Delivered (earlier : List Event) (worker leaf : Nat) : Prop :=
  published earlier b.order.worker b.order.leaf worker leaf ∧
    ∃ k, accepted b k ∧ (b.winner k).delivery = some b.terminal

/-- Construct the schedule's prefix from individual observation groups.
A nonterminal prefix needs no result publication. At the terminal cut
both the authenticated digest and prior publication are required. -/
theorem prefix_of_groups {base tick : Nat} {earlier : List Event}
    (terms : b.order.capacity = capacity base)
    (groups : ∀ k, k < tick → accepted b k)
    (cut : base + tick = 4 → ordered (.earned :: earlier) = true) :
    Prefix (Checked b) (Delivered b earlier) b.order.worker b.order.leaf base tick := by
  induction tick with
  | zero => exact .zero
  | succ k ih =>
    have ok := groups k (Nat.lt_succ_self k)
    obtain ⟨limit, align, rows, delivery⟩ :=
      for_advance (b.host k) b.order (base := base) ok terms
    have prior := ih (fun j lt => groups j (by omega)) (by intro last; omega)
    apply Policy.advance prior (Policy.complete (Nat.succ_pos _) limit)
    · intro i
      obtain ⟨x, atIndex, bound⟩ := rows i
      obtain ⟨_, _, _, _, _, _, _, _, _, roots, zero, _⟩ :=
        authorize_sound (b.host k) b.order ok
      refine ⟨rfl, rfl, k, i, x, ok, ?_, atIndex, bound, roots, zero⟩
      exact congrArg (fun m => m + i.val) align.symm
    · intro terminal
      have last : base + (k+1) = 4 := of_decide_eq_true terminal
      obtain ⟨answer, pin, _⟩ := terminal_requires_publication [] earlier (cut last)
      exact ⟨⟨rfl, rfl, answer, pin⟩, k, ok, delivery last⟩

/-- Each local release increases the cumulative claim by exactly two.
No local debit accompanies it. Once this voucher lands, even arbitrary
retries, timeouts or rival claims cannot produce another transfer. -/
theorem earned_split {base tick : Nat} {earlier : List Event}
    (terms : b.order.capacity = capacity base)
    (groups : ∀ k, k < tick → accepted b k)
    (cut : base + tick = 4 → ordered (.earned :: earlier) = true)
    (pos : 0 < tick) {W : Type} [DecidableEq W] {hash : W → W} {word root : W}
    (voucher : TabEscrow.iter hash tick word = root) (now : Nat) (rest : List (Attempt W)) :
    transfers hash base root none (⟨now, tick, word⟩ :: rest) =
      [⟨tick * 2, (capacity base - tick) * 2⟩] ∧
    (∀ k, k < tick → (b.release k).leaf = b.order.leaf ∧
      (b.release k).tick = k + 1 ∧ (b.release k).increment = 2 ∧
      (b.winner k).state.spent = 0) ∧
    (∀ m, 24 * base ≤ m → m < 24 * (base + tick) →
      Checked b b.order.worker b.order.leaf m) ∧
    (base + tick = 4 → Delivered b earlier b.order.worker b.order.leaf) := by
  have work := prefix_of_groups b terms groups cut
  obtain ⟨bound, terminal⟩ := work.bounds pos
  refine ⟨?_, ?_, work.covered, terminal⟩
  · have paid := Policy.settle work pos voucher now (Policy.complete pos bound)
    change spend hash base root none now tick word =
      some ⟨tick * 2, (capacity base - tick) * 2⟩ at paid
    simp only [transfers, paid, closed]
  · intro k lt
    obtain ⟨leaf, next, _, _, price, _, _, _, _, _, zero, _⟩ :=
      authorize_sound (b.host k) b.order (groups k lt)
    exact ⟨leaf, next, price, zero⟩

#assert_std_axioms prefix_of_groups earned_split

end Dreggference.R1Composition
