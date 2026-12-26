-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import PanZk.Zkvm.ScoringDealer

/-!
# What a history of dealer proofs says

`scoringDealerCircuit_sat_sound` is of one proof under the market key: it opens two commitments to two books of the dealer, each its cash, its **cost** and its
inventory, and says of them that both have their cost in cash, that cash less cost did not go down, what cash went in and out, and that the cost of the later book is
enough for its inventory at the three rows of the market that the receiver checked.

Here the proofs are in a row, each beginning at the commitment where the last one ended (`Runs`), as a ledger takes them under one account.

* `Shown.step`: what one proof says, of two books (`Step`).
* `run_keeps_the_floor`: from a book that the founder knows to the last commitment, either two different books have one of the run's commitments (`Forked`), or
  the last commitment opens to a book whose cost is in its cash and whose cash less cost is at least the founder's.
* `run_loses_the_founding_cost_at_most`: so whatever the inventory is paid, the dealer has all the founder's cash but its first cost.
* `nothing_out_at_the_same_cost`: and no cash leaves a dealer whose cost is what it was.
* `ScoringDealerRunExample` has a run of one proof, the dealer's fixture.

**What this is not.** `keyless_dealer_solvency_and_bounded_loss` is of `DealerRule.check`, which decodes a commitment by a function `read` and bounds the debit by a
potential of the inventory alone. The circuit carries the cost in the book and compares cash less cost, and no theorem derives the one rule from the other. The
theorems here are of the circuit's rule. They are of commitments: that the ledger's account holds the commitment a run ends at is the ledger's to say.
-/

namespace PanZk.Zkvm.ScoringDealer

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl Dsig.Compiler.SlabCall Dsig.Compiler.SlabGadgets

set_option autoImplicit false

/-- What a commitment of the dealer opens to. -/
structure Book where
  cash : BitVec 64
  cost : BitVec 64
  inv0 : BitVec 64
  inv1 : BitVec 64
  inv2 : BitVec 64
  deriving DecidableEq, Repr

def Book.words (s : Book) : List (BitVec 64) := [s.cash, s.cost, s.inv0, s.inv1, s.inv2]

def Book.commit (s : Book) : List (BitVec 64) := turboShake1Block32 scoringDealerCommitTag s.words

def Book.inventory (s : Book) : List Nat := [s.inv0.toNat, s.inv1.toNat, s.inv2.toNat]

theorem Book.words_inj {s t : Book} (h : s.words = t.words) : s = t := by
  cases s
  cases t
  simp only [Book.words, List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- **What one proof says of the two books it opens**, in the words the receiver has: `pub` are the fifteen accounting words (two commitments, the liquidity at
8, cash out at 12, cash in at 13, the fee at 14) and the market's nine entries are the rows it checked. -/
structure Step (M : DealerMarket) (pub : List (BitVec 64)) (B A : Book) : Prop where
  before : pub.take 4 = B.commit
  after : (pub.drop 4).take 4 = A.commit
  had : B.cost.toNat ≤ B.cash.toNat
  has : A.cost.toNat ≤ A.cash.toNat
  floor : B.cash.toNat + A.cost.toNat ≤ A.cash.toNat + B.cost.toNat
  flow : B.cash.toNat + (pub.getD 13 0#64).toNat = A.cash.toNat + (pub.getD 12 0#64).toNat
  fee : (pub.getD 14 0#64).toNat ≤ (pub.getD 13 0#64).toNat
  rested : listMin A.inventory = 0
  /-- The later cost is enough for the later inventory at each of the market's three rows. -/
  priced : exp2Neg (pub.getD 8 0#64).toNat (stateInventory (M.entries.take 3) A.inventory + A.cost.toNat) +
      exp2Neg (pub.getD 8 0#64).toNat (stateInventory ((M.entries.drop 3).take 3) A.inventory + A.cost.toNat) +
      exp2Neg (pub.getD 8 0#64).toNat (stateInventory (M.entries.drop 6) A.inventory + A.cost.toNat) ≤ one + one / 64

/-- A proof under the market key, with the rows that the receiver checked against the market. -/
structure Shown (M : DealerMarket) where
  pub : List (BitVec 64)
  rows : List (BitVec 64)
  wit : Nat → BitVec 64
  len : pub.length = 15
  sat : marketScoringDealerCircuit.Sat (pub ++ rows) wit
  checked : M.check rows = true

theorem Shown.step {M : DealerMarket} (x : Shown M) : ∃ B A : Book, Step M x.pub B A := by
  obtain ⟨commitB, commitA, b, kappa, kappaPrime, bpsDenom, debitOut, cashIn, fee, cashB, costB, invB0, invB1, invB2, cashA, costA, invA0, invA1, invA2,
    p0, p1, p2, w0, w1, w2, pay00, pay01, pay02, pay10, pay11, pay12, pay20, pay21, pay22,
    -, -, -, entries, -, -, io, cb, ca, -, ⟨had, has, floor, flow, fee_, rested⟩, -, -, -, priced⟩ :=
    scoringDealerCircuit_sat_sound M x.len x.sat x.checked
  subst cb ca
  refine ⟨⟨cashB, costB, invB0, invB1, invB2⟩, ⟨cashA, costA, invA0, invA1, invA2⟩, ?_⟩
  rw [io]
  refine ⟨rfl, rfl, had, has, floor, flow, fee_, rested, ?_⟩
  rw [← entries]
  exact priced

/-- Proofs in a row, from one commitment to another: each begins where the last one ended. -/
inductive Runs (M : DealerMarket) : List (BitVec 64) → List (Shown M) → List (BitVec 64) → Prop
  | refl (c : List (BitVec 64)) : Runs M c [] c
  | step (x : Shown M) {rest : List (Shown M)} {d : List (BitVec 64)} (later : Runs M ((x.pub.drop 4).take 4) rest d) :
      Runs M (x.pub.take 4) (x :: rest) d

/-- The commitments that a run passes: where it begins, and where each of its proofs ends. -/
def passed {M : DealerMarket} (c : List (BitVec 64)) (xs : List (Shown M)) : List (List (BitVec 64)) :=
  c :: xs.map fun x => (x.pub.drop 4).take 4

/-- Two different books have the commitment `c`. -/
def Forked (c : List (BitVec 64)) : Prop := ∃ a b : Book, a ≠ b ∧ a.commit = c ∧ b.commit = c

/-- **A run keeps the floor.** The founder knows the book `B` of the commitment where the run begins. Then two different books have one of the commitments that
the run passes, or the last commitment opens to a book that has its cost in cash and whose cash less cost is at least the founder's. -/
theorem run_keeps_the_floor {M : DealerMarket} {c d : List (BitVec 64)} {xs : List (Shown M)} (run : Runs M c xs d) :
    ∀ B : Book, B.commit = c → B.cost.toNat ≤ B.cash.toNat →
      (∃ e ∈ passed c xs, Forked e) ∨
        ∃ F : Book, F.commit = d ∧ F.cost.toNat ≤ F.cash.toNat ∧ B.cash.toNat + F.cost.toNat ≤ F.cash.toNat + B.cost.toNat := by
  induction run with
  | refl c => exact fun B opens had => .inr ⟨B, opens, had, Nat.le_refl _⟩
  | @step x rest d later ih =>
    intro B opens _
    obtain ⟨B', A, s⟩ := x.step
    by_cases same : B' = B
    · subst same
      rcases ih A s.after.symm s.has with ⟨e, mem, forked⟩ | ⟨F, last, has, floor⟩
      · exact .inl ⟨e, List.mem_cons_of_mem _ mem, forked⟩
      · exact .inr ⟨F, last, has, by have := s.floor; omega⟩
    · exact .inl ⟨_, List.mem_cons_self, B', B, same, s.before.symm, opens⟩

/-- **The dealer loses its founding cost at most**, whatever its inventory is paid: at the end of a run the cash and the worth `paid` of the inventory are
together all the founder's cash but the cost of the founder's book. -/
theorem run_loses_the_founding_cost_at_most {M : DealerMarket} {c d : List (BitVec 64)} {xs : List (Shown M)} (run : Runs M c xs d)
    {B : Book} (opens : B.commit = c) (had : B.cost.toNat ≤ B.cash.toNat) :
    (∃ e ∈ passed c xs, Forked e) ∨
      ∃ F : Book, F.commit = d ∧ ∀ paid : Nat, (B.cash.toNat : Int) - ((F.cash.toNat : Int) + paid) ≤ B.cost.toNat := by
  rcases run_keeps_the_floor run B opens had with forked | ⟨F, last, -, floor⟩
  · exact .inl forked
  · exact .inr ⟨F, last, fun paid => by omega⟩

/-- **Nothing goes out of a dealer at the same cost**: where the last book's cost is the founder's at least, its cash is too. -/
theorem nothing_out_at_the_same_cost {M : DealerMarket} {c d : List (BitVec 64)} {xs : List (Shown M)} (run : Runs M c xs d)
    {B : Book} (opens : B.commit = c) (had : B.cost.toNat ≤ B.cash.toNat) :
    (∃ e ∈ passed c xs, Forked e) ∨ ∃ F : Book, F.commit = d ∧ (B.cost.toNat ≤ F.cost.toNat → B.cash.toNat ≤ F.cash.toNat) :=
  (run_keeps_the_floor run B opens had).imp id fun ⟨F, last, _, floor⟩ => ⟨F, last, fun _ => by omega⟩

#assert_std_axioms Book.words_inj Shown.step run_keeps_the_floor run_loses_the_founding_cost_at_most nothing_out_at_the_same_cost

end PanZk.Zkvm.ScoringDealer
