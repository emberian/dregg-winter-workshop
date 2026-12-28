-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileSteps

/-!
# What an accepted beginning, replacement and improvement did

With `agile_credits` (Fund and Deposit), `agile_step` and `agile_defer` this is every move of the entry.

* `agile_init`: the account begins under the verifier that was opened, at the root and with the steward that
  the call names, with no bounty and nothing that waits. Nothing is paid.
* `agile_replace`: the steward signed this very change. Bounty, inboxes and steward are as they were, the
  new verifier is in force and the root is written for it. Nothing is paid.
* `agile_improve`: steward and inboxes are as they were, and the root is written for the better verifier. The
  bounty fell by the prize, which is the reward for each step saved, up to the bounty, in a transaction of
  this account and the finder that the certificate names.

Each asked for its certificates (`Dag.Certificates`). Not here: what the new root of a beginning or of an
improvement opens to. `entryProg` evaluates the commitment, the invariant and the view for it.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (comp asked B)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64)
open PanZk.ZkLean.AgileVerifier (Code)

set_option autoImplicit false

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sponge : SpongeRel} {cs : List Word} {ret : Word} {rec : SRec}

structure Improved (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (sponge : SpongeRel) (cs : List Word) (ret : Word)
    (next : Dg) (codePtr : Word) (prize : Nat) : Prop where
  opened : ImplOpened H Q mem sponge (B mem 18).b next codePtr 0#64
  before : OpensHeld H Q (dgAt cs 0) (implOf H mem) (B mem 0) (B mem 2) (B mem 1).a (B mem 1).b (B mem 1).c
  /-- By the steps of the two programs, the one in force and the one that takes its place. -/
  prize_eq : ∃ ptr code rounds, ImplOpened H Q mem sponge ptr (B mem 22) code rounds ∧
    ∀ new old, CodeAt mem codePtr new → CodeAt mem code old → codeSteps new < codeSteps old ∧
      prize = min ((B mem 4).c.toNat * (codeSteps old - codeSteps new)) (B mem 1).a.toNat
  after : ∃ bounty gain : Word,
    Settled H Q mem ret (B mem 8) (B mem 9) (B mem 10) (B mem 11) (comp H next next) (B mem 15) (B mem 2)
      bounty (B mem 1).b (B mem 1).c gain 0#64 ∧
    bounty.toNat + prize = (B mem 1).a.toNat ∧ gain.toInt = -(prize : Int)
  agreed : Agreed H Q mem (dgAt cs 0) (recAt mem (mem ret).1) (spineWord mem (mem ret).2 1)

theorem Took.improves (t : Took H Q mem sponge cs ret) (kind : (B mem 1).d = 5#64) :
    ∃ next codePtr prize, Improved H Q mem sponge cs ret next codePtr prize := by
  obtain ⟨next, p, r, w, read, rfl, ⟨was, now, ⟨ptr, code, rounds, held, counted⟩, counted', fewer, amount⟩, settled⟩ := t.improved kind
  have le : w.toNat ≤ (B mem 1).a.toNat := by rw [amount]; exact Nat.min_le_right _ _
  obtain ⟨_, _, _, _, _, _, _, rfl, old, _⟩ := t.moved
  have small := t.small.1
  refine ⟨next, p, w.toNat, read, (old (by rw [kind]; decide)).2, ⟨ptr, code, rounds, held, fun a b ha hb => ?_⟩,
    ⟨_, _, settled, ?_, ?_⟩, t.agreed (.inl kind)⟩
  · rw [← code_counted b hb counted, ← code_counted a ha counted']
    exact ⟨fewer, amount⟩
  · rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact le)]; omega
  · have lt : w.toNat < lim := Nat.lt_of_le_of_lt le small
    have := lt_lim lt
    rw [BitVec.zero_sub, BitVec.toInt_neg, toInt_of_lt lt]
    apply Int.bmod_eq_of_le <;> omega

section
variable (hs : IsComp (comp H) (asked Q) sponge) (real : ∀ io, sponge io → realSponge 12 0x1f io)
  (run : BookSem agileBook mem sponge rec) (entry : rec.region = 19#64) (ok : rec.status = 0#64)
  (d : Dag.Registration) (pin : B mem 7 = d.name)
include hs real run entry ok d pin

/-- **An accepted beginning.** -/
theorem agile_init (kind : (B mem 1).d = 0#64) :
    dgAt rec.carry 0 = Dg.zero ∧
    (∃ next codePtr rounds, ImplOpened H Q mem sponge (B mem 18).b next codePtr rounds ∧
      Settled H Q mem rec.ret (B mem 8) (B mem 9) (B mem 10) (B mem 11) (comp H next next) (B mem 15) (B mem 21)
        0#64 0#64 0#64 0#64 0#64) ∧
    Dag.Certificates H Q mem sponge d (B mem 5) (B mem 6) :=
  have t := (Dag.entry_calls hs run entry ok).1
  ⟨t.init kind, t.begun kind, Dag.entry_registered hs real run entry ok d pin (.inl kind)⟩

/-- **An accepted replacement.** The context that the steward signed has the account before and after it. -/
theorem agile_replace (kind : (B mem 1).d = 4#64) :
    OpensHeld H Q (dgAt rec.carry 0) (implOf H mem) (B mem 0) (B mem 2) (B mem 1).a (B mem 1).b (B mem 1).c ∧
    (∃ next codePtr rounds, ImplOpened H Q mem sponge (B mem 18).b next codePtr rounds ∧
      HolderSigned H Q mem (B mem 2) (B mem 20).d (chain (comp H) [B mem 11, B mem 8, B mem 10,
        ⟨(B mem 9).a, (B mem 9).b, 0#64, 0#64⟩, dgAt rec.carry 0, recAt mem (mem rec.ret).1]) ∧
      Settled H Q mem rec.ret (B mem 8) (B mem 9) (B mem 10) (B mem 11) (comp H next next) (B mem 15) (B mem 2)
        (B mem 1).a (B mem 1).b (B mem 1).c 0#64 0#64) ∧
    Dag.Certificates H Q mem sponge d (B mem 5) (B mem 6) := by
  have t := (Dag.entry_calls hs run entry ok).1
  obtain ⟨_, _, _, _, _, _, _, rfl, old, _⟩ := t.moved
  exact ⟨(old (by rw [kind]; decide)).2, t.replaced kind, Dag.entry_registered hs real run entry ok d pin (.inr (.inl kind))⟩

/-- **An accepted improvement.** -/
theorem agile_improve (kind : (B mem 1).d = 5#64) :
    (∃ next codePtr prize, Improved H Q mem sponge rec.carry rec.ret next codePtr prize) ∧
      Dag.Certificates H Q mem sponge d (B mem 5) (B mem 6) :=
  ⟨(Dag.entry_calls hs run entry ok).1.improves kind, Dag.entry_registered hs real run entry ok d pin (.inr (.inr (.inl kind)))⟩

end

/-- Without the steward's signature of this very change nothing is replaced. -/
theorem replace_refuses_unsigned (hs : IsComp (comp H) (asked Q) sponge) (entry : rec.region = 19#64)
    (kind : (B mem 1).d = 4#64) (ok : rec.status = 0#64)
    (unsigned : ¬ HolderSigned H Q mem (B mem 2) (B mem 20).d (chain (comp H) [B mem 11, B mem 8, B mem 10,
      ⟨(B mem 9).a, (B mem 9).b, 0#64, 0#64⟩, dgAt rec.carry 0, recAt mem (mem rec.ret).1])) :
    ¬ BookSem agileBook mem sponge rec := fun run => by
  obtain ⟨_, _, _, _, signed, _⟩ := (Dag.entry_calls hs run entry ok).1.replaced kind
  exact unsigned signed

/-- An improvement by a program of as many steps as the one in force, or more, is none. -/
theorem improve_refuses_no_saving (hs : IsComp (comp H) (asked Q) sponge) (entry : rec.region = 19#64)
    (kind : (B mem 1).d = 5#64) (ok : rec.status = 0#64)
    (worse : ∀ next p q r c r', ImplOpened H Q mem sponge (B mem 18).b next p r → ImplOpened H Q mem sponge q (B mem 22) c r' →
      ∃ new old, CodeAt mem p new ∧ CodeAt mem c old ∧ codeSteps old ≤ codeSteps new) :
    ¬ BookSem agileBook mem sponge rec := fun run => by
  obtain ⟨_, _, _, h⟩ := (Dag.entry_calls hs run entry ok).1.improves kind
  obtain ⟨_, _, _, read, e⟩ := h.prize_eq
  obtain ⟨new, old, a, b, le⟩ := worse _ _ _ _ _ _ h.opened read
  exact Nat.not_lt_of_le le (e new old a b).1

#assert_std_axioms Took.improves agile_init agile_replace agile_improve replace_refuses_unsigned improve_refuses_no_saving

end PanZk.Zkvm.SolanaSquared.Agile
