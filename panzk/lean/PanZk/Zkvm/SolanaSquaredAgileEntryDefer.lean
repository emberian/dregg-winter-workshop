-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileDagTrace

/-!
# What an accepted deferral did

`agile_defer` is about move 6 of the entry. The account was a committed one. Its root, its steward and
both inboxes are as they were, and so is the verifier that the root is written for (block 23). In force
is now the verifier whose program is at block 18, of one message. The bounty fell by what the account
paid, and by no more than there was. The three certificates were checked: the admission of that verifier,
the equivalence that names the finder at block 12, and the change of layout, the last two from the
verifier that the root is written for.

The prize is the reward for each step saved over the verifier in force, up to the bounty, and the
transaction is of the account and the one at block 12. The steps are what region 13 counted, which are the
program's own (`Deferred.prize_of_steps` in `SolanaSquaredAgileSteps`).
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (comp asked B)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64)

set_option autoImplicit false

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sponge : SpongeRel} {cs : List Word} {ret : Word} {rec : SRec}

/-- What a deferral leaves and what it pays. `next` is the digest of the verifier now in force. -/
structure Deferred (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (sponge : SpongeRel) (cs : List Word) (ret : Word)
    (next : Dg) (codePtr : Word) (prize : Nat) : Prop where
  committed : (B mem 4).b = 1#64
  opened : ImplOpened H Q mem sponge (B mem 18).b next codePtr 0#64
  before : OpensHeld H Q (dgAt cs 0) (implOf H mem) (B mem 0) (B mem 2) (B mem 1).a (B mem 1).b (B mem 1).c
  /-- The reward at block 4 for each step that it takes less than the verifier in force did, up to the bounty. -/
  prize_eq : ∃ was now, InForce H Q mem sponge was ∧ StepsRead mem sponge codePtr now ∧ now.toNat < was.toNat ∧
    prize = min ((B mem 4).c.toNat * (was.toNat - now.toNat)) (B mem 1).a.toNat
  after : ∃ bounty gain : Word,
    Settled H Q mem ret (B mem 8) (B mem 9) (B mem 10) (B mem 11) (comp H next (B mem 23)) (B mem 0) (B mem 2)
      bounty (B mem 1).b (B mem 1).c gain 0#64 ∧
    bounty.toNat + prize = (B mem 1).a.toNat ∧ gain.toInt = -(prize : Int)
  /-- The transaction is of this account and the one at block 12, whom the certificate names, and of this very change. -/
  agreed : Agreed H Q mem (dgAt cs 0) (recAt mem (mem ret).1) (spineWord mem (mem ret).2 1)

theorem Took.defers (t : Took H Q mem sponge cs ret) (kind : (B mem 1).d = 6#64) :
    ∃ next codePtr prize, Deferred H Q mem sponge cs ret next codePtr prize := by
  obtain ⟨next, p, r, w, ⟨comm, _, read, rfl, was, now, held, counted, fewer, amount⟩, settled⟩ := t.deferred kind
  have le : w.toNat ≤ (B mem 1).a.toNat := by rw [amount]; exact Nat.min_le_right _ _
  obtain ⟨_, _, _, _, _, _, _, rfl, old, _⟩ := t.moved
  have small := t.small.1
  refine ⟨next, p, w.toNat, comm, read, (old (by rw [kind]; decide)).2, ⟨was, now, held, counted, fewer, amount⟩,
    ⟨_, _, settled, ?_, ?_⟩, t.agreed (.inr kind)⟩
  · rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact le)]; omega
  · have lt : w.toNat < lim := Nat.lt_of_le_of_lt le small
    have := lt_lim lt
    rw [BitVec.zero_sub, BitVec.toInt_neg, toInt_of_lt lt]
    apply Int.bmod_eq_of_le <;> omega

/-- **An accepted deferral.** `d` is the registered verifier of certificates, which the account's terms name. -/
theorem agile_defer (hs : IsComp (comp H) (asked Q) sponge) (real : ∀ io, sponge io → realSponge 12 0x1f io)
    (run : BookSem agileBook mem sponge rec) (entry : rec.region = 19#64) (ok : rec.status = 0#64)
    (kind : (B mem 1).d = 6#64) (d : Dag.Registration) (pin : B mem 7 = d.name) :
    (∃ next codePtr prize, Deferred H Q mem sponge rec.carry rec.ret next codePtr prize) ∧
      Dag.Certificates H Q mem sponge d (B mem 5) (B mem 6) :=
  ⟨(Dag.entry_calls hs run entry ok).1.defers kind,
    Dag.entry_registered hs real run entry ok d pin (.inr (.inr (.inr kind)))⟩

/-- A state that everybody sees is moved by `Improve`. -/
theorem defer_refuses_opened (hs : IsComp (comp H) (asked Q) sponge) (entry : rec.region = 19#64)
    (kind : (B mem 1).d = 6#64) (opened : (B mem 4).b = 0#64) (ok : rec.status = 0#64) :
    ¬ BookSem agileBook mem sponge rec := fun run => by
  obtain ⟨_, _, _, h⟩ := (Dag.entry_calls hs run entry ok).1.defers kind
  exact absurd (opened.symm.trans h.committed) (by decide)

/-- Nobody but the holder moves the root. -/
theorem defer_refuses_another_root (hs : IsComp (comp H) (asked Q) sponge) (entry : rec.region = 19#64)
    (kind : (B mem 1).d = 6#64) (moved : B mem 15 ≠ B mem 0) (ok : rec.status = 0#64) :
    ¬ BookSem agileBook mem sponge rec := fun run => by
  obtain ⟨_, _, _, _, h, _⟩ := (Dag.entry_calls hs run entry ok).1.deferred kind
  exact moved h.2.1

#assert_std_axioms Took.defers agile_defer defer_refuses_opened defer_refuses_another_root

end PanZk.Zkvm.SolanaSquared.Agile
