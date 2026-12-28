-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceLoaded
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAssignOwner

/-! Replay the ledger projection of the posted System Assign. A ticket
carries the region-44 reading, its program lookup and its deployment.
The handler takes the payer and target from the posted words and the
old balance from the wallet. It computes the transaction and debits one
signature before checking both columns. It cannot delegate an ordered
write to the original backend.

This is the message-level reader. The book checks the header privileges,
but does not demote reserved keys. The bank receiver uses addAssignments
to restrict the actual visits. Authentication of the posted payload
remains with the inbox. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.Assignment

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel} {P : Type}
  {m : Heap} {p q : Word} {y inst root : Dg}

structure Input where
  words : Nat → Word
  salt : Dg
  slot : Word
  funds : Nat

namespace Input

variable (x : Input)

def payer : Dg := ⟨half x.words 1, half x.words 2, half x.words 3, half x.words 4⟩
def lifetime : Dg := ⟨half x.words 9, half x.words 10, half x.words 11, half x.words 12⟩
def owner : Dg := ⟨fifth x.words 14, fifth x.words 15, fifth x.words 16, fifth x.words 17⟩

/-- Exactly one instruction, payer at index zero and System at index one.
The lower bound is the empty account's rent floor after the debit. -/
def valid : Bool :=
  decide (x.words 0 = 0x3130444c50515353#64 ∧ x.words 1 &&& 0xffffffff#64 = 0x02010001#64 ∧
    [half x.words 5, half x.words 6, half x.words 7, half x.words 8] = Dg.zero.words ∧
    x.words 13 >>> 32 = 0x00010101#64 ∧ x.words 14 &&& 0xffffffffff#64 = 0x124#64 ∧
    128 * 2575 + 5000 ≤ x.funds ∧ x.funds < 2^57 + 5000)

def replay (H : Comp) : SvmStatement where
  tx := wide (chain H [H x.salt Dg.zero, x.payer])
  slot := x.slot.toNat
  before := [(wide x.payer, some (.svm x.funds none (wide (dataHashSpec Dg.zero (0, [])))))]
  after := [(wide x.payer, .svm (x.funds - 5000) none (wide (dataHashSpec x.owner (0, []))))]
  calls := []
  exits := []
  fee := 5000

theorem underfunded (low : x.funds < 128 * 2575 + 5000) : x.valid = false := by
  simp [valid, Nat.not_le.mpr low]

end Input

abbrev Visit (H : Comp) (Q : Asked) (m : Heap) (sponge : SpongeRel) (p : Word) (y : Dg) (q : Word) :=
  Witness H Q m sponge (Called m sponge 34) p y q

def Witness.input (a : Visit H Q m sponge p y q) : Input :=
  ⟨MlDsaBook.wd m a.msg, a.salt, a.slot, (a.lam + feeW).toNat⟩

def Witness.statement (a : Visit H Q m sponge p y q) :=
  stOf a.tx a.slot feeW (items a.payer a.owner a.lam)

theorem Witness.valid (a : Visit H Q m sponge p y q) : a.input.valid = true := by
  apply decide_eq_true
  refine ⟨a.payload.domain, a.payload.header, a.payload.system, a.payload.instruction,
    a.payload.opcode, ?_, ?_⟩
  all_goals
    simp only [input, a.effects.fee]
    have := a.effects.rent
    have := a.effects.bounded
    omega

theorem Witness.replay (a : Visit H Q m sponge p y q) :
    a.input.replay H = a.statement := by
  have payer : a.input.payer = a.payer := a.payload.signer.symm
  have owner : a.input.owner = a.owner := a.payload.target.symm
  have funds : a.input.funds = a.lam.toNat + 5000 := a.effects.fee
  unfold Input.replay
  rw [payer, owner, funds, Nat.add_sub_cancel,
    show chain H [H a.input.salt Dg.zero, a.payer] = a.tx from a.effects.transaction.symm]
  simp only [statement, stOf, items, EvItem.write?, EvItem.call?, EvItem.exit?, List.filterMap_cons,
    List.filterMap_nil, List.map_cons, List.map_nil, wallet, given, a.effects.fee, dataHash_empty]
  <;> rfl

structure Ticket (H : Comp) (Q : Asked) (sponge : SpongeRel) where
  mem : Heap
  atInst : Dg
  atRoot : Dg
  ptr : Word
  claim : Dg
  next : Word
  visit : Visit H Q mem sponge ptr claim next
  deployment : Deployment H Q mem atRoot
  manifest : Manifest mem sponge atInst

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.Assignment

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

def sameStatement (a b : SvmStatement) : Bool :=
  decide (a.tx = b.tx ∧ a.slot = b.slot ∧ a.fee = b.fee ∧ a.before = b.before ∧
    a.after = b.after ∧ a.calls = b.calls ∧ a.exits = b.exits)

theorem sameStatement_iff (a b : SvmStatement) : sameStatement a b = true ↔ a = b := by
  cases a; cases b
  simp only [sameStatement, decide_eq_true_eq, SvmStatement.mk.injEq]
  constructor <;> rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> simp

#assert_std_axioms sameStatement_iff

end PanZk.Zkvm.SolanaSquared.SbpfEvidence

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.Assignment

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel} {P : Type}
  {inst root : Dg}

def Ticket.check (t : Ticket H Q sponge) (inst root : Dg) (sv : SvmStatement) : Bool :=
  decide (inst = t.atInst ∧ root = t.atRoot) && t.visit.input.valid &&
    sameStatement sv (t.visit.input.replay H)

theorem Ticket.check_iff (t : Ticket H Q sponge) (sv : SvmStatement) :
    t.check inst root sv = true ↔ inst = t.atInst ∧ root = t.atRoot ∧ sv = t.visit.statement := by
  simp only [check, t.visit.valid, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    sameStatement_iff, t.visit.replay, and_assoc]

theorem Ticket.reject (t : Ticket H Q sponge) (sv : SvmStatement)
    (bad : inst ≠ t.atInst ∨ root ≠ t.atRoot ∨ sv.fee ≠ 5000 ∨ sv.after ≠ t.visit.statement.after) :
    t.check inst root sv = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨rfl, rfl, rfl⟩ := t.check_iff sv |>.mp h
  rcases bad with h | h | h | h <;> exact h rfl

def withHandler (H : Comp) (Q : Asked) (sponge : SpongeRel)
    (inst root : Dg) (be : Backend P) : Backend (P ⊕ Ticket H Q sponge) where
  builtin st p := p.elim (be.builtin st) fun _ => false
  bytecode st p := p.elim (be.bytecode st) fun _ => false
  ordered st p := p.elim (fun _ => false) fun t => t.check inst root st
  leg vk st p := p.elim (be.leg vk st) fun _ => false
  handover vk tx k n next p := p.elim (be.handover vk tx k n next) fun _ => false
  floor f vk p := p.elim (be.floor f vk) fun _ => false
  stuck r d p := p.elim (be.stuck r d) fun _ => false

theorem reads (be : Dg → Dg → Backend P) :
    ReadsAssignment H Q sponge (fun i r => withHandler H Q sponge i r (be i r)) := by
  intro mem i r ptr claim next a opened manifest
  let t : Ticket H Q sponge := ⟨mem, i, r, ptr, claim, next, a, opened, manifest⟩
  exact ⟨.inr t, (t.check_iff (inst := i) (root := r) a.statement).mpr ⟨rfl, rfl, rfl⟩⟩

theorem accepts (A : AssignmentDomain H Q sponge) (be : Dg → Dg → Backend P) :
    AcceptsAssignments A (fun i r => withHandler H Q sponge i r (be i r)) := by
  intro mem i r ptr claim next a opened manifest _
  exact reads be mem i r ptr claim next a opened manifest

theorem handler_sigs {be : Backend P} (h : TakesSigs H Q be inst) :
    TakesSigs H Q (withHandler H Q sponge inst root be) inst where
  leg tx key com d0 a d1 before vk nonce slot u ps path few still ok :=
    let ⟨p, hp⟩ := h.leg tx key com d0 a d1 before vk nonce slot u ps path few still ok
    ⟨.inl p, hp⟩
  change vk key next n ps path few hu ok :=
    let ⟨p, hp⟩ := h.change vk key next n ps path few hu ok
    ⟨.inl p, hp⟩

#assert_std_axioms Input.underfunded Witness.valid Witness.replay Ticket.check_iff Ticket.reject reads accepts handler_sigs

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.Assignment
