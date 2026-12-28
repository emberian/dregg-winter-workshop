-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAssignHandler
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputRun

/-! An ordered receiver for the ledger projection of region 25. Its
typed ticket retains the program opening, sparse run and checked rows.
It recomputes the transaction from the non-program keys, reads the slot
at the message pointer and checks the full statement, including the fee.
The bank interpretation still belongs to the SolanaLift receiver. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel} {P : Type}
  {mem : Heap} {inst root y : Dg} {p q : Word} {rows : List AccountRow}

theorem JoinedRun.slot_read (r : JoinedRun H Q mem sponge p y q) :
    r.slot = (mem (p + 1#64)).1 := by
  rw [JoinedRun.slot, r.read]
  exact (heapWords_getD mem p 9 1 (by decide)).1

theorem JoinedRun.Projection.size {r : JoinedRun H Q mem sponge p y q}
    (pr : r.Projection (CurveOk mem) rows) :
    1 < rows.length ∧ rows.length < 128 := by
  have len := congrArg List.length pr.accounts.indices
  rw [List.length_map, List.length_range, ← r.msg, ← r.parsed.count] at len
  rw [len]
  exact ⟨r.parsed.lower, r.parsed.upper⟩

/-- Program rows are omitted by the statement. Nevertheless it cannot
be empty. With no writes both native totals would be zero. -/
theorem JoinedRun.Projection.writes {r : JoinedRun H Q mem sponge p y q}
    (pr : r.Projection (CurveOk mem) rows) :
    let sv := stOf r.tx r.slot feeW (.posted :: rows.flatMap AccountRow.items)
    sv.before ≠ [] ∧ sv.after ≠ [] := by
  have bal := r.native_balance pr.accounts
  let items := EvItem.posted :: rows.flatMap AccountRow.items
  have writes : items.filterMap EvItem.write? ≠ [] := by
    intro none
    change net ((stOf r.tx r.slot feeW items).before.flatMap fun w => heldBy w.2) native =
      net ((stOf r.tx r.slot feeW items).after.flatMap fun w => w.2.holds) native +
        (stOf r.tx r.slot feeW items).fee at bal
    simp only [stOf, none, List.map_nil, List.flatMap_nil, net] at bal
    exact (by decide : ¬ ((0 : Int) = 0 + (feeW.toNat : Int))) bal
  dsimp only [stOf]
  exact ⟨fun h => writes (List.map_eq_nil_iff.mp h), fun h => writes (List.map_eq_nil_iff.mp h)⟩

namespace RowReceiver

def atSlot (H : Comp) (Q : Asked) (sponge : SpongeRel) (slot : Word) : Domain H Q sponge :=
  fun _ _ _ _ _ _ r rs => r.slot = slot ∧ 1 < rs.length ∧ rs.length < 128

structure Ticket (H : Comp) (Q : Asked) (sponge : SpongeRel) where
  m : Heap
  instanceId : Dg
  ledger : Dg
  ptr : Word
  claim : Dg
  next : Word
  run : JoinedRun H Q m sponge ptr claim next
  entries : List AccountRow
  deployment : Deployment H Q m ledger
  manifest : Manifest m sponge instanceId
  selection : Selected H Q m sponge ledger run.key (run.advice.getD 11 0#64) run.layout.ptr
  sparse : SparseLifted m sponge (run.advice.getD 0 0#64) run.machine.ret
  projection : run.Projection (CurveOk m) entries

namespace Ticket

variable (t : Ticket H Q sponge)

def statement : SvmStatement :=
  stOf t.run.tx t.run.slot feeW (.posted :: t.entries.flatMap AccountRow.items)

def replay : SvmStatement :=
  stOf (chainFrom H (txSeed H t.run.effects.salt) (t.entries.flatMap AccountRow.keys))
    (t.m (t.ptr + 1#64)).1 feeW (.posted :: t.entries.flatMap AccountRow.items)

theorem replay_eq : t.replay = t.statement := by
  rw [replay, ← t.projection.txEq, ← t.run.slot_read]
  rfl

def check (expected : Option Word) (i r : Dg) (sv : SvmStatement) : Bool :=
  decide (i = t.instanceId ∧ r = t.ledger ∧
    (expected = none ∨ expected = some (t.m (t.ptr + 1#64)).1) ∧
    1 < t.entries.length ∧ t.entries.length < 128 ∧ sv.before ≠ [] ∧ sv.after ≠ [] ∧
    net (sv.before.flatMap fun w => heldBy w.2) native =
      net (sv.after.flatMap fun w => w.2.holds) native + sv.fee) &&
    sameStatement sv t.replay

theorem check_iff {expected : Option Word} {sv : SvmStatement} :
    t.check expected inst root sv = true ↔
      inst = t.instanceId ∧ root = t.ledger ∧
      (expected = none ∨ expected = some t.run.slot) ∧ sv = t.statement := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, sameStatement_iff,
    t.replay_eq, ← t.run.slot_read]
  constructor
  · exact fun ⟨⟨i, r, slot, _⟩, st⟩ => ⟨i, r, slot, st⟩
  · rintro ⟨i, r, slot, rfl⟩
    exact ⟨⟨i, r, slot, t.projection.size.1, t.projection.size.2, t.projection.writes.1,
      t.projection.writes.2, t.run.native_balance t.projection.accounts⟩, rfl⟩

theorem reject {slot : Word} {sv : SvmStatement}
    (bad : slot ≠ t.run.slot ∨ inst ≠ t.instanceId ∨ root ≠ t.ledger ∨
      sv.tx ≠ wide t.run.tx ∨ sv.after = [] ∨ sv.fee ≠ 5000) :
    t.check (some slot) inst root sv = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨rfl, rfl, matchSlot, rfl⟩ := t.check_iff.mp accepted
  have exactSlot := Option.some.inj (matchSlot.resolve_left (by simp))
  rcases bad with wrong | wrong | wrong | wrong | empty | wrong
  · exact wrong exactSlot
  · exact wrong rfl
  · exact wrong rfl
  · exact wrong rfl
  · exact t.projection.writes.2 empty
  · exact wrong rfl

end Ticket

def withRows (H : Comp) (Q : Asked) (sponge : SpongeRel)
    (expected : Option Word) (i r : Dg) (base : Backend P) : Backend (P ⊕ Ticket H Q sponge) where
  builtin sv e := e.elim (base.builtin sv) fun _ => false
  bytecode sv e := e.elim (base.bytecode sv) fun _ => false
  ordered sv e := e.elim (fun _ => false) fun t => t.check expected i r sv
  leg vk sv e := e.elim (base.leg vk sv) fun _ => false
  handover vk tx k n next e := e.elim (base.handover vk tx k n next) fun _ => false
  floor f vk e := e.elim (base.floor f vk) fun _ => false
  stuck r d e := e.elim (base.stuck r d) fun _ => false

theorem acceptsRows (be : Dg → Dg → Backend P) :
    AcceptsRows H Q sponge CurveOk (fun i r => withRows H Q sponge none i r (be i r)) := by
  intro m i start ptr claim next run rs opened manifest image sparse pr
  let t : Ticket H Q sponge := ⟨m, i, start, ptr, claim, next, run, rs, opened, manifest, image, sparse, pr⟩
  exact ⟨.inr t, (t.check_iff (inst := i) (root := start) (expected := none)
    (sv := t.statement)).mpr ⟨rfl, rfl, .inl rfl, rfl⟩⟩

theorem acceptsAt (slot : Word) (be : Dg → Dg → Backend P) :
    AcceptsIn (atSlot H Q sponge slot) (fun i r => withRows H Q sponge (some slot) i r (be i r)) := by
  rintro m i start ptr claim next run rs opened manifest image sparse pr ⟨eq, _⟩
  let t : Ticket H Q sponge := ⟨m, i, start, ptr, claim, next, run, rs, opened, manifest, image, sparse, pr⟩
  exact ⟨.inr t, (t.check_iff (inst := i) (root := start) (expected := some slot)
    (sv := t.statement)).mpr ⟨rfl, rfl, .inr (congrArg some eq.symm), rfl⟩⟩

/-- Acceptance recovers the actual serialized input and dictionary
coverage for this invocation, including when no data cells changed. -/
theorem ordered_input {be : Backend P} {sv : SvmStatement}
    {expected : Option Word} {e : P ⊕ Ticket H Q sponge} (hs : IsComp H Q sponge)
    (ok : (withRows H Q sponge expected inst root be).ordered sv e = true) :
    ∃ t : Ticket H Q sponge, e = .inr t ∧ inst = t.instanceId ∧ root = t.ledger ∧
      sv = t.statement ∧ sv.after ≠ [] ∧
      (legacyBytes t.m t.ptr t.run.dataAt t.run.len t.run.key).size = t.run.inputLen.toNat ∧
      InputCoverage t.m t.ptr (t.run.advice.getD 7 0#64)
        (dictRowsFrom t.m t.run.machine.dict 0 (t.run.machine.hdr.getD 18 0#64).toNat) ∧
      t.run.changes.toNat = (differences t.m t.ptr).length := by
  cases e with
  | inl a => cases ok
  | inr t =>
    obtain ⟨i, r, _, rfl⟩ := (t.check_iff (inst := inst) (root := root)
      (expected := expected) (sv := sv)).mp ok
    obtain ⟨size, _, coverage, count, _⟩ :=
      t.run.serialized hs t.sparse t.projection.accounts t.projection.count
    exact ⟨t, rfl, i, r, rfl, t.projection.writes.2, size, coverage, count⟩

end RowReceiver

#assert_std_axioms JoinedRun.slot_read JoinedRun.Projection.size JoinedRun.Projection.writes
  RowReceiver.Ticket.replay_eq RowReceiver.Ticket.check_iff RowReceiver.Ticket.reject
  RowReceiver.acceptsRows RowReceiver.acceptsAt RowReceiver.ordered_input

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
