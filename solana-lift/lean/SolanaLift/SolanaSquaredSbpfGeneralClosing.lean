-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralAccepts
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceLoaded

/-! The posted-message receiver at a closing node. The verifier supplies
the public book statement. Loading, account interpretation, and absence
of the indicated collisions are premises at the messages of that entry.
The bank outcome and the ordered evidence check are conclusions.

The existing invocation-only receiver is usable on an empty tape.
The second, proof-level backend keeps the keyed reading and departure
marks of each invocation and also allows the checked rent records.
The combined receiver delegates exact System assignments to the original
ordered handler and uses the checked loader for nonzero exits. -/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm PanZk.Zkvm PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared (Backend SvmStatement)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked IsComp Word Dg Broken stOf feeW wide TakesSigs)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence

set_option autoImplicit false

variable {P : Type} {H : Comp} {Q : Asked} {sponge : SpongeRel}
  {Says : Dg → (Nat → Word) → Prop} {ns : List Dg}

/-- Original `withRuns` receiver. The one-cell tape and the agreement
with the reader are explicit fields of each `ReceiverInput`. -/
theorem joined_withRuns (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (nb : ¬ Broken H Q) (envFor : Dg → Dg → ExecEnv)
    (reader : Dg → Dg → Reading) (be : Dg → Dg → Backend P)
    (slots : ∀ j name S, 5 < j → j < 8 → ns[j]? = some name → Says name S →
      PublicIn (H := H) (Q := Q) (sponge := sponge)
        (fun _ inst root _ _ _ r rows =>
          Nonempty (ReceiverInput (envFor inst root) (reader inst root) root r rows)) S) :
    PanZk.Zkvm.SolanaSquared.Closing.JoinedAt H Q
      (fun inst root => withRuns (compToH H) (envFor inst root) (reader inst root) (be inst root))
      Says ns :=
  joinedAt_in (D := fun _ inst root _ _ _ r rows =>
    Nonempty (ReceiverInput (envFor inst root) (reader inst root) root r rows))
    hs hp (accepts_in CurveOk hs nb envFor reader be) slots

/-- Data needed to relate a message to the bank. `view` interprets the
dictionary output, which does not depend on the tape. Only the actual
tapes at the checked digest are subject to the rent and clash premises. -/
structure MarkedInput {mem : Heap} {p next : Word} {claim : Dg}
    (env : ExecEnv) (root : Dg) (r : JoinedRun H Q mem sponge p claim next)
    (rows : List AccountRow) where
  d : DeployedSparse env
  installed : Installed H Q mem root d
  t₀ : TxnCtx
  t : TxnCtx
  instr : InstrInfo
  bank : BankInput r d t instr
  key : Nat → Dg
  mark : Dg → Option Word
  view : Entry d (invocation r []) t instr →
    ReadsRun d (invocation r []) t₀ t instr key mark (written rows)
  columns : ∀ e, ∀ a ∈ rows, a.view.program = false → (view e).Columns H mem a
  unique : ¬ d.NameClash H r.image ∧ ¬ d.DeployedClash H r.image
  tape : List SbpfWordSem.CallRecord
  cells : SbpfChipletSound.heapCells mem (r.advice.getD 0 0#64 + r.machine.hdr.getD 44 0#64)
    (r.machine.hdr.getD 45 0#64).toNat = SbpfWordSem.tapeCells tape
  small : ∀ record ∈ tape, record.Small
  policy : tape = [] ∨ Rent.Bank env ∧ Destinations env tape
  clean : ¬ SbpfChipletSound.Clash (compToH H) sponge
    (SbpfSparseSound.sparseBlocks (d.statement (invocation r tape)) (compToH H) SbpfChipletSound.zeroD)

/-- The checked cells determine the tape. A loader needs a policy
and a collision exclusion for only its own decoded records. -/
theorem MarkedInput.sameTape {mem : Heap} {p next : Word} {claim root : Dg} {env : ExecEnv}
    {r : JoinedRun H Q mem sponge p claim next} {rows : List AccountRow}
    (a : MarkedInput env root r rows) {t : List SbpfWordSem.CallRecord}
    (check : RunTape H mem (r.advice.getD 0 0#64) (r.machine.hdr.getD 44 0#64)
      (r.machine.hdr.getD 45 0#64) r.machine.calls t) : t = a.tape :=
  SbpfWordSem.tape_inj check.sized.2 a.small
    (List.append_cancel_right (check.cells.symm.trans a.cells))

/-- Evidence retained by the semantic receiver. It binds one concrete
message at a particular pointer to the rows of its own account walk. -/
structure MarkedRun (H : Comp) (Q : Asked) (sponge : SpongeRel) where
  mem : Heap
  p : Word
  claim : Dg
  next : Word
  run : JoinedRun H Q mem sponge p claim next
  rows : List AccountRow
  projection : run.Projection (CurveOk mem) rows

def MarkedRun.statement (w : MarkedRun H Q sponge) : SvmStatement :=
  stOf w.run.tx w.run.slot feeW (.posted :: w.rows.flatMap AccountRow.items)

/-- The before and after columns use the same key and mark, including
normalization of a closed account after the bank has returned. -/
def MarkedRun.received (w : MarkedRun H Q sponge) (env : ExecEnv)
    (inst root : Dg) (sv : SvmStatement) : Prop :=
  sv = w.statement ∧ Manifest w.mem sponge inst ∧ Deployment H Q w.mem root ∧
  ∃ a : MarkedInput env root w.run w.rows,
    ∃ e : Entry a.d (invocation w.run []) a.t a.instr, ∃ tape, RunTape H w.mem (w.run.advice.getD 0 0#64) (w.run.machine.hdr.getD 44 0#64)
        (w.run.machine.hdr.getD 45 0#64) w.run.machine.calls tape ∧
      let o := bankRun a.d a.t a.instr
      o.result = .ok () ∧ o.cu = 200000 - (w.run.advice.getD 3 0#64).toNat ∧
      o.txn = (a.view e).walk.result ∧ FeeCharged a.t₀ a.t 0 sv.fee ∧
      (∀ i ∉ written w.rows, o.txn.accounts[i]? = a.t₀.accounts[i]?) ∧
      sv.before = (written w.rows).map (fun i =>
        (wide (a.key i), some ((readingOf H (a.key i) (a.mark (a.key i))).account (acct a.t₀ i)))) ∧
      sv.after = (written w.rows).map (fun i =>
        (wide (a.key i), (readingOf H (a.key i) (a.mark (a.key i))).account
          (ledgerAfter (acct a.t i) (acct o.txn i))))

open Classical in
/-- A semantic backend for posted executions. The right summand can
discharge only an ordered statement. Other handlers retain their proofs. -/
noncomputable def withMarkedRuns (H : Comp) (Q : Asked) (sponge : SpongeRel)
    (env : ExecEnv) (inst root : Dg) (be : Backend P) : Backend (P ⊕ MarkedRun H Q sponge) where
  builtin st p := p.elim (be.builtin st) fun _ => false
  bytecode st p := p.elim (be.bytecode st) fun _ => false
  ordered st p := p.elim (fun _ => false) fun w => decide (w.received env inst root st)
  leg vk st p := p.elim (be.leg vk st) fun _ => false
  handover vk tx k n next p := p.elim (be.handover vk tx k n next) fun _ => false
  floor f vk p := p.elim (be.floor f vk) fun _ => false
  stuck r d p := p.elim (be.stuck r d) fun _ => false

theorem withMarkedRuns_sigs {env : ExecEnv} {inst root : Dg} {be : Backend P}
    (h : TakesSigs H Q be inst) :
    TakesSigs H Q (withMarkedRuns H Q sponge env inst root be) inst where
  leg tx key com d0 a d1 before vk nonce slot u ps path few still ok :=
    let ⟨p, hp⟩ := h.leg tx key com d0 a d1 before vk nonce slot u ps path few still ok
    ⟨.inl p, hp⟩
  change vk key next n ps path few hu ok :=
    let ⟨p, hp⟩ := h.change vk key next n ps path few hu ok
    ⟨.inl p, hp⟩

theorem ordered_received {env : ExecEnv} {inst root : Dg} {be : Backend P}
    {sv : SvmStatement} {w : MarkedRun H Q sponge} :
    (withMarkedRuns H Q sponge env inst root be).ordered sv (.inr w) = true ↔
      w.received env inst root sv := by
  simp only [withMarkedRuns, Sum.elim_inr, decide_eq_true_eq]

def MarkedDomain (H : Comp) (Q : Asked) (sponge : SpongeRel)
    (envFor : Dg → Dg → ExecEnv) : Domain H Q sponge :=
  fun _ inst root _ _ _ r rows => Nonempty (MarkedInput (envFor inst root) root r rows)

theorem accepts_marks (hs : IsComp H Q sponge) (nb : ¬ Broken H Q)
    (envFor : Dg → Dg → ExecEnv) (be : Dg → Dg → Backend P) :
    AcceptsIn (MarkedDomain H Q sponge envFor)
      (fun inst root => withMarkedRuns H Q sponge (envFor inst root) inst root (be inst root)) := by
  rintro m inst root p claim next r rows deployed manifest _ _ projected ⟨a⟩
  let e := posted_entry r hs (r.sparse manifest.tabs) projected.accounts projected.count a.bank []
  let w : MarkedRun H Q sponge := ⟨m, p, claim, next, r, rows, projected⟩
  refine ⟨.inr w, ordered_received.mpr ⟨rfl, manifest, deployed, a, e, ?_⟩⟩
  obtain ⟨tape, checked, result⟩ :=
    posted_success r hs nb manifest deployed a.installed projected a.bank
      (fun t ht => by rw [a.sameTape ht]; exact a.policy) (a.view e) (a.columns e)
  refine ⟨tape, checked, ?_⟩
  rcases result with good | name | later | collision
  · exact good
  · exact (a.unique.1 name).elim
  · exact (a.unique.2 later).elim
  · rw [a.sameTape checked] at collision
    exact (a.clean collision).elim

/-- A checked child with bank inputs for the messages it actually
contains discharges its claims under their keyed runtime readings. -/
theorem joined_withMarkedRuns (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (nb : ¬ Broken H Q) (envFor : Dg → Dg → ExecEnv) (be : Dg → Dg → Backend P)
    (slots : ∀ j name S, 5 < j → j < 8 → ns[j]? = some name → Says name S →
      PublicIn (MarkedDomain H Q sponge envFor) S) :
    PanZk.Zkvm.SolanaSquared.Closing.JoinedAt H Q
      (fun inst root => withMarkedRuns H Q sponge (envFor inst root) inst root (be inst root))
      Says ns :=
  joinedAt_in hs hp (accepts_marks hs nb envFor be) slots

/-- The three paths for a posted child. Invocations supply the marked
bank witness. Assignments need acceptance of the payer's exact System
write by the original handler. A refund instead uses the singleton
loader supplied at that public statement. -/
theorem joined_withPosted {cfg : PanZk.Zkvm.SolanaSquared.Config} {load : Loader}
    {A : AssignmentDomain H Q sponge}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (nb : ¬ Broken H Q) (bc : PanZk.Zkvm.SolanaSquared.Book.BookCfg H Q cfg)
    (envFor : Dg → Dg → ExecEnv) (be : Dg → Dg → Backend P) (proof : P)
    (assign : AcceptsAssignments A be)
    (slots : ∀ j name S, 5 < j → j < 8 → ns[j]? = some name → Says name S →
      PublicReady (MarkedDomain H Q sponge envFor) A load S) :
    PanZk.Zkvm.SolanaSquared.Closing.JoinedAt H Q
      (fun i r => withRefusals H Q cfg load
        (addAssignments A i r (be i r)
          (withMarkedRuns H Q sponge (envFor i r) i r (be i r)))) Says ns :=
  joinedAt_loaded hs hp nb bc (.inl proof) ((accepts_marks hs nb envFor be).add A be)
    (assign.add (fun i r => withMarkedRuns H Q sponge (envFor i r) i r (be i r))) slots

open PanZk.Zkvm.SolanaSquared (L2State Action Exec statementOf applyAll)

/-- An actual ordered write in an applied list has a successful bank
receipt for its ledger statement at the intermediate state. The kernel
permits empty writes without consulting the receiver. -/
theorem applyAll_received {cfg : PanZk.Zkvm.SolanaSquared.Config}
    {env : ExecEnv} {inst root : Dg} {be : Backend P} {s s' : L2State}
    {pre post : List (Action (P ⊕ MarkedRun H Q sponge))}
    {x : Exec (P ⊕ MarkedRun H Q sponge)} {proof : P ⊕ MarkedRun H Q sponge}
    (ordered : x.evidence = .ordered proof) (writes : x.writes ≠ [])
    (run : applyAll cfg (withMarkedRuns H Q sponge env inst root be) s
      (pre ++ .exec x :: post) = some s') :
    ∃ m, applyAll cfg (withMarkedRuns H Q sponge env inst root be) s pre = some m ∧
      ∃ w, proof = .inr w ∧ w.received env inst root (statementOf m x) := by
  obtain ⟨m, beforeStep, ok⟩ := applyAll_ordered ordered writes run
  refine ⟨m, beforeStep, ?_⟩
  cases proof with
  | inl p => cases ok
  | inr w => exact ⟨w, rfl, (ordered_received (be := be)).mp ok⟩

/-- Ordered writes under the combined receiver either ran in the bank
or carry the original receiver's proof for a checked System assignment.
Refund evidence cannot authorize an ordered write. -/
theorem applyAll_posted {cfg : PanZk.Zkvm.SolanaSquared.Config} {load : Loader}
    {A : AssignmentDomain H Q sponge}
    {env : ExecEnv} {inst root : Dg} {be : Backend P} {s s' : L2State}
    {pre post : List (Action (P ⊕ MarkedRun H Q sponge))}
    {x : Exec (P ⊕ MarkedRun H Q sponge)} {proof : P ⊕ MarkedRun H Q sponge}
    (ordered : x.evidence = .ordered proof) (writes : x.writes ≠ [])
    (run : applyAll cfg (withRefusals H Q cfg load (addAssignments A inst root be
        (withMarkedRuns H Q sponge env inst root be))) s (pre ++ .exec x :: post) = some s') :
    ∃ m, applyAll cfg (withRefusals H Q cfg load (addAssignments A inst root be
        (withMarkedRuns H Q sponge env inst root be))) s pre = some m ∧
      ((∃ w, proof = .inr w ∧ w.received env inst root (statementOf m x)) ∨
        ∃ p, proof = .inl p ∧ be.ordered (statementOf m x) p = true ∧
          AssignedAt A inst root (statementOf m x)) := by
  obtain ⟨m, beforeStep, ok⟩ := applyAll_ordered ordered writes run
  refine ⟨m, beforeStep, ?_⟩
  rcases added_ordered.mp ok with bank | assigned
  · left
    cases proof with
    | inl p => cases bank
    | inr w => exact ⟨w, rfl, (ordered_received (be := be)).mp bank⟩
  · exact .inr assigned

#assert_std_axioms MarkedInput.sameTape joined_withPosted applyAll_posted applyAll_received joined_withRuns withMarkedRuns_sigs ordered_received accepts_marks joined_withMarkedRuns

end SolanaLift.SolanaSquared.SbpfGeneral
