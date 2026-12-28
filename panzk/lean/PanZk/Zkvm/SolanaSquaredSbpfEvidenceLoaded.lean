-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceDomain
import PanZk.Zkvm.SolanaSquaredSbpfStuckReader

/-! Execution at one public statement under the refusal-aware backend.
Invocations and assignments use the underlying ordered receiver. A refusal
requires a loader interpretation only for the singleton observed here.
The sparse run, exit, wallet balance and refund all come from the contracts. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold (dgS nameWords preAt instAt settledAt outsAt)
open PanZk.Zkvm.SbpfSparseSound (sparseBlocks)

set_option autoImplicit false

abbrev AssignmentDomain (H : Comp) (Q : Asked) (sponge : SpongeRel) :=
  ∀ (m : Heap) (_inst _root : Dg) (p : Word) (y : Dg) (q : Word),
    Assignment.Witness H Q m sponge (Called m sponge 34) p y q → Prop

variable {H : Comp} {Q : Asked} {sponge : SpongeRel} {cfg : Config} {load : Loader}
  {E : Type} {ev : Dg → Dg → Backend E} {D : Domain H Q sponge}
  {A : AssignmentDomain H Q sponge}

def AcceptsAssignments (domain : AssignmentDomain H Q sponge)
    (backend : Dg → Dg → Backend E) : Prop :=
  ∀ m inst root p y q (a : Assignment.Witness H Q m sponge (Called m sponge 34) p y q),
    Deployment H Q m root → Manifest m sponge inst → domain m inst root p y q a →
    ∃ proof, (backend inst root).ordered
      (stOf a.tx a.slot feeW (Assignment.items a.payer a.owner a.lam)) proof = true

/-- The successful readers never use the stuck handler. -/
theorem AcceptsIn.withRefusals (ok : AcceptsIn D ev) (cfg : Config) (load : Loader) :
    AcceptsIn D (fun i r => SbpfEvidence.withRefusals H Q cfg load (ev i r)) := ok

theorem AcceptsAssignments.withRefusals (ok : AcceptsAssignments A ev) (cfg : Config) (load : Loader) :
    AcceptsAssignments A (fun i r => SbpfEvidence.withRefusals H Q cfg load (ev i r)) := ok

/-- Every receiver input is conditional on the corresponding checked
message. In the refusal case the pre- and post-accumulators and the
first and last pointers must match the singleton. `Loaded.image` still
requires agreement on the credited wallet for replay. -/
structure InputsFor (runs : Domain H Q sponge) (assign : AssignmentDomain H Q sponge)
    (load : Loader) (m : Heap) (inst root pre post : Dg) : Prop where
  invoke : ∀ claims : List Dg, claims.length = (m 0#64).1.toNat →
    ChainIn H Q pre claims → chainFrom H pre claims = post →
    ∀ p y q, MessageVisit (Successful H Q m sponge) p y q (m 0#64).2 claims →
      ∀ (r : JoinedRun H Q m sponge p y q) rows,
        Selected H Q m sponge root r.key (r.advice.getD 11 0#64) r.layout.ptr →
        SparseLifted m sponge (r.advice.getD 0 0#64) r.machine.ret →
        r.Projection (CurveOk m) rows → runs m inst root p y q r rows
  system : ∀ claims : List Dg, claims.length = (m 0#64).1.toNat →
    ChainIn H Q pre claims → chainFrom H pre claims = post →
    ∀ p y q, MessageVisit (Successful H Q m sponge) p y q (m 0#64).2 claims →
      ∀ a : Assignment.Witness H Q m sponge (Called m sponge 34) p y q, assign m inst root p y q a
  refusal : ∀ y, Q pre y → H pre y = post →
    ∀ r : RefusedRun H Q m sponge (m 0#64).2 y 0#64,
      Selected H Q m sponge root r.key (r.advice.getD 11 0#64) r.layout.ptr →
      SparseLifted m sponge (r.advice.getD 0 0#64) r.machine.ret →
      ∃ i st, r.Loaded load i st ∧
        ¬ SbpfChipletSound.Clash (compToH H) sponge (sparseBlocks st (compToH H) (dgToDig Dg.zero))

def PublicReady (runs : Domain H Q sponge) (assign : AssignmentDomain H Q sponge)
    (load : Loader) (S : Nat → Word) : Prop :=
  let inst := dgS S (nameWords + instAt)
  let root := dgS S (nameWords + (outsAt + 1))
  let pre := dgS S (nameWords + preAt)
  let post := dgS S (nameWords + settledAt)
  ∃ (m : Heap) (a b ret : Word),
    Called m sponge 24 a b (pre.words ++ inst.words) ret ∧
    recAt m (m ret).1 = post ∧ (m (m ret).2).1 = S (nameWords + outsAt) ∧
    initialRoot m ret = root ∧
    (Deployment H Q m root → Manifest m sponge inst → InputsFor runs assign load m inst root pre post)

theorem PublicReady.publicStatement {S : Nat → Word} (h : PublicReady D A load S) : Public sponge S := by
  obtain ⟨m, a, b, ret, call, finalEq, count, root, _⟩ := h
  exact ⟨m, a, b, ret, call, finalEq, count, root⟩

theorem PublicReady.batch {S : Nat → Word} (h : PublicReady D A load S)
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (nb : ¬ Book.Broken H Q) (bc : BookCfg H Q cfg) (proof : E)
    (read : AcceptsIn D ev) (assignRead : AcceptsAssignments A ev) :
    let inst := dgS S (nameWords + instAt)
    let root := dgS S (nameWords + (outsAt + 1))
    ∃ ds, Closing.ExecutionBatch H Q (withRefusals H Q cfg load (ev inst root)) inst
      (dgS S (nameWords + preAt)) (dgS S (nameWords + settledAt))
      (S (nameWords + outsAt)) ds := by
  obtain ⟨m, a, b, ret, ⟨fi, fo, der, fuel⟩, finalEq, count, root, provide⟩ := h
  obtain ⟨deployed, manifest, pos, lim, total, messages⟩ :=
    sbpfEvidenceBook_sound hs hp rfl fuel der
  obtain ⟨claims, walk, len, asks, endAt⟩ := messages pos
  let inst := dgS S (nameWords + instAt)
  let pre := dgS S (nameWords + preAt)
  change ChainIn H Q pre claims at asks
  change chainFrom H pre claims = recAt m (m ret).1 at endAt
  rw [← root, ← finalEq] at provide
  have inputs := provide deployed manifest
  dsimp only
  rw [← root, ← finalEq, ← count, total]
  rcases walk.classify len with successes | ⟨y, rfl, bad⟩
  · obtain ⟨ds, size, kinds, ok, hashed, eq⟩ := successes.visits.discharges
      (H := H) (Q := Q) (inst := inst)
      (be := withRefusals H Q cfg load (ev inst (initialRoot m ret))) (by
        rintro p y q ⟨visit, action⟩
        rcases action with invocation | assigned
        · obtain ⟨r⟩ := invocation
          obtain ⟨rows, checks⟩ := r.project (Curve := CurveOk)
            (account_provides hs hp program_provides curve_provides)
          have chosen := r.selected manifest deployed
          have ran := r.sparse manifest.tabs
          have data := inputs.invoke claims len asks endAt p y q visit r rows chosen ran checks
          obtain ⟨_, accepted⟩ := read.withRefusals cfg load m inst _ p y q r rows
            deployed manifest chosen ran checks data
          exact checks.effects.held accepted
        · obtain ⟨a⟩ := assigned
          obtain ⟨_, accepted⟩ := assignRead.withRefusals cfg load m inst _ p y q a deployed manifest
            (inputs.system claims len asks endAt p y q visit a)
          exact a.effects.discharge accepted)
    exact ⟨ds, .inl ⟨pos, lim, size.trans len, kinds, ok, hashed,
      by rw [eq]; exact asks, by rw [eq]; exact endAt⟩⟩
  · obtain ⟨r⟩ := bad
    have selected := deployed.resolve manifest r.layout.lookup r.layout.present
    have sparse := r.machine.checked.lift manifest.tabs r.machine.ran
    obtain ⟨i, st, loaded, clean⟩ := inputs.refusal y asks.1 endAt r selected sparse
    obtain ⟨_, batch⟩ :=
      (r.discharge (ev inst (initialRoot m ret)) proof nb bc hs hp sparse loaded inst pre asks.1).resolve_left clean
    rw [r.effects.refusal.count, ← endAt]
    exact ⟨_, .inr batch⟩

theorem joinedAt_loaded {Says : Dg → (Nat → Word) → Prop} {ns : List Dg}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (nb : ¬ Book.Broken H Q) (bc : BookCfg H Q cfg) (proof : E)
    (read : AcceptsIn D ev) (assignRead : AcceptsAssignments A ev)
    (slots : ∀ j name S, 5 < j → j < 8 → ns[j]? = some name → Says name S → PublicReady D A load S) :
    Closing.JoinedAt H Q (fun i r => withRefusals H Q cfg load (ev i r)) Says ns :=
  fun j name S lo hi atSlot said =>
    (slots j name S lo hi atSlot said).batch hs hp nb bc proof read assignRead

/-- Specialize to a receiver chosen by instance alone. The loader must
still agree with the program chosen at the actual ledger root. -/
theorem joined_loaded {Says : Dg → (Nat → Word) → Prop} {ns : List Dg} {be : Dg → Backend E}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (nb : ¬ Book.Broken H Q) (bc : BookCfg H Q cfg) (proof : E)
    (read : AcceptsIn D (fun i _ => be i)) (assignRead : AcceptsAssignments A (fun i _ => be i))
    (slots : ∀ j name S, 5 < j → j < 8 → ns[j]? = some name → Says name S → PublicReady D A load S) :
    Closing.Joined H Q (fun i => withRefusals H Q cfg load (be i)) Says ns :=
  joinedAt_loaded (ev := fun i _ => be i) hs hp nb bc proof read assignRead slots

/-- A receiver that also takes checked assignments. Only proofs in the
left summand can use the underlying ordered handler. They must already
be valid there and match a checked assignment at this deployment
that satisfies the specified domain. -/
def AssignedAt (domain : AssignmentDomain H Q sponge) (inst root : Dg)
    (sv : SvmStatement) : Prop :=
  ∃ m p y q, ∃ a : Assignment.Witness H Q m sponge (Called m sponge 34) p y q,
    Deployment H Q m root ∧ Manifest m sponge inst ∧ domain m inst root p y q a ∧
    sv = stOf a.tx a.slot feeW (Assignment.items a.payer a.owner a.lam)

open Classical in
noncomputable def addAssignments {R : Type} (domain : AssignmentDomain H Q sponge)
    (inst root : Dg) (be : Backend E) (runs : Backend (E ⊕ R)) : Backend (E ⊕ R) :=
  { runs with
    ordered := fun sv w =>
      runs.ordered sv w || w.elim (fun a => be.ordered sv a && decide (AssignedAt domain inst root sv)) (fun _ => false) }

theorem AcceptsAssignments.add {R : Type} (runs : Dg → Dg → Backend (E ⊕ R))
    (read : AcceptsAssignments A ev) :
    AcceptsAssignments A (fun i r => addAssignments A i r (ev i r) (runs i r)) := by
  rintro m inst root p y q a deploy manifest input
  obtain ⟨v, valid⟩ := read m inst root p y q a deploy manifest input
  refine ⟨.inl v, ?_⟩
  simp only [addAssignments, Bool.or_eq_true, Sum.elim_inl, Bool.and_eq_true, decide_eq_true_eq]
  exact .inr ⟨valid, m, p, y, q, a, deploy, manifest, input, rfl⟩

theorem AcceptsIn.add {R : Type} {runs : Dg → Dg → Backend (E ⊕ R)}
    (A : AssignmentDomain H Q sponge) (be : Dg → Dg → Backend E) (read : AcceptsIn D runs) :
    AcceptsIn D (fun i r => addAssignments A i r (be i r) (runs i r)) := by
  rintro m inst root p y q a rows deploy manifest selected sparse projected input
  obtain ⟨v, valid⟩ := read m inst root p y q a rows deploy manifest selected sparse projected input
  refine ⟨v, ?_⟩
  simp only [addAssignments, Bool.or_eq_true]
  exact .inl valid

/-- A nonempty ordered write in an applied list consults the receiver
on its actual statement in the intermediate state. The kernel permits
empty writes without an evidence check. -/
theorem applyAll_ordered {be : Backend E} {s s' : L2State} {pre post : List (Action E)}
    {x : Exec E} {proof : E} (ordered : x.evidence = .ordered proof) (writes : x.writes ≠ [])
    (run : applyAll cfg be s (pre ++ .exec x :: post) = some s') :
    ∃ m, applyAll cfg be s pre = some m ∧ be.ordered (statementOf m x) proof = true := by
  induction pre generalizing s with
  | nil =>
    simp only [List.nil_append, applyAll] at run
    split at run
    · cases run
    rename_i s₁ step
    have ok := (clear_some (exec_clears step).2).2.1.resolve_left writes
    rw [ordered] at ok
    exact ⟨s, rfl, ok⟩
  | cons a pre ih =>
    simp only [List.cons_append, applyAll] at run
    split at run
    · cases run
    rename_i s₁ step
    obtain ⟨m, beforeStep, receipt⟩ := ih run
    exact ⟨m, by simpa only [applyAll, step] using beforeStep, receipt⟩

/-- Even after installing the refusal handler, every extra accepted
ordered statement has both its original proof and an assignment witness. -/
theorem added_ordered {R : Type} {inst root : Dg} {be : Backend E} {runs : Backend (E ⊕ R)}
    {sv : SvmStatement} {w : E ⊕ R} :
    (withRefusals H Q cfg load (addAssignments A inst root be runs)).ordered sv w = true ↔
      runs.ordered sv w = true ∨
        ∃ p, w = .inl p ∧ be.ordered sv p = true ∧ AssignedAt A inst root sv := by
  cases w <;> simp [withRefusals, addAssignments, Bool.or_eq_true, Bool.and_eq_true]

#assert_std_axioms applyAll_ordered added_ordered joined_loaded AcceptsIn.add AcceptsAssignments.add AcceptsIn.withRefusals AcceptsAssignments.withRefusals
  PublicReady.publicStatement PublicReady.batch joinedAt_loaded

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
