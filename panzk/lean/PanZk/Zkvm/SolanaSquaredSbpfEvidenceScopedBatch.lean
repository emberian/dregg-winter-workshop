-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceScope

/-! Nonempty batches under the ledger receiver. The invocation and
System readers share a public instance and initial root. There is no
hypothesis of ordered acceptance. This checks the ledger interpretation,
without claiming that an arbitrary ELF is installed in a bank. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.RowReceiver

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel} {m : Heap}
  {p q a b fi fo ret slot : Word} {y root pre inst : Dg} {P : Type}

/-- No slot restriction is necessary when reading a single checked
invocation. The same proof that discharges the claim also identifies
the serialized input and nonempty ledger writes. -/
theorem invocation_held (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (be : Dg → Dg → Backend P) (r : JoinedRun H Q m sponge p y q)
    (deployment : Deployment H Q m root) (manifest : Manifest m sponge inst) :
    let receiver := withRows H Q sponge none inst root (be inst root)
    Closing.EvidenceHeld H Q receiver inst y ∧
    ∃ items proof, Effects H Q r.tx r.slot y items ∧
      receiver.ordered (stOf r.tx r.slot feeW items) proof = true ∧
      (stOf r.tx r.slot feeW items).after ≠ [] := by
  have read := (acceptsRows (H := H) (Q := Q) (sponge := sponge) be).reads
    (fun _ => account_provides hs hp program_provides curve_provides)
  obtain ⟨items, proof, effects, accepted⟩ := read m inst root p y q r deployment manifest
    (r.selected manifest deployment) (r.sparse manifest.tabs)
  obtain ⟨_, _, _, _, _, writes, _⟩ := ordered_input hs accepted
  exact ⟨effects.held accepted, items, proof, effects, accepted, writes⟩

/-- Read the checked walk directly, with no assumption about the
number of registered slots or the existence of a slot proof. -/
theorem invocation_batch (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (be : Dg → Dg → Backend P) (der : BookSem sbpfEvidenceBook m sponge
      ⟨24#64, a, b, fi, ret, fo, 0#64, pre.words ++ inst.words⟩)
    (fuel : fi.toNat + 256 < 2^31) (checked : checkWalk m (invokeTest m slot) = true) :
    let root := initialRoot m ret
    let receiver := withRows H Q sponge (some slot) inst root (be inst root)
    ∃ first rest, Closing.EvidenceBatch H Q receiver inst pre (recAt m (m ret).1)
      (m (m ret).2).1 (first :: rest) := by
  obtain ⟨ds, batch⟩ := (publicIn_of_run hs hp der fuel checked).batch hs hp (acceptsAt slot be)
  cases ds with
  | nil => exact (Closing.no_empty_execution batch rfl).elim
  | cons d ds => exact ⟨d, ds, batch⟩

abbrev Proof (H : Comp) (Q : Asked) (sponge : SpongeRel) (P : Type) :=
  (P ⊕ Assignment.Ticket H Q sponge) ⊕ Ticket H Q sponge

noncomputable def combined (H : Comp) (Q : Asked) (sponge : SpongeRel)
    (slot : Word) (be : Dg → Dg → Backend P) (i r : Dg) : Backend (Proof H Q sponge P) :=
  let system := Assignment.withHandler H Q sponge i r (be i r)
  addAssignments (assignAt H Q sponge slot) i r system
    (withRows H Q sponge (some slot) i r system)

/-- Compose the two readers at the existing public-ready boundary.
The loader, configuration and collision exclusions are the ones required
by the closing. Only the ordered reader obligations are discharged here. -/
theorem receive {S : Nat → Word} {cfg : Config} {load : Loader}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (nb : ¬ Book.Broken H Q) (bc : BookCfg H Q cfg)
    (be : Dg → Dg → Backend P) (proof : P)
    (ready : PublicReady (atSlot H Q sponge slot) (assignAt H Q sponge slot) load S) :
    let i := Fold.dgS S (Fold.nameWords + Fold.instAt)
    let r := Fold.dgS S (Fold.nameWords + (Fold.outsAt + 1))
    ∃ ds, Closing.ExecutionBatch H Q (withRefusals H Q cfg load (combined H Q sponge slot be i r))
      i (Fold.dgS S (Fold.nameWords + Fold.preAt)) (Fold.dgS S (Fold.nameWords + Fold.settledAt))
      (S (Fold.nameWords + Fold.outsAt)) ds := by
  let system := fun i r => Assignment.withHandler H Q sponge i r (be i r)
  exact ready.batch (ev := combined H Q sponge slot be) hs hp nb bc (.inl (.inl proof))
    ((acceptsAt slot system).add (assignAt H Q sponge slot) system)
    ((Assignment.accepts (assignAt H Q sponge slot) be).add
      (fun i r => withRows H Q sponge (some slot) i r (system i r)))

theorem mixed_batch {cfg : Config} (load : Loader)
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (nb : ¬ Book.Broken H Q) (bc : BookCfg H Q cfg)
    (be : Dg → Dg → Backend P) (proof : P)
    (der : BookSem sbpfEvidenceBook m sponge
      ⟨24#64, a, b, fi, ret, fo, 0#64, pre.words ++ inst.words⟩)
    (fuel : fi.toNat + 256 < 2^31) (checked : mixed m slot = true) :
    let receiver := withRefusals H Q cfg load (combined H Q sponge slot be inst (initialRoot m ret))
    ∃ first rest, Closing.ExecutionBatch H Q receiver inst pre (recAt m (m ret).1)
      (m (m ret).2).1 (first :: rest) := by
  obtain ⟨ds, batch⟩ := receive hs hp nb bc be proof (publicReady_of_run hs hp load der fuel checked)
  cases ds with
  | nil =>
    rcases batch with evidence | ⟨_, _, _, _, _, _, eq, _⟩
    · exact (Closing.no_empty_execution evidence rfl).elim
    · cases eq
  | cons d ds => exact ⟨d, ds, batch⟩

/-- Two posted messages in one slot give exactly two evidence
discharges. The single-refund branch cannot cover this count. -/
theorem two_messages {cfg : Config} (load : Loader)
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (nb : ¬ Book.Broken H Q) (bc : BookCfg H Q cfg)
    (be : Dg → Dg → Backend P) (proof : P)
    (der : BookSem sbpfEvidenceBook m sponge
      ⟨24#64, a, b, fi, ret, fo, 0#64, pre.words ++ inst.words⟩)
    (fuel : fi.toNat + 256 < 2^31) (two : (m 0#64).1 = 2#64)
    (first : (m ((m 0#64).2 + 1#64)).1 = slot)
    (second : (m ((m (m 0#64).2).2 + 1#64)).1 = slot)
    (stop : (m (m (m 0#64).2).2).2 = 0#64) :
    let receiver := withRefusals H Q cfg load (combined H Q sponge slot be inst (initialRoot m ret))
    ∃ d e, Closing.EvidenceBatch H Q receiver inst pre (recAt m (m ret).1) 2#64 [d, e] := by
  have checked : mixed m slot = true := (two_checks two).mpr ⟨first, second, stop⟩
  obtain ⟨d, rest, result⟩ := mixed_batch load hs hp nb bc be proof der fuel checked
  have count := (sbpfEvidenceBook_sound hs hp rfl fuel der).2.2.2.2.1
  rw [count, two] at result
  rcases result with batch | ⟨_, _, _, _, _, one, _⟩
  · have len := batch.size
    change (d :: rest).length = 2 at len
    obtain ⟨e, rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj len)
    exact ⟨d, e, batch⟩
  · exact (by decide : (2#64 : Word) ≠ 1#64) one |>.elim

/-- For the mixed reader, the assignment arm must have a matching
deployed owner. Every ordered statement, in either arm, has this slot
and changes a nonempty list of ledger entries. -/
theorem applied {cfg : Config} {load : Loader} {be : Dg → Dg → Backend P}
    {s s' : L2State} {before after : List (Action (Proof H Q sponge P))}
    {x : Exec (Proof H Q sponge P)} {proof : Proof H Q sponge P}
    (hs : IsComp H Q sponge) (ordered : x.evidence = .ordered proof) (writes : x.writes ≠ [])
    (run : applyAll cfg (withRefusals H Q cfg load (combined H Q sponge slot be inst root))
      s (before ++ .exec x :: after) = some s') :
    ∃ mid, applyAll cfg (withRefusals H Q cfg load (combined H Q sponge slot be inst root))
      s before = some mid ∧ (statementOf mid x).slot = slot.toNat ∧ (statementOf mid x).after ≠ [] := by
  obtain ⟨mid, beforeOk, ok⟩ := applyAll_ordered ordered writes run
  refine ⟨mid, beforeOk, ?_⟩
  dsimp only [combined] at ok
  rcases added_ordered.mp ok with call | system
  · obtain ⟨t, sameProof, _, _, eq, nonempty, _⟩ := ordered_input hs call
    subst proof
    have same := (t.check_iff (expected := some slot) (inst := inst) (root := root)
      (sv := statementOf mid x)).mp call
    have atSlotEq := Option.some.inj (same.2.2.1.resolve_left (by simp))
    exact ⟨by rw [eq, atSlotEq]; rfl, nonempty⟩
  · obtain ⟨_, _, _, m, ptr, claim, next, w, _, _, scope, st⟩ := system
    rw [st, scope.1]
    exact ⟨rfl, by simp [stOf, Assignment.items, EvItem.write?]⟩

#assert_std_axioms invocation_held invocation_batch receive mixed_batch two_messages applied

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.RowReceiver
