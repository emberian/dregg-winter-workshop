-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRowReceiver

/-! Select an invocation-only or a mixed successful audience by scanning
the bounded advice chain. A scan alone has no authority. It is always
paired with a successful region-24 derivation and its own public fields. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.RowReceiver

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel} {m : Heap}
  {p q a b fi fo ret slot : Word} {y root pre inst : Dg}

def statement (m : Heap) (ret : Word) (inst pre : Dg) :=
  Closing.statementAt inst pre (recAt m (m ret).1) ((m (m ret).2).1 :: (initialRoot m ret).words)

/-- Necessary payload fields for an assignment, independent of the
dispatch tag. This conservative test also excludes an alternative
assignment reading of the very same cells. -/
def mayAssign (m : Heap) (p : Word) : Bool :=
  let w := MlDsaBook.wd m (inputMsg m p)
  decide (w 1 &&& 0xffffffff#64 = 0x02010001#64 ∧
    [Assignment.half w 5, Assignment.half w 6, Assignment.half w 7, Assignment.half w 8] =
      Dg.zero.words ∧ w 13 >>> 32 = 0x00010101#64 ∧ w 14 &&& 0xffffffffff#64 = 0x124#64)

private theorem assigned (w : Assignment.Visit H Q m sponge p y q) :
    mayAssign m p = true := by
  have msg : w.msg = inputMsg m p :=
    w.advice.2.2.2.2.1.trans (heapWords_getD m p 6 2 (by decide)).1
  unfold mayAssign
  rw [← msg]
  exact decide_eq_true ⟨w.payload.header, w.payload.system, w.payload.instruction, w.payload.opcode⟩

def scan (m : Heap) (test : Word → Bool) : Nat → Word → Bool
  | 0, ptr => decide (ptr = 0#64)
  | n+1, ptr => test ptr && scan m test n (m ptr).2

def slotTest (m : Heap) (slot p : Word) : Bool := decide ((m (p + 1#64)).1 = slot)

def invokeTest (m : Heap) (slot p : Word) : Bool :=
  slotTest m slot p && decide ((m (p + 8#64)).2 = 0#64) && !mayAssign m p

/-- Reject the empty walk and limit all probes to the book's 64 messages. -/
def checkWalk (m : Heap) (test : Word → Bool) : Bool :=
  decide (0 < (m 0#64).1.toNat ∧ (m 0#64).1.toNat < 65) &&
    scan m test (m 0#64).1.toNat (m 0#64).2

theorem empty_rejected (test : Word → Bool) (empty : (m 0#64).1 = 0#64) :
    checkWalk m test = false := by simp [checkWalk, empty]

theorem single_check {test : Word → Bool} (one : (m 0#64).1 = 1#64) :
    checkWalk m test = true ↔ test (m 0#64).2 = true ∧ (m (m 0#64).2).2 = 0#64 := by
  rw [checkWalk, one]
  change (true && scan m test 1 (m 0#64).2) = true ↔ _
  simp only [scan, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]

private theorem at_visit {step : MessageStep} {first : Word} {claims : List Dg}
    {test : Word → Bool} (visit : MessageVisit step p y q first claims)
    (succ : ∀ i k j, step i k j → j = (m i).2)
    (ok : scan m test claims.length first = true) : test p = true := by
  induction visit with
  | here => exact (Bool.and_eq_true_iff.mp ok).1
  | later prev _ ih =>
    rw [List.length_cons, scan, Bool.and_eq_true] at ok
    apply ih
    rw [succ _ _ _ prev]
    exact ok.2

private theorem successful_next (s : Successful H Q m sponge p y q) : q = (m p).2 := by
  rcases s with run | assignment
  · obtain ⟨r⟩ := run
    rw [r.successor, r.read]
    rfl
  · obtain ⟨w⟩ := assignment
    exact w.advice.2.1

private theorem projected_next (s : Projected H Q m sponge root p y q) : q = (m p).2 := by
  rcases s with active | refused
  · rcases active with projected | assignment
    · obtain ⟨r, _⟩ := projected
      rw [r.successor, r.read]
      rfl
    · exact successful_next (H := H) (Q := Q) (sponge := sponge) (.inr assignment)
  · obtain ⟨r⟩ := refused
    rw [r.successor, r.read]
    rfl

theorem publicIn_of_run (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (der : BookSem sbpfEvidenceBook m sponge
      ⟨24#64, a, b, fi, ret, fo, 0#64, pre.words ++ inst.words⟩)
    (fuel : fi.toNat + 256 < 2^31) (checked : checkWalk m (invokeTest m slot) = true) :
    PublicIn (atSlot H Q sponge slot) (statement m ret inst pre) := by
  have count := (sbpfEvidenceBook_sound hs hp rfl fuel der).2.2.2.2.1
  refine ⟨m, a, b, ret, ⟨fi, fo, der, fuel⟩, ?_, rfl, ?_, ?_⟩
  · apply Dg.ext <;> rfl
  · apply Dg.ext <;> rfl
  intro claims len _ _ ptr claim next visit
  have test := at_visit (m := m) (test := invokeTest m slot) visit
    (fun _ _ _ => projected_next) (by rw [len, count]; exact (Bool.and_eq_true_iff.mp checked).2)
  simp only [invokeTest, slotTest, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at test
  obtain ⟨⟨atSlotEq, zero⟩, plain⟩ := test
  refine ⟨(heapWords_getD m ptr 9 8 (by decide)).2.trans zero, ?_, ?_⟩
  · rintro ⟨w⟩
    exact Bool.noConfusion (plain.symm.trans (assigned w))
  · intro r rows _ _ pr
    exact ⟨r.slot_read.trans atSlotEq, pr.size⟩

/-- The program selected by System Assign has a record at the very
ledger root returned by this execution proof. -/
def assignAt (H : Comp) (Q : Asked) (sponge : SpongeRel) (slot : Word) :
    AssignmentDomain H Q sponge :=
  fun m _ root _ _ _ w => w.slot = slot ∧ w.input.valid = true ∧
    ∃ top : Top, root = chain H (top.high H) ∧ ChainIn H Q Dg.zero top.low ∧
      ChainIn H Q Dg.zero (top.high H) ∧
      InAccounts H Q top.accounts w.owner (laterName m w.image)

/-- Multiple messages rule out a refusal by the *global* count in
the failure branch. For a singleton, check the exit word directly. -/
def mixed (m : Heap) (slot : Word) : Bool :=
  checkWalk m (slotTest m slot) &&
    decide ((m 0#64).1 ≠ 1#64 ∨ (m ((m 0#64).2 + 8#64)).2 = 0#64)

/-- The only remaining loader input belongs to an actual refusal at
the first pointer with the posted pre- and post-accumulators. -/
theorem publicReady_of_match (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (load : Loader) (der : BookSem sbpfEvidenceBook m sponge
      ⟨24#64, a, b, fi, ret, fo, 0#64, pre.words ++ inst.words⟩)
    (fuel : fi.toNat + 256 < 2^31) (checked : checkWalk m (slotTest m slot) = true)
    (supply : ∀ claim, Q pre claim → H pre claim = recAt m (m ret).1 →
      ∀ r : RefusedRun H Q m sponge (m 0#64).2 claim 0#64,
        Deployment H Q m (initialRoot m ret) → Manifest m sponge inst →
        Selected H Q m sponge (initialRoot m ret) r.key (r.advice.getD 11 0#64) r.layout.ptr →
        SparseLifted m sponge (r.advice.getD 0 0#64) r.machine.ret →
        ∃ i st, r.Loaded load i st ∧ ¬ SbpfChipletSound.Clash (compToH H) sponge
          (SbpfSparseSound.sparseBlocks st (compToH H) (dgToDig Dg.zero))) :
    PublicReady (atSlot H Q sponge slot) (assignAt H Q sponge slot) load
      (statement m ret inst pre) := by
  have scanned := (Bool.and_eq_true_iff.mp checked).2
  have slots : ∀ claims : List Dg, claims.length = (m 0#64).1.toNat →
      ∀ i k j, MessageVisit (Successful H Q m sponge) i k j (m 0#64).2 claims →
        (m (i + 1#64)).1 = slot := by
    intro claims len i k j visit
    have test := at_visit (m := m) (test := slotTest m slot) visit
      (fun _ _ _ => successful_next) (by rw [len]; exact scanned)
    exact of_decide_eq_true test
  refine ⟨m, a, b, ret, ⟨fi, fo, der, fuel⟩, ?_, rfl, ?_, ?_⟩
  · apply Dg.ext <;> rfl
  · apply Dg.ext <;> rfl
  intro deployment manifest
  constructor
  · intro claims len _ _ i k j visit r rows _ _ pr
    exact ⟨r.slot_read.trans (slots claims len i k j visit), pr.size⟩
  · intro claims len _ _ i k j visit w
    obtain ⟨top, eq, low, high, found⟩ := deployment
    have read := w.advice.2.2.1.trans (heapWords_getD m i 6 1 (by decide)).1
    exact ⟨read.trans (slots claims len i k j visit), w.valid,
      top, eq, low, high, w.called_deployed hs hp found⟩
  · intro claim asked endAt r selected sparse
    exact supply claim asked endAt r deployment manifest selected sparse

/-- A scan that excludes the singleton failure needs no loader input. -/
theorem publicReady_of_run (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (load : Loader) (der : BookSem sbpfEvidenceBook m sponge
      ⟨24#64, a, b, fi, ret, fo, 0#64, pre.words ++ inst.words⟩)
    (fuel : fi.toNat + 256 < 2^31) (checked : mixed m slot = true) :
    PublicReady (atSlot H Q sponge slot) (assignAt H Q sponge slot) load
      (statement m ret inst pre) := by
  obtain ⟨walk, noRefund⟩ := Bool.and_eq_true_iff.mp checked
  refine publicReady_of_match hs hp load der fuel walk ?_
  intro claim _ _ r _ _ _ _
  have exit := (of_decide_eq_true noRefund).resolve_left (fun ne => ne r.effects.refusal.count)
  obtain ⟨_, _, _, _, _, _, pos, _⟩ := r.effects.refusal.failed
  have zero := (heapWords_getD m (m 0#64).2 9 8 (by decide)).2.trans exit
  rw [r.read, zero] at pos
  exact (Nat.lt_irrefl 0 pos).elim

theorem two_checks (two : (m 0#64).1 = 2#64) :
    let first := (m 0#64).2
    let second := (m first).2
    mixed m slot = true ↔
      (m (first + 1#64)).1 = slot ∧ (m (second + 1#64)).1 = slot ∧ (m second).2 = 0#64 := by
  dsimp only
  rw [mixed, checkWalk, two]
  simp [scan, slotTest]

#assert_std_axioms empty_rejected single_check publicIn_of_run publicReady_of_match
  publicReady_of_run two_checks

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.RowReceiver
