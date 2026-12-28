-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRun
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceLookup
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceJoined
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceText
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAssignEffects

/-! The execution path from the emitted book to the closing.
A runtime reader must still produce effects for the exact ordered
statement of the checked message and supply accepted backend evidence. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}

set_option maxHeartbeats 6000000 in
private theorem run_noLook : runOneSrc.ops.all SemBookLookFree.sopNoLook = true := by decide +kernel

set_option maxHeartbeats 6000000 in
private theorem assign_noLook : assignSrc.ops.all SemBookLookFree.sopNoLook = true := by decide +kernel

/-- Mutual recursion follows the actual logged child in either direction.
Both tags have four carry words. -/
theorem messages_provide (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge) :
    Provides (BoundedCall mem sponge) 25 4 (MessagePost H Q mem (Message H Q mem sponge)) ∧
    Provides (BoundedCall mem sponge) 44 4 (MessagePost H Q mem (Message H Q mem sponge)) := by
  have go : ∀ r, BoundedCall mem sponge r → r.status = 0#64 →
      (r.region = 25#64 ∨ r.region = 44#64) → r.carry.length = 4 →
      MessagePost H Q mem (Message H Q mem sponge) r.arg0 r.arg1 r.carry r.ret := by
    rintro r ⟨der, fuel⟩
    induction der with
    | mk r children run sub ih =>
      intro ok tag arity
      have lt : ∀ c ∈ children, c.fuelIn.toNat < r.fuelIn.toNat := by
        rcases tag with id | id
        · exact subcall_lt (by simp [outerSrcs]) run_noLook run sub ok (by rw [runOneSrc_meta.1, id])
        · exact subcall_lt (by simp [outerSrcs]) assign_noLook run sub ok (by rw [assignSrc_meta.1, id])
      have small : ∀ c ∈ children, BoundedCall mem sponge c :=
        fun c hc => ⟨sub c hc, by have := lt c hc; omega⟩
      let C := fun c => c ∈ children
      have h25 : Provides C 25 4 (MessagePost H Q mem (Message H Q mem sponge)) :=
        fun c hc ok id => ih c hc (small c hc).2 ok (.inl id)
      have h44 : Provides C 44 4 (MessagePost H Q mem (Message H Q mem sponge)) :=
        fun c hc ok id => ih c hc (small c hc).2 ok (.inr id)
      have texts : Provides C 30 28 (TextOk mem sponge) := Provides.restrict (text_provides hp) sub
      rcases tag with id | id
      · exact RegionBWP.at_node (rid := 25) (name := "run") (runOne_bwp hs hp small texts h25 h44)
          (by change runOneSrc ∈ outerSrcs; simp [outerSrcs]) run (fun _ h => h) ok id arity
      · exact RegionBWP.at_node (rid := 44) (name := "assign")
          (bwp_assign hs hp texts (called_of_sub small 34 4) h25 h44
            (fun p claim next left acc ret assigned q tail =>
              MessagePost.cons (step := Message H Q mem sponge) (next := next) (.inl (.inr assigned)) q tail))
          (by change assignSrc ∈ outerSrcs; simp [outerSrcs]) run (fun _ h => h) ok id arity
  exact ⟨fun r d ok id => go r d ok (.inl id), fun r d ok id => go r d ok (.inr id)⟩

theorem JoinedRun.selected {inst root claim : Dg} {p next : Word}
    (r : JoinedRun H Q mem sponge p claim next)
    (m : Manifest mem sponge inst) (d : Deployment H Q mem root) :
    Selected H Q mem sponge root r.key (r.advice.getD 11 0#64) r.layout.ptr :=
  d.resolve m r.layout.lookup r.layout.present

/-- The receiver uses the transaction and slot from the same advice
that supplied the image and machine call. The two remaining premises
are a projection to actual ledger items and acceptance of their ordered
statement. They do not assert a batch or an accumulator equality. -/
def ReadsInvocation {E : Type} (H : Comp) (Q : Asked) (sponge : SpongeRel)
    (ev : Dg → Dg → Backend E) : Prop :=
  ∀ (mem : Heap) (inst root : Dg) (p : Word) (claim : Dg) (next : Word)
    (r : JoinedRun H Q mem sponge p claim next),
    Deployment H Q mem root → Manifest mem sponge inst →
    Selected H Q mem sponge root r.key (r.advice.getD 11 0#64) r.layout.ptr →
    SparseLifted mem sponge (r.advice.getD 0 0#64) r.machine.ret →
    ∃ (items : List EvItem) (proof : E),
      Effects H Q (headDgOf (r.advice.drop 12)) (r.advice.getD 2 0#64) claim items ∧
      (ev inst root).ordered (stOf (headDgOf (r.advice.drop 12)) (r.advice.getD 2 0#64) feeW items) proof = true

def ReadsAssignment {E : Type} (H : Comp) (Q : Asked) (sponge : SpongeRel)
    (ev : Dg → Dg → Backend E) : Prop :=
  ∀ (mem : Heap) (inst root : Dg) (p : Word) (claim : Dg) (next : Word)
    (r : Assignment.Witness H Q mem sponge (Called mem sponge 34) p claim next),
    Deployment H Q mem root → Manifest mem sponge inst →
    ∃ proof, (ev inst root).ordered
      (stOf r.tx r.slot feeW (Assignment.items r.payer r.owner r.lam)) proof = true

/-- The raw, bounded book derivation determines the deployment, chain,
positive output count and ordered claims before any choice of backend. -/
theorem sbpfEvidenceBook_sound (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    {a b fi ret fo : Word} {cs : List Word} (arity : cs.length = 8)
    (fuel : fi.toNat + 256 < 2^31)
    (der : BookSem sbpfEvidenceBook mem sponge ⟨24#64, a, b, fi, ret, fo, 0#64, cs⟩) :
    EntryOk H Q mem sponge (MessagePost H Q mem (Message H Q mem sponge)) a b cs ret := by
  obtain ⟨deployed, manifest, pos, lim, count, first⟩ :=
    entry_provides hs hp (mem := mem) (text_provides hp)
      ⟨24#64, a, b, fi, ret, fo, 0#64, cs⟩ ⟨der, fuel⟩ rfl rfl arity
  refine ⟨deployed, manifest, pos, lim, count, ?_⟩
  have both := messages_provide (mem := mem) hs hp
  exact first.elim (fun run => run.use both.1 rfl) (fun run => run.use both.2 rfl)

theorem Messages.strengthen {step stronger : MessageStep} {first : Word} {claims : List Dg}
    (m : Messages step first claims)
    (f : ∀ p y next, step p y next → stronger p y next) :
    Messages stronger first claims := by
  induction m with
  | done => exact .done
  | cons h _ ih => exact .cons (f _ _ _ h) ih

def Successful (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel) : MessageStep :=
  fun p y q => RunStep H Q mem sponge p y q ∨ AssignStep H Q mem sponge (Called mem sponge 34) p y q

/-- Failure is checked at the global entry count, not the local number
remaining. Thus it must be the only message and must point to zero. -/
theorem Messages.classify {claims : List Dg}
    (walk : Messages (Message H Q mem sponge) (mem 0#64).2 claims)
    (len : claims.length = (mem 0#64).1.toNat) :
    Messages (Successful H Q mem sponge) (mem 0#64).2 claims ∨
    ∃ y, claims = [y] ∧ FailedStep H Q mem sponge (mem 0#64).2 y 0#64 := by
  by_cases one : (mem 0#64).1 = 1#64
  · rw [one] at len
    change claims.length = 1 at len
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp len
    generalize (mem 0#64).2 = first at walk ⊢
    cases walk with
    | cons check tail =>
      cases tail
      exact check.elim (fun ok => .inl (.cons ok .done)) (fun failed => .inr ⟨y, rfl, failed⟩)
  · refine .inl (walk.strengthen ?_)
    rintro p y q step
    exact Or.resolve_right step (fun ⟨r⟩ => one r.effects.refusal.count)

open PanZk.Zkvm.SolanaSquared.Fold (dgS nameWords preAt instAt settledAt outsAt)

/-- A successful book proof yields ordinary evidence or a single
refund. Both branches use the same deployment, manifest and accumulator.
The refund reader receives the open lookup and the actual sparse run. -/
theorem Public.execution {E : Type} {ev : Dg → Dg → Backend E}
    {S : Nat → Word} (statement : Public sponge S)
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (read : ReadsInvocation H Q sponge ev)
    (assignRead : ReadsAssignment H Q sponge ev)
    (refuse : ReadsRefusal H Q sponge ev) :
    let inst := dgS S (nameWords + instAt)
    let root := dgS S (nameWords + (outsAt + 1))
    ∃ ds, Closing.ExecutionBatch H Q (ev inst root) inst
      (dgS S (nameWords + preAt)) (dgS S (nameWords + settledAt))
      (S (nameWords + outsAt)) ds := by
  obtain ⟨mem, a, b, ret, ⟨fi, fo, der, fuel⟩, post, count, root⟩ := statement
  obtain ⟨deployment, manifest, pos, lim, total, messages⟩ :=
    sbpfEvidenceBook_sound hs hp rfl fuel der
  obtain ⟨claims, walk, len, asked, endAt⟩ := messages pos
  let inst := dgS S (nameWords + instAt)
  let pre := dgS S (nameWords + preAt)
  change ChainIn H Q pre claims at asked
  change chainFrom H pre claims = recAt mem (mem ret).1 at endAt
  dsimp only
  rw [← root, ← post, ← count, total]
  rcases walk.classify len with successes | ⟨claim, rfl, bad⟩
  · obtain ⟨ds, size, kinds, ok, hashed, eq⟩ := successes.discharges
      (H := H) (Q := Q) (inst := inst) (be := ev inst (initialRoot mem ret)) (by
        rintro p y next (invoked | assigned)
        · obtain ⟨run⟩ := invoked
          obtain ⟨items, proof, effects, ordered⟩ :=
            read mem _ _ p y next run deployment manifest
              (run.selected manifest deployment) (run.sparse manifest.tabs)
          exact effects.held ordered
        · obtain ⟨assignment⟩ := assigned
          obtain ⟨proof, ok⟩ := assignRead mem _ _ p y next assignment deployment manifest
          exact assignment.effects.discharge ok)
    exact ⟨ds, .inl ⟨pos, lim, size.trans len, kinds, ok, hashed, by rw [eq]; exact asked,
      by rw [eq]; exact endAt⟩⟩
  · obtain ⟨failed⟩ := bad
    have selected := deployment.resolve manifest failed.layout.lookup failed.layout.present
    have sparse := failed.machine.checked.lift manifest.tabs failed.machine.ran
    obtain ⟨ds, refund⟩ := refuse mem inst _ pre _ claim failed rfl deployment manifest selected sparse asked.1
    rw [failed.effects.refusal.count, ← endAt]
    exact ⟨ds, .inr refund⟩

theorem sbpfEvidenceBook_joinedAt {E : Type} {ev : Dg → Dg → Backend E}
    {Says : Dg → (Nat → Word) → Prop} {ns : List Dg}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (read : ReadsInvocation H Q sponge ev)
    (assignRead : ReadsAssignment H Q sponge ev)
    (refuse : ReadsRefusal H Q sponge ev)
    (slots : ∀ j name S, 5 < j → j < 8 → ns[j]? = some name → Says name S → Public sponge S) :
    Closing.JoinedAt H Q ev Says ns :=
  fun j name S lo hi atSlot said =>
    (slots j name S lo hi atSlot said).execution hs hp read assignRead refuse

/-- An instance-only backend needs the same per-message acceptance for
every initial root it might encounter. -/
theorem sbpfEvidenceBook_joined {E : Type} {ev : Dg → Backend E}
    {Says : Dg → (Nat → Word) → Prop} {ns : List Dg}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (read : ReadsInvocation H Q sponge (fun i _ => ev i))
    (assignRead : ReadsAssignment H Q sponge (fun i _ => ev i))
    (refuse : ReadsRefusal H Q sponge (fun i _ => ev i))
    (slots : ∀ j name S, 5 < j → j < 8 → ns[j]? = some name → Says name S → Public sponge S) :
    Closing.Joined H Q ev Says ns :=
  sbpfEvidenceBook_joinedAt (ev := fun i _ => ev i) hs hp read assignRead refuse slots

#assert_std_axioms Messages.classify Public.execution messages_provide JoinedRun.selected sbpfEvidenceBook_sound
  sbpfEvidenceBook_joinedAt sbpfEvidenceBook_joined

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
