-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRun
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceLookup
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceJoined
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceText
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAssignEffects

/-! The successful execution path from the emitted book to the closing.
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
              MessagePost.cons (step := Message H Q mem sponge) (next := next) (.inr assigned) q tail))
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

theorem sbpfEvidenceBook_joinedAt {E : Type} {ev : Dg → Dg → Backend E}
    {Says : Dg → (Nat → Word) → Prop} {ns : List Dg}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (read : ReadsInvocation H Q sponge ev)
    (assignRead : ReadsAssignment H Q sponge ev)
    (slots : ∀ j name S, 5 < j → j < 8 → ns[j]? = some name → Says name S → Public sponge S) :
    Closing.JoinedAt H Q ev Says ns := by
  refine joinedAt_of_messages hs hp (fun _ => text_provides hp) (fun m => Message H Q m sponge)
    (fun _ => (messages_provide hs hp).1) (fun _ => (messages_provide hs hp).2) ?_ slots
  rintro m inst root deployed manifest p claim next (invoked | assigned)
  · obtain ⟨run⟩ := invoked
    obtain ⟨items, proof, effects, ordered⟩ :=
      read m inst root p claim next run deployed manifest (run.selected manifest deployed) (run.sparse manifest.tabs)
    exact effects.held ordered
  · obtain ⟨assignment⟩ := assigned
    obtain ⟨proof, ok⟩ := assignRead m inst root p claim next assignment deployed manifest
    exact assignment.effects.discharge ok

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

/-- An instance-only backend needs the same per-message acceptance for
every initial root it might encounter. -/
theorem sbpfEvidenceBook_joined {E : Type} {ev : Dg → Backend E}
    {Says : Dg → (Nat → Word) → Prop} {ns : List Dg}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (read : ReadsInvocation H Q sponge (fun i _ => ev i))
    (assignRead : ReadsAssignment H Q sponge (fun i _ => ev i))
    (slots : ∀ j name S, 5 < j → j < 8 → ns[j]? = some name → Says name S → Public sponge S) :
    Closing.Joined H Q ev Says ns :=
  sbpfEvidenceBook_joinedAt (ev := fun i _ => ev i) hs hp read assignRead slots

#assert_std_axioms messages_provide JoinedRun.selected sbpfEvidenceBook_sound
  sbpfEvidenceBook_joinedAt sbpfEvidenceBook_joined

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
