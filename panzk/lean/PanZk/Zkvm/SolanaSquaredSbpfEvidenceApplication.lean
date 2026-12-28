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

theorem runs_provide (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (texts : Provides (BookSem sbpfEvidenceBook mem sponge) 30 28 (TextOk mem sponge)) :
    Provides (BoundedCall mem sponge) 25 4 (MessagePost H Q mem (RunStep H Q mem sponge)) := by
  refine provides_bounded (prog := runOne) (name := "run")
    (by change runOneSrc ∈ outerSrcs; simp [outerSrcs]) run_noLook ?_
  intro C sub ih
  exact runOne_bwp hs hp sub
    (Provides.restrict texts (fun c hc => (sub c hc).1)) ih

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

theorem sbpfEvidenceBook_joinedAt {E : Type} {ev : Dg → Dg → Backend E}
    {Says : Dg → (Nat → Word) → Prop} {ns : List Dg}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (read : ReadsInvocation H Q sponge ev)
    (slots : ∀ j name S, 5 < j → j < 8 → ns[j]? = some name → Says name S → Public sponge S) :
    Closing.JoinedAt H Q ev Says ns := by
  refine joinedAt_of_messages hs hp (fun _ => text_provides hp) (fun m => RunStep H Q m sponge)
    (fun _ => runs_provide hs hp (text_provides hp)) ?_ slots
  rintro m inst root deployed manifest p claim next ⟨run⟩
  obtain ⟨items, proof, effects, ordered⟩ :=
    read m inst root p claim next run deployed manifest (run.selected manifest deployed) (run.sparse manifest.tabs)
  exact effects.held ordered

/-- The raw, bounded book derivation determines the deployment, chain,
positive output count and ordered claims before any choice of backend. -/
theorem sbpfEvidenceBook_sound (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    {a b fi ret fo : Word} {cs : List Word} (arity : cs.length = 8)
    (fuel : fi.toNat + 256 < 2^31)
    (der : BookSem sbpfEvidenceBook mem sponge ⟨24#64, a, b, fi, ret, fo, 0#64, cs⟩) :
    EntryOk H Q mem sponge (MessagePost H Q mem (RunStep H Q mem sponge)) a b cs ret := by
  obtain ⟨deployed, manifest, pos, lim, count, first⟩ :=
    entry_provides hs hp (mem := mem) (text_provides hp)
      ⟨24#64, a, b, fi, ret, fo, 0#64, cs⟩ ⟨der, fuel⟩ rfl rfl arity
  refine ⟨deployed, manifest, pos, lim, count, ?_⟩
  exact first.use (runs_provide hs hp (text_provides hp)) rfl

/-- An instance-only backend needs the same per-message acceptance for
every initial root it might encounter. -/
theorem sbpfEvidenceBook_joined {E : Type} {ev : Dg → Backend E}
    {Says : Dg → (Nat → Word) → Prop} {ns : List Dg}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (read : ReadsInvocation H Q sponge (fun i _ => ev i))
    (slots : ∀ j name S, 5 < j → j < 8 → ns[j]? = some name → Says name S → Public sponge S) :
    Closing.Joined H Q ev Says ns :=
  sbpfEvidenceBook_joinedAt (ev := fun i _ => ev i) hs hp read slots

#assert_std_axioms runs_provide JoinedRun.selected sbpfEvidenceBook_sound
  sbpfEvidenceBook_joinedAt sbpfEvidenceBook_joined

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
