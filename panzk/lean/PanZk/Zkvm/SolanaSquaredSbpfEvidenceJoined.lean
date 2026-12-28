-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCalls
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceChain
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceFuel
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceEntry
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceDeployedSound
import PanZk.Zkvm.SolanaSquaredClosingSound

/-! The slot-6/7 boundary. The child proof premise supplies an actual
successful entry with its public carry and returned cells. A reading of
each individual message must still construct the ordered evidence accepted
by the chosen backend. No verifier, ELF or account reading is postulated. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold (dgS nameWords preAt instAt settledAt outsAt)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}

/-- The operation offset, fuel reserve, input and returned words needed
from an upstream state-entry proof. `S` includes the descriptor name. -/
def Public (sponge : SpongeRel) (S : Nat → Word) : Prop :=
  ∃ (mem : Heap) (a0 a1 ret : Word),
    Called mem sponge 24 a0 a1
      ((dgS S (nameWords + preAt)).words ++ (dgS S (nameWords + instAt)).words) ret ∧
    recAt mem (mem ret).1 = dgS S (nameWords + settledAt) ∧
    (mem (mem ret).2).1 = S (nameWords + outsAt) ∧
    initialRoot mem ret = dgS S (nameWords + (outsAt + 1))

theorem public_of_run {pre inst : Dg} {a b fi ret fo : Word}
    (der : BookSem sbpfEvidenceBook mem sponge
      ⟨24#64, a, b, fi, ret, fo, 0#64, pre.words ++ inst.words⟩)
    (fuel : fi.toNat + 256 < 2^31) :
    Public sponge (Closing.statementAt inst pre (recAt mem (mem ret).1) ((mem (mem ret).2).1 :: (initialRoot mem ret).words)) := by
  refine ⟨mem, a, b, ret, ⟨fi, fo, ?_, fuel⟩, ?_, rfl, ?_⟩
  · exact der
  · apply Dg.ext <;> rfl
  · apply Dg.ext <;> rfl

theorem provides_bounded {rid nc : Nat} {prog : SemM Wire} {name : String} {P : RegionPost}
    (src : SemM.regionC rid name 1 nc prog ∈ outerSrcs)
    (noLook : (SemM.regionC rid name 1 nc prog).ops.all SemBookLookFree.sopNoLook = true)
    (body : ∀ {C : SRec → Prop}, (∀ c, C c → BoundedCall mem sponge c) →
      Provides C rid nc P → RegionBWP mem sponge C nc prog P) :
    Provides (BoundedCall mem sponge) rid nc P := by
  rintro r ⟨der, fuel⟩
  induction der with
  | mk r calls run sub ih =>
    intro ok region arity
    have hid : (SemM.regionC rid name 1 nc prog).regionId = rid := by
      rw [(semRegionC_no_slots rid name 1 nc prog).1]
    have lt := subcall_lt src noLook run sub ok (region.trans (congrArg (BitVec.ofNat 64) hid.symm))
    have bound : ∀ c ∈ calls, BoundedCall mem sponge c :=
      fun c hc => ⟨sub c hc, by have := lt c hc; omega⟩
    exact RegionBWP.at_node (body (C := fun c => c ∈ calls) bound
      (fun c hc => ih c hc (bound c hc).2)) src run (fun _ h => h) ok region arity

set_option maxHeartbeats 6000000 in
private theorem entry_noLook : entrySrc.ops.all SemBookLookFree.sopNoLook = true := by decide +kernel

def FirstMessage (mem : Heap) (sponge : SpongeRel) : RegionPost := fun p n cs ret =>
  Called mem sponge 25 p n cs ret ∨ Called mem sponge 44 p n cs ret

/-- Entry interprets the first actual call at the exact count and
accumulator. It can be used before giving the messages a semantic reading. -/
theorem entry_provides (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (textCalls : Provides (BookSem sbpfEvidenceBook mem sponge) 30 28 (TextOk mem sponge)) :
    Provides (BoundedCall mem sponge) 24 8 (EntryOk H Q mem sponge (FirstMessage mem sponge)) := by
  refine provides_bounded (prog := entry) (name := "evidence")
    (by change entrySrc ∈ outerSrcs; simp [outerSrcs]) entry_noLook ?_
  intro C sub _
  exact entry_bwp hp (bwp_begins hs hp (fun c hc => (sub c hc).1)) (fun c hc => (sub c hc).1)
    (Provides.restrict textCalls (fun c hc => (sub c hc).1))
    (fun r hc ok id len => .inl (called_of_sub sub 25 4 r hc ok id len))
    (fun r hc ok id len => .inr (called_of_sub sub 44 4 r hc ok id len))

/-- Compose the ordered message projections, with the manifest recovered
from the same entry and heap. Only the public child statement is taken
from the proof-system layer. -/
theorem joinedAt_of_messages {E : Type} {ev : Dg → Dg → Backend E}
    {Says : Dg → (Nat → Word) → Prop} {ns : List Dg}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (textCalls : ∀ mem, Provides (BookSem sbpfEvidenceBook mem sponge) 30 28 (TextOk mem sponge))
    (step : Heap → MessageStep)
    (messages : ∀ mem, Provides (BoundedCall mem sponge) 25 4 (MessagePost H Q mem (step mem)))
    (assignments : ∀ mem, Provides (BoundedCall mem sponge) 44 4 (MessagePost H Q mem (step mem)))
    (read : ∀ mem inst root, Deployment H Q mem root → Manifest mem sponge inst → ∀ p claim next, step mem p claim next →
      Closing.EvidenceHeld H Q (ev inst root) inst claim)
    (slots : ∀ j name S, 5 < j → j < 8 → ns[j]? = some name → Says name S → Public sponge S) :
    Closing.JoinedAt H Q ev Says ns := by
  intro j name S lo hi reg said
  obtain ⟨mem, a, b, ret, entryCall, post, count, root⟩ := slots j name S lo hi reg said
  let inst := dgS S (nameWords + instAt)
  let acc := dgS S (nameWords + preAt)
  have facts := entryCall.use (entry_provides hs hp (textCalls mem)) rfl
  change Deployment H Q mem (initialRoot mem ret) ∧ Manifest mem sponge inst ∧ 0 < (mem 0#64).1.toNat ∧ (mem 0#64).1.toNat < 65 ∧
    (mem (mem ret).2).1 = (mem 0#64).1 ∧
    FirstMessage mem sponge (mem 0#64).2 (mem 0#64).1 acc.words (mem ret).1 at facts
  obtain ⟨opened, manifest, pos, limit, out, first⟩ := facts
  rw [← post, ← count, out, ← root]
  have walk : MessagePost H Q mem (step mem) (mem 0#64).2 (mem 0#64).1 acc.words (mem ret).1 :=
    first.elim (fun run => run.use (messages mem) rfl) (fun run => run.use (assignments mem) rfl)
  obtain ⟨ds, b⟩ := evidenceBatch_of_messages walk pos limit (read mem inst _ opened manifest)
  exact ⟨ds, .inl b⟩

#assert_std_axioms public_of_run provides_bounded entry_provides joinedAt_of_messages

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
