-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceMessage

/-! Common suffix of a program invocation and a System assignment. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

/-- A non-final message passes its new accumulator to a checked invocation
or assignment. The final message has no successor and returns that digest. -/
theorem bwp_messageTail {M : RegionPost} (h25 : Provides C 25 4 M) (h44 : Provides C 44 4 M)
    {after : DW} {remaining one region next z : Wire}
    (ha : after.Lt n) (hr : remaining.id < n) (ho : one.id < n) (vo : V one.id = 1#64)
    (hg : region.id < n) (hp : next.id < n) (hz : z.id < n) (vz : V z.id = 0#64) :
    SemBWP mem sponge C V g true n es (do
      let left ← remaining -w one
      sem_if (← neZeroW left) then do
        messageM region next left after
      else do
        requireEqW next z
        return (← allocD after).fromHashPtr)
      (fun ret n' _ => n ≤ n' ∧ ret.id < n' ∧
        if V remaining.id - 1#64 = 0#64 then
          V next.id = 0#64 ∧ recAt mem (V ret.id) = after.v V
        else M (V next.id) (V remaining.id - 1#64) (after.v V).words (V ret.id)) := by
  refine (SemBWP.of_semWP (wp_subW hr ho)).step fun left _ _ _ ⟨_, hl, _, vl⟩ => ?_
  refine (SemBWP.of_semWP (wp_neZeroW hl)).step fun more m _ _ ⟨_, hm, _, vm⟩ => ?_
  refine (bwp_ifW hm
    (Q1 := fun t j _ => m < j ∧ t.id < j ∧ ((V more.id).getLsbD 0 = true →
      M (V next.id) (V left.id) (after.v V).words (V t.id)))
    (Q2 := fun f j _ => m < j ∧ f.id < j ∧ ((V more.id).getLsbD 0 = false →
      V next.id = 0#64 ∧ recAt mem (V f.id) = after.v V))
    (fun _ _ _ _ _ => by
      refine (bwp_messageM h25 h44 (by omega) (by omega) (by omega) (ha.mono (by omega))).weaken ?_
      intro _ _ _ _ ⟨_, ht, h⟩
      exact ⟨by omega, ht, fun b => (h (by rw [b]; rfl)).2⟩)
    (fun _ _ _ hq _ _ _ _ _ => by
      have := hq.1
      refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step
        fun _ _ _ _ ⟨_, _, eq⟩ => ?_
      refine (allocD_bwp (ha.mono (by omega))).step fun p _ _ _ ⟨_, l, e⟩ => ?_
      exact .pure fun _ _ _ => ⟨by omega, l, fun b =>
        ⟨(eq (by rw [b]; rfl)).trans vz, e (by rw [b]; rfl)⟩⟩)
    (fun _ _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ h => ⟨h.1, h.2.1⟩)).weaken ?_
  intro ret _ _ _ ⟨t, f, _, _, _, _, _, lr, _, _, ht, hf, vr⟩
  refine ⟨by omega, lr, ?_⟩
  rw [vo] at vl
  rw [← vl, vr]
  have bit : (V more.id).getLsbD 0 = decide (V left.id ≠ 0#64) := by
    rw [vm, maskOf_getLsbD_zero]
  by_cases h : V left.id = 0#64
  · have b : (V more.id).getLsbD 0 = false := by rw [bit, h]; decide
    simpa only [b, h, Bool.false_eq_true, ↓reduceIte] using hf.2.2 b
  · have b : (V more.id).getLsbD 0 = true := by rw [bit, decide_eq_true h]
    simpa only [b, h, ↓reduceIte] using ht.2.2 b

#assert_std_axioms bwp_messageTail

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
