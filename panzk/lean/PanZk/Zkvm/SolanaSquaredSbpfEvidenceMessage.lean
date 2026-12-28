-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCommon

/-! The next message can use either region, with the same four-word carry. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

theorem bwp_messageM {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {M : RegionPost}
    {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    (h25 : Provides C 25 4 M) (h44 : Provides C 44 4 M)
    {region p left : Wire} {after : DW}
    (hr : region.id < n) (hp : p.id < n) (hl : left.id < n) (ha : after.Lt n) :
    SemBWP mem sponge C V g gVal n es (messageM region p left after)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ (gVal = true →
        (V region.id = 25#64 ∨ V region.id = 44#64) ∧
        M (V p.id) (V left.id) (after.v V).words (V o.id))) := by
  unfold messageM k
  bstep runTag hrunTag
  bstep isRun hrun
  bstep assignTag hassignTag
  bstep isAssign hassign
  bstep either heither
  bstep checked hcheck
  refine (bwp_callW (by omega) (by omega) (by omega)
    (wires_lt (ha.mono (by omega)))).weaken ?_
  intro o _ _ le ⟨_, ho, sub, _⟩
  refine ⟨by omega, ho, fun active => ?_⟩
  have tag : V region.id = 25#64 ∨ V region.id = 44#64 := by
    simpa only [heither, BitVec.getLsbD_or, hrun, hassign, hrunTag, hassignTag,
      maskOf_getLsbD_zero, Bool.or_eq_true, decide_eq_true_eq] using hcheck active
  refine ⟨tag, ?_⟩
  rcases tag with hr | hr
  · exact h25 _ (sub active) rfl hr rfl
  · exact h44 _ (sub active) rfl hr rfl

#assert_std_axioms bwp_messageM

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
