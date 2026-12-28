-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRules

/-! Padding shared by text and the two account data regions. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

def padOfSpec (one : Word) := (one <<< 5) - one

def paddedSpec (more : Nat) (left one pad w : Word) (q : Nat) : Word :=
  if (w64 (more+8*q+8)).toNat ≤ left.toNat then w
  else ((w &&& (one - 1#64)) ^^^ pad) &&& maskOf (decide ((w64 (more+8*q)).toNat ≤ left.toNat))

theorem bwp_padOf {one : Wire} (ho : one.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (padOf one)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = padOfSpec (V one.id)) := by
  unfold padOf
  bstep x hx
  refine (SemBWP.of_semWP (wp_subW (by omega) (by omega))).weaken ?_
  intro y _ _ _ ⟨_,hy,_,ey⟩
  refine ⟨by omega, hy, ?_⟩
  rw [ey, hx]; rfl

theorem bwp_padded (more : Nat) {left one pad w : Wire} (hl : left.id < n)
    (ho : one.id < n) (hp : pad.id < n) (hw : w.id < n) (q : Nat) :
    SemBWP mem sponge CallOk V g gVal n es (padded more left one pad w q)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
        V o.id = paddedSpec more (V left.id) (V one.id) (V pad.id) (V w.id) q) := by
  unfold padded k
  bstep a ea
  bone (wp_leW (by wlt) (by wlt)) with full ef
  bstep b eb
  bone (wp_leW (by wlt) (by wlt)) with active esome
  bstep u eu
  bstep m em
  bstep low el
  bone (wp_xorW (by wlt) (by wlt)) with cut ec
  bstep t et
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, bound, _, eo⟩
  refine ⟨by omega, bound, ?_⟩
  simp only [eo, et, ec, el, em, eu, esome, eb, ef, ea, maskOf_getLsbD_zero,
    decide_eq_true_eq, paddedSpec, w64]
  rfl

#assert_std_axioms bwp_padOf bwp_padded

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
