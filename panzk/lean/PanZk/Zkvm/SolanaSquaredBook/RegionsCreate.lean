-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Rules

/-! # The region of a new account meets its contract -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

theorem create_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) createSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold createProg
  (try dsimp only)
  bstep p hp
  bstep zero h0
  bstep one h1
  bstep u h2
  bfrag readD_bwp (by wlt) with k h3
  bstep p1 h4
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro vk _ _ _ ⟨_, hv, h5⟩
  have ⟨_, _, _, _⟩ := hv
  bstep p2 h6
  bfrag readD_bwp (by wlt) with fl₀ h7
  bstep p3 h8
  bfrag readD_bwp (by wlt) with cm h9
  bstep p4 h10
  bstep s h11
  bstep p5 h12
  bstep how h13
  bstep floored h14
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with fl h15
  bstep a h16
  bstep b h17
  bstep tag h18
  bstep ok h19
  bstep u h20
  refine SemBWP.step (memberM_bwp (by wlt) (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h21⟩
  (try dsimp only)
  bfrag chainM_bwp hs _ (by dlt) (by dall) with new h22
  bfrag putM_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) with acc h23
  bstep five h24
  bfrag chainM_bwp hs _ (by dlt) (by dall) with f h25
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
  intro cl _ _ _ ⟨_, _, h26⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with claims h27
  bstep acts h28
  bstep q h29
  bjump next_ next
  rw [h0] at h2
  have ne : vk.v V ≠ Dg.zero := fun e => ne_of_mask h19 h20 (congrArg Dg.a e)
  rw [dw0 h0] at h15 h23
  rw [h14, maskOf_getLsbD_zero] at h15 h18 h26 h27
  rw [h16, h17] at h18
  simp only [List.map_cons, List.map_nil, dw0 h0, dwv, h0, h18, h24] at h22 h25
  rw [h22.1] at h23
  rw [h25.1] at h26
  obtain ⟨r, h21⟩ := h21 rfl
  refine next.next' (.create (cw.cx V) (k.v V) (vk.v V) (fl.v V) (cm.v V) (acc.v V) r ((V how.1.id).getLsbD 0) h2 ne
    (fun t => by rw [h15, t]; rfl) h21 h22.2 h23 h25.2) ?_ ?_ ⟨?_, trivial, trivial⟩
  · simp only [CW.cx]
  · simp only [CW.ac, Ac.after, h27, h28, h1, w64_one]
    by_cases w : (V how.1.id).getLsbD 0 = true
    · simp only [w, ite_true, (h26 (by simpa using w)).1]; rfl
    · simp only [w, Bool.false_eq_true, ite_false]; rfl
  · by_cases w : (V how.1.id).getLsbD 0 = true
    · simp only [w, ite_true]; exact ⟨(h26 (by simpa using w)).2, trivial⟩
    · simp only [w, Bool.false_eq_true, ite_false]; trivial

#assert_std_axioms create_region

end PanZk.Zkvm.SolanaSquared.Book
