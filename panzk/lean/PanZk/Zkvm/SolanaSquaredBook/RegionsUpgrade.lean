-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Rules

/-! # The region of an upgrade meets its contract -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

theorem upgrade_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) upgradeSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold upgradeProg
  dsimp only
  bstep p hp
  bstep zero h0
  bstep one h1
  bstep u h2
  refine SemBWP.step (readVk_bwp (by wlt)) ?_
  intro ⟨k, vk, m, fl, cm, pt⟩ _ _ _ ⟨_, ⟨_, _, hm, _, _, _⟩, _⟩
  dsimp only at *
  have ⟨_, _, _, _⟩ := hm
  bstep p6 h3
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro vk' _ _ _ ⟨_, hv, h4⟩
  have ⟨_, _, _, _⟩ := hv
  bstep p7 h5
  bstep s1 h6
  bstep p8 h7
  bstep s2 h8
  refine SemBWP.step (tagM_bwp (by wlt)) ?_
  intro floored _ _ _ ⟨_, _, h9, h10⟩
  bstep nonce h11
  bstep ok h12
  bstep u h13
  bstep o1 h14
  bstep o2 h15
  bstep o3 h16
  bstep ok2 h17
  bstep u h18
  bfrag putM_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) with r h19
  bfrag chainM_bwp hs _ (by dlt) (by dall) with old h20
  bfrag chainM_bwp hs _ (by dlt) (by dall) with new h21
  bfrag putM_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) with acc h22
  bstep three h23
  bstep four h24
  bstep five h25
  bfrag chainM_bwp hs _ (by dlt) (by dall) with ud h26
  bfrag putM_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) with done h27
  bfrag chainM_bwp hs _ (by dlt) (by dall) with hd h28
  bfrag chainM_bwp hs _ (by dlt) (by dall) with fd h29
  bfrag hashD_bwp hs (by dlt) (by dlt) with c1 h30
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
  intro c2 _ _ _ ⟨_, _, h31⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with claims h32
  bstep acts h33
  bstep q h34
  bjump next_ next
  rw [h0] at h2
  have ne := ne_of_mask h12 h13
  rw [h11, h1] at ne
  have ne' : vk'.v V ≠ Dg.zero := by
    intro e
    have o := ne_of_mask h17 h18
    simp only [DW.v, Dg.zero, Dg.mk.injEq] at e
    rw [h16, h15, h14, e.1, e.2.1, e.2.2.1, e.2.2.2] at o
    exact o rfl
  simp only [List.map_cons, List.map_nil, dw0 h0, dwv, h0, h11, h1, h23, h24, h25] at h20 h21 h26 h28 h29
  rw [dw0 h0] at h27
  rw [h26.1] at h27 h28
  rw [h20.1, h21.1] at h22
  rw [h28.1] at h30
  rw [h30.1, h29.1] at h31
  rw [h10, maskOf_getLsbD_zero] at h31 h32
  refine next.next' (.upgrade (cw.cx V) (k.v V) (vk.v V) (m.v V) (fl.v V) (cm.v V) (pt.v V) (vk'.v V) (acc.v V) (done.v V) (r.v V)
    h2 h9 ne ne' h19 h20.2 h21.2 h22 h26.2 h28.2 h29.2 h27) ?_ ?_ ⟨⟨h30.2, ?_⟩, trivial, trivial⟩
  · simp only [CW.cx]
  · simp only [CW.ac, Ac.after, h32, h33, h1, w64_one]
    by_cases w : V m.a.id = tagFloor
    · simp only [w, decide_true, ite_true, (h31 (by simp [w])).1, show (m.v V).a = tagFloor from w]; rfl
    · simp only [w, decide_false, Bool.false_eq_true, ite_false, h30.1, show ¬ (m.v V).a = tagFloor from w]; rfl
  · by_cases w : V m.a.id = tagFloor
    · rw [show (m.v V).a = tagFloor from w, ite_eq_left rfl]; exact ⟨(h31 (by simp [w])).2, trivial⟩
    · rw [ite_eq_right (show ¬ (m.v V).a = tagFloor from w)]; trivial

#assert_std_axioms upgrade_region

end PanZk.Zkvm.SolanaSquared.Book
