-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Signed

/-! # The region of an upgrade meets its contract -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

-- To see that the statement is a proposition Lean would run the whole program first.
attribute [local irreducible] upgradeProg in
set_option maxHeartbeats 1000000 in
theorem upgrade_paid (hs : IsComp H Q sponge) (budget : Option Nat) :
    PaysRow H Q sponge budget upgradeSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold upgradeProg
  (try dsimp only)
  bstep p hp
  bstep zero h0
  bstep one h1
  bstep u h2
  refine SemBWP.step (readVk_bwp (by wlt)) ?_
  intro ⟨k, vk, m, fl, cm, pt⟩ _ _ _ ⟨_, ⟨_, _, hm, _, _, _⟩, _⟩
  dsimp only at *
  have ⟨_, _, _, _⟩ := hm
  refine SemBWP.step (changeReadM_bwp (by wlt)) ?_
  intro ⟨vk', s1, s2, s3, salt⟩ _ _ _ ⟨_, hv, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _⟩
  dsimp only at *
  have ⟨_, _, _, _⟩ := hv
  refine SemBWP.step (tagM_bwp (by wlt)) ?_
  intro floored _ _ _ ⟨_, _, h9, h10⟩
  refine SemBWP.step (laterM_bwp (by wlt) (by wlt) (by wlt) h1) ?_
  intro n _ _ _ ⟨_, _, later, _⟩
  refine SemBWP.step (nextNonceM_bwp (by wlt) (by wlt) h1) ?_
  intro nonce _ _ _ ⟨_, _, hn, ne⟩
  bstep ok2 h17
  bstep u h18
  refine SemBWP.step (memberM_bwp hs (by wlt) (by dlt) (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h19⟩
  (try dsimp only)
  bfrag chainM_bwp hs _ (by dlt) (by dall) with old h20
  bfrag chainM_bwp hs _ (by dlt) (by dall) with new h21
  bfrag putM_bwp hs (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) with acc h22
  bstep three h23
  bstep four h24
  bstep five h25
  bfrag chainM_bwp hs _ (by dlt) (by dall) with ud h26
  bfrag enterM_bwp hs (by wlt) (by dlt) (by dlt) (by dlt) with done h27
  bfrag chainM_bwp hs _ (by dlt) (by dall) with hd h28
  bfrag chainM_bwp hs _ (by dlt) (by dall) with fd h29
  refine SemBWP.step (agreeM_bwp (C := stepContractsAt H Q budget) rfl rfl hs (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (dw0 h0) h0) ?_
  intro c1 _ _ _ ⟨_, _, says, c1_⟩
  (try dsimp only)
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
  intro c2 _ _ _ ⟨_, _, h31⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with claims h32
  bstep acts h33
  bstep q h34
  bjump next_ next
  rw [h0] at h2
  have ne' : vk'.v V ≠ Dg.zero := by
    intro e
    have o := ne_of_mask h17 h18
    simp only [DW.v, Dg.zero, Dg.mk.injEq] at e
    exact o e.1
  simp only [List.map_cons, List.map_nil, dw0 h0, dwv, h0, hn, h23, h24, h25] at h20 h21 h26 h28 h29
  rw [dw0 h0] at h27
  rw [h26.1] at h27 h28
  rw [h20.1, h21.1] at h22
  rw [h28.1] at says c1_
  rw [h29.1] at h31
  rw [h10, maskOf_getLsbD_zero] at h31 h32
  have c1_ : c1.v V = chainFrom H (cw.claims.v V) (if (V s2.2.id).getLsbD 0 then [] else [chain H (consentOf (vk.v V) (chain H (handoverOf (k.v V) (vk'.v V) (V n.id))))]) ∧
      ChainIn H Q (cw.claims.v V) (if (V s2.2.id).getLsbD 0 then [] else [chain H (consentOf (vk.v V) (chain H (handoverOf (k.v V) (vk'.v V) (V n.id))))]) := c1_
  have h19 := h19 rfl
  rw [dw0 h0] at h19
  refine next.next' (.upgrade (cw.cx V) (k.v V) (vk.v V) (m.v V) (fl.v V) (cm.v V) (pt.v V) (vk'.v V) (acc.v V) (done.v V)
    ((V s2.2.id).getLsbD 0) h2 (V n.id) later h9 ne ne' h19 h20.2 h21.2 h22 h26.2 h28.2 h29.2 h27 (fun t => ?_)) ?_ ?_ ⟨ChainIn.append.2 ⟨c1_.2, ?_⟩, trivial, trivial⟩
  · exact says t
  · simp only [CW.cx]
  · simp only [CW.ac, Ac.after, h32, h33, h1, w64_one, chainFrom_append, ← c1_.1]
    by_cases w : V m.a.id = tagFloor
    · simp only [w, decide_true, ite_true, (h31 (by simp [w])).1, show (m.v V).a = tagFloor from w]; rfl
    · simp only [w, decide_false, Bool.false_eq_true, ite_false, show ¬ (m.v V).a = tagFloor from w]; rfl
  · show ChainIn H Q (chainFrom H (cw.claims.v V) _) _
    rw [← c1_.1]
    by_cases w : V m.a.id = tagFloor
    · rw [show (m.v V).a = tagFloor from w, ite_eq_left rfl]; exact ⟨(h31 (by simp [w])).2, trivial⟩
    · rw [ite_eq_right (show ¬ (m.v V).a = tagFloor from w)]; trivial

attribute [local irreducible] upgradeProg in
theorem upgrade_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) upgradeSrc := upgrade_paid hs none

#assert_std_axioms upgrade_region

end PanZk.Zkvm.SolanaSquared.Book
