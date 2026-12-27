-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.RulesAccount

/-! # The smaller items' regions meet their contracts -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

theorem tick_paid (budget : Option Nat) :
    PaysRow H Q sponge budget tickSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold tickProg
  dsimp only
  bstep p hp
  bstep zero h0
  bstep one h1
  bstep u h2
  bstep slot h3
  bstep ok h4
  bstep u h5
  bstep acts h6
  bjump k next
  rw [h0] at h2
  have ne := ne_of_mask h4 h5
  rw [h3, h1] at ne
  refine next.next' (.tick (cw.cx V) h2 ne) ?_ ?_ ⟨trivial, trivial, trivial⟩
  · simp only [CW.cx, h3, h1]
  · simp only [CW.ac, h6, h1]; rfl

theorem begin_paid (hs : IsComp H Q sponge) (budget : Option Nat) :
    PaysRow H Q sponge budget beginSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold beginProg
  dsimp only
  bstep p hp
  bstep zero h0
  bstep one h1
  bstep u h2
  bfrag readD_bwp (by wlt) with tx h3
  bstep p1 h4
  bfrag readD_bwp (by wlt) with s h5
  bstep p2 h9
  bfrag readD_bwp (by wlt) with pay h10
  bfrag hashD_bwp hs (by dlt) (by dlt) with salt h11
  bfrag hashD_bwp hs (by dlt) (by dlt) with nm h6
  bfrag hashD_bwp hs (by dlt) (by dlt) with ev h7
  bstep q h8
  bjump k next
  rw [h0] at h2
  rw [dw0 h0] at h6 h7
  rw [h11.1] at h6
  refine next.next' (.begin (cw.cx V) (tx.v V) (s.v V) (pay.v V) h2 h11.2 ⟨h6.2, trivial⟩ ⟨h7.2, trivial⟩) ?_ ?_ ⟨trivial, trivial, trivial⟩
  · simp only [CW.cx, h0, h1, h6.1, h7.1]; rfl
  · simp only [CW.ac, Ac.after, w64_zero]; rfl

theorem exit_paid (hs : IsComp H Q sponge) (budget : Option Nat) :
    PaysRow H Q sponge budget exitSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold exitProg
  dsimp only
  bstep p hp
  bstep zero h0
  bstep one h1
  bstep two h2
  bstep three h23
  bstep ok h3
  bstep u h4
  bfrag readD_bwp (by wlt) with to h5
  bstep p1 h6
  bfrag readD_bwp (by wlt) with rest h18
  bstep p2 h19
  bfrag readD_bwp (by wlt) with data h24
  bstep p3 h25
  bstep n h7
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h8⟩
  bstep value h26
  bstep wrote h27
  bstep told h28
  bstep u h29
  bstep back h30
  bstep own h31
  bstep u h32
  bstep byte h34
  bstep low h35
  bstep five h36
  bstep token h37
  bstep plain h38
  bstep u h39
  bstep fn h9
  refine SemBWP.step (smallM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h10⟩
  bstep vault h11
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h12⟩
  bstep eight h13
  bfrag hashD_bwp hs (by dlt) (by dlt) with o1 h20
  bfrag hashD_bwp hs (by dlt) (by dlt) with o2 h21
  bfrag hashD_bwp hs (by dlt) (by dlt) with o3 h33
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h22⟩
  bfrag chainM_bwp hs _ (by dlt) (by dall) with ev h14
  bfrag chainM_bwp hs _ (by dlt) (by dall) with exits h16
  bstep q h17
  bjump k next
  have ne := ne_of_mask h3 h4
  have h10 := h10 rfl
  have h12 := h12 rfl
  rw [h9] at h10
  rw [h11] at h12
  simp only [List.map_cons, List.map_nil, dwv, h0, h13] at h14
  simp only [List.map_cons, List.map_nil, dwv, h0, h2] at h16
  simp only [dwv, h0, h13] at h20
  rw [h20.1] at h21
  rw [h21.1] at h33
  rw [h28, h27, h26, h0, h1, maskOf_or_maskOf, maskOf_getLsbD_zero, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h29
  rw [h31, h30, h23, maskOf_not_eq, maskOf_getLsbD_zero, Bool.not_eq_true', decide_eq_false_iff_not] at h32
  rw [h38, h37, h36, h35, h34, maskOf_not_eq, maskOf_getLsbD_zero, Bool.not_eq_true', decide_eq_false_iff_not] at h39
  refine next.next' (.exit (cw.cx V) ⟨to.v V, V n.1.id, V n.2.id, data.v V⟩ (rest.v V) ne (h8 rfl) h10 h12 h29 h32 h39 ⟨h20.2, h21.2, h33.2⟩
    ((h22 rfl).trans h33.1) h14.2) ?_ ?_ ⟨trivial, trivial, h16.2⟩
  · simp only [CW.cx, h9, h11, h14.1]
  · simp only [CW.ac, Ac.after, w64_zero, h16.1]; rfl

theorem finish_paid (hs : IsComp H Q sponge) (budget : Option Nat) :
    PaysRow H Q sponge budget finishSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold finishProg
  dsimp only
  bstep p hp
  bstep zero h0
  bstep one h1
  bstep two h2
  bstep ok h3
  bstep u h4
  bstep legs h5
  bstep wrote h6
  bstep ok2 h7
  bstep u h8
  bstep owes h25
  bstep ran h26
  bstep u h27
  bstep f h9
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h10⟩
  bstep s h11
  bstep u h12
  bstep u h13
  bstep fees h14
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h15⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h16⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h24⟩
  bfrag enterM_bwp hs (by wlt) (by dlt) (by dlt) (by dlt) with done h17
  bstep nine h18
  bfrag hashD_bwp hs (by dlt) (by dlt) with e h19
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
  intro cl _ _ _ ⟨_, _, h20⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with claims h21
  bstep acts h22
  bstep q h23
  bjump k next
  have ne := ne_of_mask h3 h4
  have h15 := h15 rfl
  have h16 := h16 rfl
  have h24 := h24 rfl
  rw [dw0 h0] at h24
  rw [h14] at h15
  rw [h0] at h12 h13
  rw [h11] at h12
  rw [dw0 h0] at h17
  simp only [dwv, h0, h18] at h19
  rw [h1] at h6
  rw [h2] at h5
  rw [h7, h6, h5, maskOf_or_maskOf, maskOf_getLsbD_zero, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h8
  rw [h6, maskOf_getLsbD_zero] at h20 h21
  rw [h26, h25, h2, maskOf_not_eq, maskOf_getLsbD_zero, Bool.not_eq_true', decide_eq_false_iff_not] at h27
  refine next.next' (.finish (cw.cx V) (V f.1.id) (done.v V) ne h8 h27 (h10 rfl) h12 h13 h15 h16 h24 h17 h19.2) ?_ ?_ ⟨?_, trivial, trivial⟩
  · simp only [CW.cx, h0, h14]
  · simp only [CW.ac, Ac.after, h21, h22, h1, w64_one]
    by_cases w : V cw.wr.id = 1#64
    · have t := (h20 (by simp [w])).1
      simp only [w, decide_true, ite_true, t, h19.1]
      simp only [show (cw.cx V).wr = 1#64 from w, ite_true]; rfl
    · simp only [w, decide_false, Bool.false_eq_true, ite_false]
      simp only [show ¬ (cw.cx V).wr = 1#64 from w, ite_false]; rfl
  · by_cases w : V cw.wr.id = 1#64
    · have t := (h20 (by simp [w])).2
      rw [h19.1] at t
      simp only [show (cw.cx V).wr = 1#64 from w, ite_true]
      exact ⟨t, trivial⟩
    · simp only [show ¬ (cw.cx V).wr = 1#64 from w, ite_false]; trivial

theorem draw_paid (hs : IsComp H Q sponge) (budget : Option Nat) :
    PaysRow H Q sponge budget drawSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold drawProg
  dsimp only
  bstep p hp
  bstep zero h0
  bstep one h1
  bstep two h2
  bstep u h3
  bstep n h4
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h5⟩
  bstep fees h6
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h7⟩
  bstep vault h8
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h9⟩
  bstep sa h10
  bstep sb h11
  bstep sc h12
  bstep sd h13
  bfrag chainM_bwp hs _ (by dlt) (by dall) with exits h14
  bstep acts h15
  bstep q h16
  bjump k next
  have h7 := h7 rfl
  have h9 := h9 rfl
  rw [h6] at h7
  rw [h8] at h9
  rw [h0] at h3
  simp only [List.map_cons, List.map_nil, dwv, h0, h2, h10, h11, h12, h13] at h14
  refine next.next' (.draw (cw.cx V) (V n.1.id) h3 (h5 rfl) h7 h9) ?_ ?_ ⟨trivial, trivial, h14.2⟩
  · simp only [CW.cx, h6, h8]
  · simp only [CW.ac, Ac.after, h15, h1, w64_one, h14.1]; rfl

theorem deposit_paid (hs : IsComp H Q sponge) (budget : Option Nat) :
    PaysRow H Q sponge budget depositSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold depositProg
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
  bstep n h4
  refine SemBWP.step (tagM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, _, h5, _⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h6⟩
  bfrag portM_bwp (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) h0 with pt' h7
  bfrag chainM_bwp hs _ (by dlt) (by dall) with head h8
  bfrag hashD_bwp hs (by dlt) (by dlt) with old h9
  bfrag hashD_bwp hs (by dlt) (by dlt) with new h10
  bfrag putM_bwp hs (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) with acc h11
  bstep vault h15
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h16⟩
  bstep p7 h12
  bfrag readD_bwp (by wlt) with data h13
  refine SemBWP.step (queueM_bwp hs (cw_lt (by omega)) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) h0 h1) ?_
  intro ⟨inbox, deposits, acts⟩ _ _ _ ⟨_, ⟨_, _, _⟩, ⟨_, ne, h14, h19⟩, h17, h18⟩
  dsimp only at *
  bstep q h20
  bjump next_ next
  rw [h0] at h2 h7
  have h16 := h16 rfl
  rw [h15] at h16
  simp only [List.map_cons, List.map_nil, dw0 h0] at h8
  rw [h8.1] at h9 h10
  rw [h0] at h17 h18
  have e₁ : chain H [k.v V, vk.v V, m.v V, fl.v V, cm.v V, pt.v V] = old.v V := h9.1.symm
  have e₂ : chain H [k.v V, vk.v V, m.v V, fl.v V, cm.v V, pt'.v V] = new.v V := h10.1.symm
  have old_ : ChainIn H Q Dg.zero [k.v V, vk.v V, m.v V, fl.v V, cm.v V, pt.v V] :=
    ChainIn.append (l := [_, _, _, _, _]).2 ⟨h8.2, h9.2, trivial⟩
  have new_ : ChainIn H Q Dg.zero [k.v V, vk.v V, m.v V, fl.v V, cm.v V, pt'.v V] :=
    ChainIn.append (l := [_, _, _, _, _]).2 ⟨h8.2, h10.2, trivial⟩
  refine next.next' (.deposit (cw.cx V) (k.v V) (vk.v V) (m.v V) (fl.v V) (cm.v V) (pt.v V) (pt'.v V) (acc.v V) (data.v V) (V n.1.id)
    h2 ne h5 (h6 rfl) h7 h16 old_ new_
    (by rw [e₁, e₂]; exact h11)) ?_ ?_ ⟨trivial, h18, trivial⟩
  · simp only [CW.cx, h14, h15]
  · simp only [CW.ac, h17, h19]; rfl

theorem tick_region : RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) tickSrc := tick_paid none

theorem begin_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) beginSrc := begin_paid hs none

theorem exit_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) exitSrc := exit_paid hs none

theorem finish_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) finishSrc := finish_paid hs none

theorem draw_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) drawSrc := draw_paid hs none

theorem deposit_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) depositSrc := deposit_paid hs none

#assert_std_axioms tick_region begin_region exit_region finish_region draw_region deposit_region

end PanZk.Zkvm.SolanaSquared.Book
