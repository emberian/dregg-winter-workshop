-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Signed

/-! # The region of a leg meets its contract -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

set_option maxHeartbeats 1000000 in
theorem leg_paid (hs : IsComp H Q sponge) (budget : Option Nat) :
    PaysRow H Q sponge budget legSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold legProg
  dsimp only
  bstep p hp
  bstep zero h0
  bstep one h1
  bstep two h2
  bstep ok h3
  bstep u h4
  refine SemBWP.step (readVk_bwp (by wlt)) ?_
  intro ⟨k, vk, m, fl, cm, pt⟩ _ _ _ ⟨_, ⟨_, _, hm, _, _, _⟩, _⟩
  dsimp only at *
  have ⟨_, _, _, _⟩ := hm
  bstep p6 h5
  bfrag readD_bwp (by wlt) with cm' h6
  bstep p7 h7
  bstep x h8
  bstep p8 h9
  bstep y h10
  bstep p9 h11
  bstep s h12
  bstep p10 h13
  bstep ks h14
  refine SemBWP.step (tagM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, _, h15, _⟩
  bstep signed h32
  bstep rest h17a
  bstep low h17b
  bstep left h17
  bstep n h18
  bstep nonce h16
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hless⟩
  refine SemBWP.step (ownM_bwp (by wlt) (by wlt)) ?_
  intro _ _ _ _ ⟨_, own⟩
  bstep far hf0
  bstep kept hf1
  bstep same hfq
  bstep last hf2
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hle⟩
  bfrag portM_bwp (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) h0 with pt' h19
  bstep fn h20
  refine SemBWP.step (smallM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h21⟩
  refine SemBWP.step (flowM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0) ?_
  intro f _ _ _ ⟨_, ⟨_, _⟩, h22⟩
  bfrag chainM_bwp hs _ (by dlt) (by dall) with head h23
  bfrag chainM_bwp hs _ (by dlt) (by dall) with old h24
  bfrag chainM_bwp hs _ (by dlt) (by dall) with new h25
  bfrag putM_bwp hs (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) with acc h26
  bfrag chainM_bwp hs _ (by dlt) (by dall) with call h27
  bfrag chainM_bwp hs _ (by dlt) (by dall) with l h28
  bstep seven h29
  bfrag chainM_bwp hs _ (by dlt) (by dall) with ev h30
  bfrag hashD_bwp hs (by dlt) (by dlt) with nm h31
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  refine (signedM_bwp (C := stepContractsAt H Q budget) rfl rfl hs (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0 (by decide)).weaken ?_
  intro _ _ _ _ ⟨_, says⟩
  bstep not h35
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
  intro cl _ _ _ ⟨_, _, h36⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with claims h37
  bstep q h38
  bjump next_ next
  have op := ne_of_mask h3 h4
  have less := hless rfl
  rw [h16, h1] at less
  obtain ⟨later, ne⟩ := later_word h18 less
  have h21 := h21 rfl
  rw [h20] at h21
  simp only [List.map_cons, List.map_nil, dw0 h0, dwv, h0, h1, h16, h29] at h23 h24 h25 h27 h28 h30
  rw [h23.1] at h24 h25
  rw [h27.1] at h28 h30
  have old_ : ChainIn H Q Dg.zero [k.v V, vk.v V, m.v V, fl.v V, cm.v V, pt.v V] := ChainIn.append.2 ⟨h23.2, h24.2⟩
  have new_ : ChainIn H Q Dg.zero [k.v V, vk.v V, ⟨(m.v V).a, V n.id + 1#64, (m.v V).c, (m.v V).d⟩, fl.v V, cm'.v V, pt'.v V] :=
    ChainIn.append.2 ⟨h23.2, h25.2⟩
  have hl : ChainIn H Q Dg.zero (legOf (cw.tx.v V) (k.v V) (cm'.v V) (V x.1.id) (V x.2.id) (V y.1.id) (cm.v V) (vk.v V) (cw.inst.v V) (V n.id) (V last.id)) :=
    ChainIn.append.2 ⟨h27.2, h28.2⟩
  have el : l.v V = chain H (legOf (cw.tx.v V) (k.v V) (cm'.v V) (V x.1.id) (V x.2.id) (V y.1.id) (cm.v V) (vk.v V) (cw.inst.v V) (V n.id) (V last.id)) :=
    h28.1
  -- What is claimed names the ledger's slot.
  have eu : (V y.2.id).getLsbD 0 = false → V last.id = V cw.slot.id := fun w => by
    have ahead : V far.id = 0#64 := by
      rw [hfq, hf1, h32, maskOf_getLsbD_zero, w]
      simp only [Bool.false_eq_true, ite_false, h0]
    rw [hf2, ahead, BitVec.add_zero]
  rw [h24.1, h25.1] at h26
  rw [h32] at says h37 h35
  rw [h35, maskOf_not_eq] at h36
  rw [maskOf_getLsbD_zero] at says h36 h37
  rw [el] at h36
  refine next.next' (.leg (cw.cx V) (k.v V) (vk.v V) (m.v V) (fl.v V) (cm.v V) (pt.v V) (cm'.v V) (pt'.v V) (acc.v V)
    (V x.1.id) (V x.2.id) (V y.1.id) (V fn.id) (V f.1.id) (V f.2.id) ((V y.2.id).getLsbD 0) op (V n.id) ⟨later, own⟩ h15 ne h19 ⟨h20, by rw [h20]; exact h21⟩ h22
    old_ new_ h26 (V last.id) ⟨hle rfl, eu⟩ hl h31.2 h30.2 (fun t => ?_)) ?_ ?_ ⟨?_, trivial, trivial⟩
  · have says := says (by simpa using t)
    rw [el] at says
    exact says
  · simp only [CW.cx, h2, h31.1, h30.1]; rfl
  · simp only [CW.ac, Ac.after, h37, w64_zero]
    by_cases w : (V y.2.id).getLsbD 0 = true
    · simp only [w, ite_true]; rfl
    · rw [eu (by simpa using w)] at h36
      simp only [w, Bool.false_eq_true, ite_false, (h36 (by simpa using w)).1]; rfl
  · by_cases w : (V y.2.id).getLsbD 0 = true
    · simp only [w, ite_true]; trivial
    · rw [eu (by simpa using w)] at h36
      simp only [w, Bool.false_eq_true, ite_false]; exact ⟨(h36 (by simpa using w)).2, trivial⟩

theorem leg_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) legSrc := leg_paid hs none

#assert_std_axioms leg_region

end PanZk.Zkvm.SolanaSquared.Book
