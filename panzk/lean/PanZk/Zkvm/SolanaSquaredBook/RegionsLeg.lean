-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Rules

/-! # The region of a leg meets its contract -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

theorem sig_bounds {l z key : DW} {n : Nat} (hl : l.Lt n) (hz : z.Lt n) (hv : key.Lt n) :
    ∀ w ∈ l.wires ++ z.wires ++ key.wires, w.id < n := by
  intro w hw
  simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hl.a
  · exact hl.b
  · exact hl.c
  · exact hl.d
  · exact hz.a
  · exact hz.b
  · exact hz.c
  · exact hz.d
  · exact hv.a
  · exact hv.b
  · exact hv.c
  · exact hv.d

theorem sig_of_call {mem : Heap} {V : Nat → Word} {l z key : DW} {a0 ret : Word}
    (h : stepContracts H Q (2#64).toNat mem a0 256#64 ((l.wires ++ z.wires ++ key.wires).map fun w => V w.id) ret) :
    SigLeft H 256 (l.v V) (z.v V) (key.v V) := h

set_option maxHeartbeats 1000000 in
theorem leg_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) legSrc := by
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
  bstep nonce h16
  bstep ok2 h17
  bstep u h18
  bfrag portM_bwp (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) h0 with pt' h19
  bstep fn h20
  refine SemBWP.step (smallM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h21⟩
  refine SemBWP.step (flowM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0) ?_
  intro f _ _ _ ⟨_, ⟨_, _⟩, h22⟩
  bfrag chainM_bwp hs _ (by dlt) (by dall) with head h23
  bfrag chainM_bwp hs _ (by dlt) (by dall) with old h24
  bfrag chainM_bwp hs _ (by dlt) (by dall) with new h25
  bfrag putM_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) with acc h26
  bfrag chainM_bwp hs _ (by dlt) (by dall) with call h27
  bfrag chainM_bwp hs _ (by dlt) (by dall) with l h28
  bstep seven h29
  bfrag chainM_bwp hs _ (by dlt) (by dall) with ev h30
  bfrag hashD_bwp hs (by dlt) (by dlt) with nm h31
  bstep signed h32
  bstep bits h33
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bfrag readD_bwp (by wlt) with key hkey
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (sig_bounds (by dlt) (by dlt) (by dlt))) ?_
  intro _ _ _ _ ⟨_, _, h34, _⟩
  refine SemBWP.step (climbM_bwp (by wlt) (by wlt) (by dlt) (by dlt)) ?_
  intro o _ _ _ ⟨_, ⟨_, _⟩, hclimb⟩
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, hsame⟩
  bstep not h35
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
  intro cl _ _ _ ⟨_, _, h36⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with claims h37
  bstep q h38
  bjump next_ next
  have op := ne_of_mask h3 h4
  have ne := ne_of_mask h17 h18
  rw [h16, h1] at ne
  have h21 := h21 rfl
  rw [h20] at h21
  simp only [List.map_cons, List.map_nil, dw0 h0, dwv, h0, h1, h16, h29] at h23 h24 h25 h27 h28 h30
  rw [h23.1] at h24 h25
  rw [h27.1] at h28 h30
  have old_ : ChainIn H Q Dg.zero [k.v V, vk.v V, m.v V, fl.v V, cm.v V, pt.v V] := ChainIn.append.2 ⟨h23.2, h24.2⟩
  have new_ : ChainIn H Q Dg.zero [k.v V, vk.v V, ⟨(m.v V).a, (m.v V).b + 1#64, (m.v V).c, (m.v V).d⟩, fl.v V, cm'.v V, pt'.v V] :=
    ChainIn.append.2 ⟨h23.2, h25.2⟩
  have hl : ChainIn H Q Dg.zero (legOf (cw.tx.v V) (k.v V) (cm'.v V) (V x.1.id) (V x.2.id) (V y.1.id) (cm.v V) (vk.v V) (cw.inst.v V) (m.v V).b (V cw.slot.id)) :=
    ChainIn.append.2 ⟨h27.2, h28.2⟩
  have el : l.v V = chain H (legOf (cw.tx.v V) (k.v V) (cm'.v V) (V x.1.id) (V x.2.id) (V y.1.id) (cm.v V) (vk.v V) (cw.inst.v V) (m.v V).b (V cw.slot.id)) :=
    h28.1
  rw [h24.1, h25.1] at h26
  rw [h32] at h34 hclimb hsame h37 h35
  rw [h35, maskOf_not_eq] at h36
  rw [maskOf_getLsbD_zero] at h34 hclimb hsame h36 h37
  rw [el] at h36
  refine next.next' (.leg (cw.cx V) (k.v V) (vk.v V) (m.v V) (fl.v V) (cm.v V) (pt.v V) (cm'.v V) (pt'.v V) (acc.v V)
    (V x.1.id) (V x.2.id) (V y.1.id) (V fn.id) (V f.1.id) (V f.2.id) ((V y.2.id).getLsbD 0) op h15 ne h19 ⟨h20, by rw [h20]; exact h21⟩ h22
    old_ new_ h26 hl h31.2 h30.2 (fun t => ?_)) ?_ ?_ ⟨?_, trivial, trivial⟩
  · have h34 := h34 (by simpa using t) rfl
    dsimp only at h34
    rw [h2, h33] at h34
    obtain ⟨ps, hn, open_⟩ := sig_of_call (l := l) (z := ⟨zero, zero, zero, zero⟩) (key := key) h34
    rw [el, dw0 h0] at open_
    obtain ⟨path, hp, up, _⟩ := hclimb (by simpa using t)
    rw [hsame (by simpa using t)] at up
    rw [← open_] at up
    exact ⟨ps, path, hn, hp, up⟩
  · simp only [CW.cx, h2, h31.1, h30.1]; rfl
  · simp only [CW.ac, Ac.after, h37, w64_zero]
    by_cases w : (V y.2.id).getLsbD 0 = true
    · simp only [w, ite_true]; rfl
    · simp only [w, Bool.false_eq_true, ite_false, (h36 (by simpa using w)).1]; rfl
  · by_cases w : (V y.2.id).getLsbD 0 = true
    · simp only [w, ite_true]; trivial
    · simp only [w, Bool.false_eq_true, ite_false]; exact ⟨(h36 (by simpa using w)).2, trivial⟩

#assert_std_axioms leg_region

end PanZk.Zkvm.SolanaSquared.Book
