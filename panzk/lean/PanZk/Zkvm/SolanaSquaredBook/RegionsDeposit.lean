-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.RulesAccount

/-! # A deposit to a Solana account or a free address, and one that is paid back, meet their contracts -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

theorem credit_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) creditSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold creditProg
  (try dsimp only)
  bstep p hp
  bstep zero h0
  bstep one h1
  bstep two h2
  bstep three h3
  bstep u h4
  bfrag readD_bwp (by wlt) with k h5
  bstep p1 h6
  bfrag readD_bwp (by wlt) with x₀ h7
  bstep p2 h8
  bfrag readD_bwp (by wlt) with m₀ h9
  bstep p3 h10
  bstep n h11
  bstep p4 h12
  bstep s h13
  bstep there h14
  bstep ea h15
  bstep eb h16
  bstep ec h17
  bstep ed h18
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with x h19
  refine SemBWP.step (muxD_bwp (by wlt) (by dlt) (by dlt)) ?_
  intro m _ _ _ ⟨_, hm, h20⟩
  have ⟨_, _, _, _⟩ := hm
  bstep no h21
  refine SemBWP.step (solM_bwp (b := false) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h1 h2 h3 (by rw [h21, h0]; rfl)) ?_
  intro _ _ _ _ ⟨_, h22⟩
  bstep b h23
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h24⟩
  bfrag chainM_bwp hs _ (by dlt) (by dall) with head h25
  bfrag chainM_bwp hs _ (by dlt) (by dall) with r₀ h26
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with old h27
  bfrag chainM_bwp hs _ (by dlt) (by dall) with new h28
  bfrag putM_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) with acc h29
  bstep vault h30
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h31⟩
  refine SemBWP.step (queueM_bwp hs (cw_lt (by omega)) (by dlt) (by wlt) (by wlt) (by wlt) h0 h1) ?_
  intro ⟨inbox, deposits, acts⟩ _ _ _ ⟨_, ⟨_, _, _⟩, ⟨h32, h33, h34, h35⟩, h36, h37⟩
  dsimp only at *
  bstep q h38
  bjump next_ next
  rw [h0] at h4
  have h24 := h24 rfl
  have h31 := h31 rfl
  rw [h23] at h24
  rw [h30] at h31
  simp only [List.map_cons, List.map_nil, dw0 h0, dwv, h0, h1, h15, h16, h17, h18, h23] at h19 h20 h25 h26 h27 h28
  rw [h14, maskOf_getLsbD_zero] at h19 h20 h27
  rw [h25.1] at h26 h28
  have old_ : ChainIn H Q Dg.zero (solRec (k.v V) (x.v V) (m.v V)) := ChainIn.append (l := [_, _]).2 ⟨h25.2, h26.2⟩
  have new_ : ChainIn H Q Dg.zero (solRec (k.v V) (x.v V) ⟨(m.v V).a, (m.v V).b + V n.1.id, (m.v V).c, (m.v V).d⟩) :=
    ChainIn.append (l := [_, _]).2 ⟨h25.2, h28.2⟩
  rw [h26.1] at h27
  rw [h27, h28.1] at h29
  refine next.next' (.credit (cw.cx V) (k.v V) (x.v V) (m.v V) (acc.v V) ((V s.1.id).getLsbD 0) (V n.1.id) h4 h33 h32
    (h22.resolve_left (by decide)) (fun t => by rw [h19, h20, t]; exact ⟨rfl, rfl⟩) h24 h31 old_ new_ h29) ?_ ?_ ⟨trivial, h37, trivial⟩
  · simp only [CW.cx, h34, h30]
  · simp only [CW.ac, h35, h36]; rfl

theorem refund_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) refundSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold refundProg
  (try dsimp only)
  bstep p hp
  bstep zero h0
  bstep one h1
  bstep two h2
  bstep u h3
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro k _ _ _ ⟨_, hk, h4⟩
  have ⟨_, _, _, _⟩ := hk
  bstep p1 h5
  refine SemBWP.step (readVk_bwp (by wlt)) ?_
  intro ⟨j, x, m, fl, cm, pt⟩ _ _ _ ⟨_, ⟨hj, _, _, _, _, _⟩, _⟩
  dsimp only at *
  have ⟨_, _, _, _⟩ := hj
  bstep p2 h6
  bstep n h7
  bstep e1 h8
  bstep e2 h9
  bstep e3 h10
  bstep e4 h11
  bstep e5 h12
  bstep e6 h13
  bstep e7 h14
  bstep ne h15
  bstep u h16
  bfrag chainM_bwp hs _ (by dlt) (by dall) with leaf h17
  bfrag putM_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) with r h18
  refine SemBWP.step (queueM_bwp hs (cw_lt (by omega)) (by dlt) (by wlt) (by wlt) (by wlt) h0 h1) ?_
  intro ⟨inbox, deposits, acts⟩ _ _ _ ⟨_, ⟨_, _, _⟩, ⟨h32, h33, h34, h35⟩, h36, h37⟩
  dsimp only at *
  bfrag hashD_bwp hs (by dlt) (by dlt) with x1 h38
  bfrag hashD_bwp hs (by dlt) (by dlt) with exits h39
  bstep q h40
  bjump next_ next
  rw [h0] at h3
  simp only [List.map_cons, List.map_nil, dw0 h0] at h17
  simp only [dwv, h0, h2] at h39
  rw [h38.1] at h39
  rw [h17.1] at h18
  have other : j.v V ≠ k.v V := by
    intro e
    simp only [DW.v, Dg.mk.injEq] at e
    rw [h15, h14, h13, h12, h11, h10, h9, h8, e.1, e.2.1, e.2.2.1, e.2.2.2] at h16
    simp only [decide_true] at h16
    exact absurd h16 (by decide)
  refine next.next' (.refund (cw.cx V) (k.v V) (j.v V) (x.v V) (m.v V) (fl.v V) (cm.v V) (pt.v V) (r.v V) (V n.1.id) h3 h33 h32
    other h17.2 h18) ?_ ?_ ⟨trivial, h37, h38.2, h39.2, trivial⟩
  · simp only [CW.cx, h34]
  · simp only [CW.ac, h35, h36, h39.1]; rfl

#assert_std_axioms credit_region refund_region

end PanZk.Zkvm.SolanaSquared.Book
