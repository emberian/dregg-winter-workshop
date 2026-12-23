-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.RulesAccount

/-! # An entry for a Solana account or a free address, one that is given back, and a call run or given back, meet their contracts -/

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
  refine SemBWP.step (creditM_bwp hs (cw_lt (by omega)) (by wlt) (by wlt) (by wlt) h0 h1) ?_
  intro ⟨k, n, acc, vault⟩ _ _ _ ⟨_, ⟨_, _, _, _⟩, x, m, there, idle, kind, fresh, total, ev, held, old, new, put⟩
  dsimp only at *
  bstep p5 h2
  bfrag readD_bwp (by wlt) with data h3
  refine SemBWP.step (queueM_bwp hs (cw_lt (by omega)) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) h0 h1) ?_
  intro ⟨inbox, deposits, acts⟩ _ _ _ ⟨_, ⟨_, _, _⟩, ⟨h32, h33, h34, h35⟩, h36, h37⟩
  dsimp only at *
  bstep q h38
  bjump next_ next
  rw [h0] at h36 h37
  refine next.next' (.credit (cw.cx V) (k.v V) x m (acc.v V) (data.v V) there (V n.id) idle h33 h32 kind fresh total held old new put)
    ?_ ?_ ⟨trivial, h37, trivial⟩
  · simp only [CW.cx, h34, ev]
  · simp only [CW.ac, h35, h36]; rfl

theorem call_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) callSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold callProg
  (try dsimp only)
  bstep p hp
  bstep zero h0
  bstep one h1
  refine SemBWP.step (creditM_bwp hs (cw_lt (by omega)) (by wlt) (by wlt) (by wlt) h0 h1) ?_
  intro ⟨k, n, acc, vault⟩ _ _ _ ⟨_, ⟨_, _, _, _⟩, x, m, there, idle, kind, fresh, total, ev, held, old, new, put⟩
  dsimp only at *
  bstep p5 h2
  bfrag readD_bwp (by wlt) with back h3
  bstep p6 h4
  bfrag readD_bwp (by wlt) with s h5
  bfrag hashD_bwp hs (by dlt) (by dlt) with data h6
  refine SemBWP.step (queueM_bwp hs (cw_lt (by omega)) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) h0 h1) ?_
  intro ⟨inbox, deposits, acts⟩ _ _ _ ⟨_, ⟨_, _, _⟩, ⟨h32, h33, h34, h35⟩, h36, h37⟩
  dsimp only at *
  bstep p7 h7
  bfrag readD_bwp (by wlt) with tx h8
  bstep p8 h9
  bfrag readD_bwp (by wlt) with pay h10
  bfrag hashD_bwp hs (by dlt) (by dlt) with salt h11
  bfrag hashD_bwp hs (by dlt) (by dlt) with nm h12
  bstep ten h13
  bfrag chainM_bwp hs _ (by dlt) (by dall) with evd h14
  bstep two h15
  bstep q h38
  bjump next_ next
  rw [h1, h6.1] at h36 h37
  rw [dw0 h0] at h12
  rw [h11.1] at h12
  simp only [List.map_cons, List.map_nil, dw0 h0, dwv, h0, h13] at h14
  refine next.next' (.call (cw.cx V) (k.v V) x m (acc.v V) (back.v V) (s.v V) (tx.v V) (pay.v V) there (V n.id) idle h33 h32 kind fresh total held
    old new put h6.2 h11.2 ⟨h12.2, trivial⟩ h14.2) ?_ ?_ ⟨trivial, h37, trivial⟩
  · simp only [CW.cx, h34, ev, h0, h1, h15, h12.1, h14.1]; rfl
  · simp only [CW.ac, h35, h36]; rfl

theorem refund_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) refundSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold refundProg
  (try dsimp only)
  bstep p hp
  bstep zero h0
  bstep one h1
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
  bstep p3 h19
  refine SemBWP.step (backM_bwp hs (cw_lt (by omega)) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0 h1) ?_
  intro ⟨inbox, deposits, exits, acts⟩ _ _ _ ⟨_, ⟨_, _, _, _⟩, ⟨h32, h33, h34, h35⟩, back, what, hd, ⟨h36, h37⟩, h38, h39⟩
  dsimp only at *
  bstep q h40
  bjump next_ next
  rw [h0] at h3 h36 h37
  simp only [List.map_cons, List.map_nil, dw0 h0] at h17
  rw [h17.1] at h18
  have other : j.v V ≠ k.v V := by
    intro e
    simp only [DW.v, Dg.mk.injEq] at e
    rw [h15, h14, h13, h12, h11, h10, h9, h8, e.1, e.2.1, e.2.2.1, e.2.2.2] at h16
    simp only [decide_true] at h16
    exact absurd h16 (by decide)
  refine next.next' (.refund (cw.cx V) (k.v V) (j.v V) (x.v V) (m.v V) (fl.v V) (cm.v V) (pt.v V) (r.v V) back what (V n.1.id) h3 h33 h32
    other h17.2 h18 hd) ?_ ?_ ⟨trivial, h37, h39⟩
  · simp only [CW.cx, h34]
  · simp only [CW.ac, h35, h36, h38]; rfl

theorem bounce_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) bounceSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold bounceProg
  (try dsimp only)
  bstep p hp
  bstep zero h0
  bstep one h1
  bstep u h3
  bfrag readD_bwp (by wlt) with k h4
  bstep p1 h5
  bstep n h7
  bstep p2 h6
  refine SemBWP.step (backM_bwp hs (cw_lt (by omega)) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0 h1) ?_
  intro ⟨inbox, deposits, exits, acts⟩ _ _ _ ⟨_, ⟨_, _, _, _⟩, ⟨h32, h33, h34, h35⟩, back, what, hd, ⟨h36, h37⟩, h38, h39⟩
  dsimp only at *
  bstep q h40
  bjump next_ next
  rw [h0] at h3
  rw [h1] at h36 h37
  refine next.next' (.bounce (cw.cx V) (k.v V) back what (V n.1.id) h3 h33 h32 hd) ?_ ?_ ⟨trivial, h37, h39⟩
  · simp only [CW.cx, h34]
  · simp only [CW.ac, h35, h36, h38]; rfl

#assert_std_axioms credit_region call_region refund_region bounce_region

end PanZk.Zkvm.SolanaSquared.Book
