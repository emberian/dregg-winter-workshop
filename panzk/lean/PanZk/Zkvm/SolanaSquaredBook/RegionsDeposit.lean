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

theorem credit_paid (hs : IsComp H Q sponge) (budget : Option Nat) :
    PaysRow H Q sponge budget creditSrc := by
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

theorem call_paid (hs : IsComp H Q sponge) (budget : Option Nat) :
    PaysRow H Q sponge budget callSrc := by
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

theorem refund_paid (hs : IsComp H Q sponge) (budget : Option Nat) :
    PaysRow H Q sponge budget refundSrc := by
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
  intro ⟨inbox, deposits, exits, acts, _⟩ _ _ _ ⟨_, ⟨_, _, _, _, _⟩, ⟨h32, h33, h34, h35⟩, back, what, _, hd, ⟨h36, h37⟩, h38, h39⟩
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

theorem bounce_paid (hs : IsComp H Q sponge) (budget : Option Nat) :
    PaysRow H Q sponge budget bounceSrc := by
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
  bstep two h20
  bstep call h21
  bstep account h22
  bstep more h23
  bstep u h24
  bstep p2 h6
  refine SemBWP.step (backM_bwp hs (cw_lt (by omega)) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0 h1) ?_
  intro ⟨inbox, deposits, exits, acts, s⟩ _ _ _ ⟨_, ⟨_, _, _, _, _⟩, ⟨h32, h33, h34, h35⟩, back, what, es, hd, ⟨h36, h37⟩, h38, h39⟩
  dsimp only at *
  bfrag chainM_bwp hs _ (by dlt) (by dall) with a h41
  bfrag chainM_bwp hs _ (by dlt) (by dall) with r h42
  bstep eleven h43
  bfrag chainM_bwp hs _ (by dlt) (by dall) with stuck h44
  bfrag hashD_bwp hs (by dlt) (by dlt) with claims h45
  bstep q h40
  bjump next_ next
  rw [h0] at h3
  simp only [List.map_cons, List.map_nil, dw0 h0, dwv, h0, h43, es] at h41 h42 h44
  rw [h41.1] at h42
  rw [h42.1] at h44
  rw [h44.1] at h45
  have kinds : V n.2.id = kCall ∨ V n.2.id = kAccount := by
    rw [h23, h22, h21, h20, h1, maskOf_or_maskOf, maskOf_getLsbD_zero] at h24
    show _ = 1#64 ∨ _ = 2#64
    simpa using h24
  refine next.next' (.bounce (cw.cx V) (k.v V) back what (V n.1.id) (V n.2.id) kinds h3 h33 h32 hd h41.2 h42.2 h44.2) ?_ ?_ ⟨⟨h45.2, trivial⟩, h37, h39⟩
  · simp only [CW.cx, h34]
  · simp only [CW.ac, h35, h36, h38, h45.1]; rfl

set_option maxHeartbeats 1000000 in
theorem arrive_paid (hs : IsComp H Q sponge) (budget : Option Nat) :
    PaysRow H Q sponge budget arriveSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold arriveProg
  (try dsimp only)
  bstep p hp
  bstep zero h0
  bstep one h1
  bstep two h2
  bstep u h3
  bfrag readD_bwp (by wlt) with k h4
  bstep p1 h5
  bstep n h6
  bstep p2 h7
  bstep was h8
  bstep there h9
  bstep l h10
  bstep ea h11
  bstep eb h12
  bstep ec h13
  bstep ed h14
  bstep b h15
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h16⟩
  bstep p3 h17
  bfrag readD_bwp (by wlt) with back h18
  bstep p4 h19
  bfrag readD_bwp (by wlt) with what h20
  bfrag hashD_bwp hs (by dlt) (by dlt) with data h21
  bfrag chainM_bwp hs _ (by dlt) (by dall) with r₀ h22
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with old h23
  bfrag chainM_bwp hs _ (by dlt) (by dall) with new h24
  bfrag putM_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) with acc h25
  bstep vault h26
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h27⟩
  refine SemBWP.step (queueM_bwp hs (cw_lt (by omega)) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) h0 h1) ?_
  intro ⟨inbox, deposits, acts⟩ _ _ _ ⟨_, ⟨_, _, _⟩, ⟨h32, h33, h34, h35⟩, h36, h37⟩
  dsimp only at *
  bstep q h38
  bjump next_ next
  rw [h0] at h3
  have h16 := h16 rfl
  have h27 := h27 rfl
  rw [h15] at h16
  rw [h26] at h27
  rw [h2, h21.1] at h36 h37
  simp only [List.map_cons, List.map_nil, dw0 h0, dwv, h0, h1, h11, h12, h13, h14, h15] at h22 h23 h24
  rw [h9, maskOf_getLsbD_zero] at h10 h23
  rw [h22.1] at h23
  rw [h23, h24.1] at h25
  refine next.next' (.arrive (cw.cx V) (k.v V) (acc.v V) (back.v V) (what.v V) (V l.id) (V n.1.id) ((V was.1.id).getLsbD 0) h3 h33 h32
    (fun t => by rw [h10, t, h0]; rfl) h16 h27 h22.2 h24.2 h25 h21.2) ?_ ?_ ⟨trivial, h37, trivial⟩
  · simp only [CW.cx, h34, h26]
  · simp only [CW.ac, h35, h36]; rfl

theorem credit_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) creditSrc := credit_paid hs none

theorem call_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) callSrc := call_paid hs none

theorem refund_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) refundSrc := refund_paid hs none

theorem bounce_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) bounceSrc := bounce_paid hs none

theorem arrive_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) arriveSrc := arrive_paid hs none

theorem tokens_paid (hs : IsComp H Q sponge) (budget : Option Nat) :
    PaysRow H Q sponge budget tokensSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold tokensProg
  (try dsimp only)
  bstep p hp
  bstep zero h0
  bstep one h1
  bstep two h2
  bstep u h3
  bfrag readD_bwp (by wlt) with k h4
  bstep p1 h5
  bfrag readD_bwp (by wlt) with back h6
  bstep p2 h7
  bfrag readD_bwp (by wlt) with mint h8
  bstep p3 h9
  bstep n h10
  bstep byte h11
  bstep low h12
  bstep five h13
  bstep u h14
  bstep top h15
  bstep u h16
  bfrag hashD_bwp hs (by dlt) (by dlt) with data h17
  refine SemBWP.step (takeM_bwp hs (cw_lt (by omega)) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) h0 h1) ?_
  intro ⟨inbox, deposits, acts⟩ _ _ _ ⟨_, ⟨_, _, _⟩, ⟨h33, h34, h35⟩, h36, h37⟩
  dsimp only at *
  bfrag chainM_bwp hs _ (by dlt) (by dall) with exits h38
  bstep q h39
  bjump next_ next
  rw [h0] at h3
  rw [h12, h11, h13] at h14
  rw [h15] at h16
  rw [h17.1] at h36 h37
  simp only [List.map_cons, List.map_nil, dwv, h0, h2] at h38
  refine next.next' (.tokens (cw.cx V) (k.v V) (back.v V) (mint.v V) (V n.1.id) (V n.2.id) h14 h16 h3 h33 h17.2) ?_ ?_ ⟨trivial, h37, h38.2⟩
  · simp only [CW.cx, h34]
  · simp only [CW.ac, h35, h36, h38.1]; rfl

theorem tokens_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) tokensSrc := tokens_paid hs none

#assert_std_axioms credit_region call_region refund_region bounce_region arrive_region tokens_paid tokens_region

end PanZk.Zkvm.SolanaSquared.Book
