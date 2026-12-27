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
  bfrag putM_bwp hs (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) with acc h25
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

theorem bounce_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) bounceSrc := bounce_paid hs none

theorem arrive_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) arriveSrc := arrive_paid hs none

/-- Both `putM` openings in `tokensProg` are checked even on a miss. The
negated credit bit then certifies the reason for returning the tokens. -/
theorem noRoom_of_refund_guard {acc reg k e y x m fl cm pt r r' : Dg} {a n : Word}
    {known there : Bool}
    (entry : ChainIn H Q Dg.zero [l1Key a, y])
    (registry : Put H Q (slotOf (l1Key a)) (if known then chain H [l1Key a, y] else Dg.zero)
      (chain H [l1Key a, y]) reg r)
    (record : ChainIn H Q Dg.zero [k, x, m, fl, cm, pt])
    (account : Put H Q (slotOf k) (if there then chain H [k, x, m, fl, cm, pt] else Dg.zero)
      (chain H [k, x, m, fl, cm, pt]) acc r')
    (rejected : (decide (y = e) && known && there &&
      (decide (m.a = tagPlain) || decide (m.a = tagFloor)) && roomW pt a n) = false) :
    NoRoom H Q acc reg k e a n := by
  refine ⟨y, x, m, fl, cm, pt, r, r', known, there, entry, registry, record, account, ?_⟩
  rintro ⟨same, registered, present, tag, fits⟩
  have accepted : (decide (y = e) && known && there &&
      (decide (m.a = tagPlain) || decide (m.a = tagFloor)) && roomW pt a n) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨same, registered⟩, present⟩, tag⟩, fits⟩
  exact Bool.false_ne_true (rejected.symm.trans accepted)

set_option maxHeartbeats 1000000 in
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
  refine SemBWP.step (readVk_bwp (by wlt)) ?_
  intro ⟨k, x, m, fl, cm, pt⟩ _ _ _ ⟨_, ⟨_, _, hm, _, _, _⟩, _⟩
  dsimp only at *
  have ⟨_, _, _, _⟩ := hm
  bstep p1 h5
  bfrag readD_bwp (by wlt) with back h6
  bstep p2 h7
  bfrag readD_bwp (by wlt) with mint h8
  bstep p3 h9
  bstep n h10
  bstep p4 h16
  bstep sb h17
  bstep p5 h18
  bfrag readD_bwp (by wlt) with y h19
  bstep p6 h21
  bstep was h22
  bstep there h23
  bstep known h24
  refine SemBWP.step (tokenKindM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, kinds⟩
  obtain ⟨h11, h12⟩ := kinds rfl
  refine SemBWP.step (bridgeM_bwp hs (by dlt) (by wlt) (by wlt) h0) ?_
  intro ⟨e, a⟩ _ _ _ ⟨_, ⟨_, _⟩, h13, h14, h15⟩
  dsimp only at *
  bfrag chainM_bwp hs _ (by dlt) (by dall) with s h20
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with s0 h20'
  bfrag putM_bwp hs (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) with r h29
  bfrag chainM_bwp hs _ (by dlt) (by dall) with leaf h25
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with w h26
  bfrag putM_bwp hs (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) with r' h27
  refine SemBWP.step (eqDM_bwp (by dlt) (by dlt)) ?_
  intro f1 _ _ _ ⟨_, _, h28⟩
  bstep plain h30
  bstep floor h31
  bstep t1 h32
  bstep t2 h33
  bstep f3 h34
  refine SemBWP.step (roomM_bwp (by dlt) (by wlt) (by wlt)) ?_
  intro f4 _ _ _ ⟨_, _, h35⟩
  bstep g1 h36
  bstep g2 h37
  bstep g3 h38
  bstep g4 h39
  bstep no h40
  bstep u h41
  bfrag hashD_bwp hs (by dlt) (by dlt) with data h42
  refine SemBWP.step (takeM_bwp hs (cw_lt (by omega)) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) h0 h1) ?_
  intro ⟨inbox, deposits, acts⟩ _ _ _ ⟨_, ⟨_, _, _⟩, ⟨h43, h44, h45⟩, h46, h47⟩
  dsimp only at *
  bfrag chainM_bwp hs _ (by dlt) (by dall) with exits h48
  bstep q h49
  bjump next_ next
  rw [h0] at h3
  rw [h42.1] at h46 h47
  simp only [List.map_cons, List.map_nil, dwv, h0, h2] at h48
  simp only [List.map_cons, List.map_nil, dw0 h0, dwv, h0, h1, h14] at h20 h20' h25 h26 h29
  rw [h24, maskOf_getLsbD_zero, h20.1] at h20'
  rw [h20', h20.1] at h29
  rw [h23, maskOf_getLsbD_zero, h25.1] at h26
  rw [h26, h25.1] at h27
  rw [h13] at h28
  rw [h14] at h35
  rw [h40, h39, h38, h37, h36, h35, h34, h33, h32, h31, h30, h28, h24, h23, SemVmRefine.maskOf_and, SemVmRefine.maskOf_and, SemBookWP.maskOf_or_maskOf, SemVmRefine.maskOf_and,
    SemVmRefine.maskOf_and, maskOf_not_eq, maskOf_getLsbD_zero, Bool.not_eq_true'] at h41
  refine next.next' (.tokens (cw.cx V) (k.v V) (back.v V) (mint.v V) (V n.1.id) (V n.2.id) h11 h12 h3 h43 h42.2 h15
    (noRoom_of_refund_guard (known := (V was.2.id).getLsbD 0) (there := (V was.1.id).getLsbD 0)
      h20.2 h29 h25.2 h27 h41)) ?_ ?_ ⟨trivial, h47, h48.2⟩
  · simp only [CW.cx, h44]
  · simp only [CW.ac, h45, h46, h48.1]; rfl

theorem tokens_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) tokensSrc := tokens_paid hs none

set_option maxHeartbeats 1000000 in
theorem bring_paid (hs : IsComp H Q sponge) (budget : Option Nat) :
    PaysRow H Q sponge budget bringSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold bringProg
  (try dsimp only)
  bstep p hp
  bstep zero h0
  bstep one h1
  bstep u h3
  refine SemBWP.step (readVk_bwp (by wlt)) ?_
  intro ⟨k, vk, m, fl, cm, pt⟩ _ _ _ ⟨_, ⟨_, _, hm, _, _, hpt⟩, _⟩
  dsimp only at *
  have ⟨_, _, _, _⟩ := hm
  have ⟨_, _, _, _⟩ := hpt
  bstep p1 h4
  bfrag readD_bwp (by wlt) with back h5
  bstep p2 h6
  bfrag readD_bwp (by wlt) with mint h7
  bstep p3 h8
  bstep n h9
  bstep p4 h10
  bstep s h11'
  refine SemBWP.step (tokenKindM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, kinds⟩
  obtain ⟨h11, h12⟩ := kinds rfl
  refine SemBWP.step (bridgeM_bwp hs (by dlt) (by wlt) (by wlt) h0) ?_
  intro ⟨e, a⟩ _ _ _ ⟨_, ⟨_, _⟩, h13, h14, h15⟩
  dsimp only at *
  refine SemBWP.step (memberM_bwp hs (by wlt) (by dlt) (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h16⟩
  refine SemBWP.step (tagM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, _, h17, _⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h18⟩
  bstep used h19
  bstep u h20
  bfrag portM_bwp (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) h0 with pt' h21
  bfrag chainM_bwp hs _ (by dlt) (by dall) with head h22
  bfrag hashD_bwp hs (by dlt) (by dlt) with old h23
  bfrag hashD_bwp hs (by dlt) (by dlt) with new h24
  bfrag putM_bwp hs (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) with acc h25
  bfrag hashD_bwp hs (by dlt) (by dlt) with data h42
  refine SemBWP.step (takeM_bwp hs (cw_lt (by omega)) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) h0 h1) ?_
  intro ⟨inbox, deposits, acts⟩ _ _ _ ⟨_, ⟨_, _, _⟩, ⟨h43, h44, h45⟩, h46, h47⟩
  dsimp only at *
  bstep q h49
  bjump next_ next
  rw [h0] at h3
  rw [h42.1] at h46 h47
  have h16 := h16 rfl
  simp only [dwv, h0, h1, h13, h14] at h16
  rw [h0, h14] at h21
  simp only [List.map_cons, List.map_nil, dw0 h0] at h22
  rw [h22.1] at h23 h24
  have old_ : ChainIn H Q Dg.zero [k.v V, vk.v V, m.v V, fl.v V, cm.v V, pt.v V] := ChainIn.append (l := [_, _, _, _, _]).2 ⟨h22.2, h23.2, trivial⟩
  have new_ : ChainIn H Q Dg.zero [k.v V, vk.v V, m.v V, fl.v V, cm.v V, pt'.v V] := ChainIn.append (l := [_, _, _, _, _]).2 ⟨h22.2, h24.2, trivial⟩
  rw [h23.1, h24.1] at h25
  refine next.next' (.bring (cw.cx V) (k.v V) (vk.v V) (m.v V) (fl.v V) (cm.v V) (pt.v V) (pt'.v V) (acc.v V) (back.v V) (mint.v V) (V n.1.id) (V n.2.id) h11 h12 h3 h43 h17
    (h18 rfl) (ne_of_mask h19 h20) h21 h15 h16 old_ new_ h25 h42.2) ?_ ?_ ⟨trivial, h47, trivial⟩
  · simp only [CW.cx, h44]
  · simp only [CW.ac, h45, h46]; rfl

theorem bring_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) bringSrc := bring_paid hs none

theorem send_paid (hs : IsComp H Q sponge) (budget : Option Nat) :
    PaysRow H Q sponge budget sendSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold sendProg
  (try dsimp only)
  bstep p hp
  bstep zero h0
  bstep two h2
  bstep ok h3
  bstep u h4
  bfrag readD_bwp (by wlt) with to h5
  bstep p1 h6
  bfrag readD_bwp (by wlt) with rest h7
  bstep p2 h8
  bfrag readD_bwp (by wlt) with mint h9
  bstep p3 h10
  bstep n h16
  bstep p4 h17
  bstep s h18
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h19⟩
  refine SemBWP.step (tokenKindM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, kinds⟩
  obtain ⟨h11, h12⟩ := kinds rfl
  refine SemBWP.step (bridgeM_bwp hs (by dlt) (by wlt) (by wlt) h0) ?_
  intro ⟨e, a⟩ _ _ _ ⟨_, ⟨_, _⟩, h13, h14, h15⟩
  dsimp only at *
  bstep one' h1'
  refine SemBWP.step (memberM_bwp hs (by wlt) (by dlt) (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h20⟩
  refine SemBWP.step (flowM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0) ?_
  intro f _ _ _ ⟨_, ⟨_, _⟩, h21⟩
  bstep eight h22
  bfrag hashD_bwp hs (by dlt) (by dlt) with o1 h23
  bfrag hashD_bwp hs (by dlt) (by dlt) with o2 h24
  bfrag hashD_bwp hs (by dlt) (by dlt) with o3 h25
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h26⟩
  bstep twenty h27
  bfrag chainM_bwp hs _ (by dlt) (by dall) with ev h28
  bfrag chainM_bwp hs _ (by dlt) (by dall) with exits h29
  bstep q h30
  bjump next_ next
  have h20 := h20 rfl
  simp only [dwv, h0, h1', h13, h14] at h20
  rw [h14] at h21
  simp only [List.map_cons, List.map_nil, dwv, h27, h14] at h28
  simp only [List.map_cons, List.map_nil, dwv, h0, h2] at h29
  simp only [dwv, h0, h22] at h23
  rw [h23.1] at h24
  rw [h24.1] at h25
  refine next.next' (.send (cw.cx V) ⟨to.v V, V n.1.id, V n.2.id, mint.v V⟩ (rest.v V) (V f.1.id) (V f.2.id) (ne_of_mask h3 h4) (h19 rfl) h11 h12 h21 h15 h20
    ⟨h23.2, h24.2, h25.2⟩ ((h26 rfl).trans h25.1) h28.2) ?_ ?_ ⟨trivial, trivial, h29.2⟩
  · simp only [CW.cx, h28.1]
  · simp only [CW.ac, Ac.after, w64_zero, h29.1]; rfl

theorem send_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) sendSrc := send_paid hs none

#assert_std_axioms bring_region send_region credit_region call_region bounce_region arrive_region noRoom_of_refund_guard tokens_paid tokens_region

end PanZk.Zkvm.SolanaSquared.Book
