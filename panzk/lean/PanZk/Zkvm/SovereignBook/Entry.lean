-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBook.Steps

/-! # The episode's region, and the entry -/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false
set_option maxRecDepth 4096

variable {H : Comp} {Q : Asked} {book : SemBook} {sponge : SpongeRel}

/-- Read a block at some cells after a pointer. -/
macro "cellAt" o:ident h:ident : tactic => `(tactic| (
  refine (atM_bwp (by widx) _).step ?_
  intro $o _ _ _ ⟨_, ⟨_, _, _, _⟩, $h⟩
  (try dsimp only)
  replace $h := $h rfl))

theorem recK_add (mem : Heap) (p : Word) (k : Nat) : recAt mem (p + BitVec.ofNat 64 k) = recK mem p k := rfl

set_option maxHeartbeats 16000000 in
theorem crank_region (hs : IsComp H Q sponge) (K : BookContracts book) (h9 : K 9 = beaconC H Q) (h10 : K 10 = lettersC H Q) (h11 : K 11 = rulesC H Q)
    (h : K 5 = fun mem _ _ cs _ => crankC H Q mem (dgAt cs 0)) : RegionSatisfiesContract book sponge K crankSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h]
  have c_t := carried4 hvc 0 (by decide)
  clear hvc hcs
  unfold crankProg
  dsimp only
  mstep zero h0
  mstep one h1
  mstep two h2
  cell at_ hat
  cell t1 ht1
  cell t4 ht4
  cell t5 ht5
  cell o0 ho0
  cell o1 ho1
  cell o2 ho2
  cell o3 ho3
  cell o4 ho4
  cell o6 ho6
  cell o7 ho7
  cell o8 ho8
  cell o9 ho9
  cell c0 hc0
  cell c1 hc1
  cell c2 hc2
  cell arg harg
  cell arg' harg'
  amount l₁
  same s₄
  same s₅
  same s₉
  chained hs with c hc
  same s₆
  mstep first hfirst
  mstep u early
  mstep last hlast
  mstep u late
  mstep named hnamed
  mstep u some_
  mstep s hs_
  mstep kb hkb
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro _ _ _ _ ⟨_, _, hbeacon, _⟩
  cell draw hdraw
  cell me hme
  bfrag tagM_bwp _ (by widx) (by widx) with ts hts
  chained hs with seed hseed
  bfrag tagM_bwp _ (by widx) (by widx) with tr htr
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro rt _ _ _ ⟨_, _, hrt⟩
  replace hrt := hrt rfl
  mstep woke hwoke
  bfrag readD_bwp (by widx) with m0 hm0
  same a₁
  cellAt b1 hb1
  same a₂
  cellAt b2 hb2
  same a₃
  cellAt b3 hb3
  refine (muxD_bwp (by widx) (by exact ⟨by widx, by widx, by widx, by widx⟩) (by dlt)).step ?_
  intro w _ _ _ ⟨_, _, hw⟩
  same a₄
  cellAt b4 hb4
  same a₅
  mstep kl hkl
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro sl _ _ _ ⟨_, _, hletters, _⟩
  mstep sw hsw
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  bfrag tagM_bwp _ (by widx) (by widx) with tl htl
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro lk _ _ _ ⟨_, ⟨_, _, _, _⟩, hlk⟩
  mstep low hlow
  mstep luck hluck
  mstep kr hkr
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).weaken ?_
  intro _ _ _ _ ⟨_, _, hrules, _⟩
  mstep fin hfin
  bfrag readD_bwp (by widx) with fm hfm
  cellAt fs hfs
  cellAt fd hfd
  cellAt fw hfw
  cellAt fx hfx
  mstep paid hpaid
  mstep left hleft
  mstep e he
  amount l₂
  cell n0 hn0
  same t₀
  mstep new hnew
  mstep dues hdues
  cell n1 hn1
  same t₁
  cell n2 hn2
  same t₂
  cell n4 hn4
  same t₄
  cell n6 hn6
  same t₆
  cell n7 hn7
  same t₇
  cell n8 hn8
  same t₈
  mstep gain hgain
  mstep u gained
  kept hkeep
  refine .pure fun _ _ _ => ?_
  have zz := zD_v h0
  rw [zz] at s₄ s₅ s₉ hc hseed hrt hw t₆
  rw [hfirst, h2] at early
  rw [hlast] at late
  rw [he, h1] at l₂
  rw [hnamed, maskOf_getLsbD_zero, decide_eq_true_eq] at some_
  -- The draw.
  obtain ⟨rs, xs, len, q₁, e₁, q₂, e₂, op⟩ := called h9 hkb (by decide) (hbeacon rfl rfl) 0 (show w64 0 = V zero.id by rw [h0]; rfl)
  change ChainIn H Q ((zD zero).v V) _ at q₁
  change chainFrom H ((zD zero).v V) _ = _ at e₁
  change ChainIn H Q ((zD zero).v V) _ at q₂
  change chainFrom H ((zD zero).v V) _ = _ at e₂
  change OpensFrom H Q _ (V s.id).toNat 0 rs xs at op
  rw [zz] at q₁ e₁ q₂ e₂
  rw [hs_, h1] at op
  have ne : rs ≠ [] := by
    intro e; rw [e] at len
    exact some_ (BitVec.eq_of_toNat_eq len.symm)
  -- The letters.
  have rt_ : rt.v V = H Dg.zero reflexTag := by rw [hrt.1, htr, h0]; rfl
  obtain ⟨ls, lenL, qL, eL, runL⟩ := called h10 hkl (by decide) (hletters rfl rfl) rt_
  change ChainIn H Q ((zD zero).v V) _ at qL
  change chainFrom H ((zD zero).v V) _ = _ at eL
  change Letters H Q (aroundM mem) (oldD mem 3) (seed.v V) (recAt mem (V sl.id)) (stAt mem (V sl.id)) ls (V zero.id) (recAt mem (V arg'.a.id)) (stAt mem (V arg'.a.id)) at runL
  rw [zz] at qL eL
  have wmask := hwoke
  rw [ite_mask hwoke] at hw hfin
  have start : recAt mem (V arg'.a.id) = oldD mem 4 ∧ stAt mem (V arg'.a.id) =
      ⟨⟨(o0.v V).c, (c0.v V).d, (c1.v V).a, 0#64⟩, o7.v V, if (c0.v V).b ≠ 0#64 then Dg.zero else o2.v V, o8.v V⟩ := by
    refine ⟨hm0.symm.trans (a₁.trans ho4), ?_⟩
    unfold stAt
    rw [← hb1, ← hb2, ← hb3, ← hb4, a₂, a₃, a₄, a₅, hw]
    simp only [DW.v, h0]
    rfl
  rw [start.1, start.2, h0] at runL
  have seed_ : seed.v V = chain H (seedCells mem (dgAt cs 0)) := by
    rw [hseed.1]
    unfold seedCells oldD
    rw [← ho0, ← hme, ← ho3, ← ho4, ← ho6, ← hdraw, ← c_t, hts]
    rfl
  rw [seed_] at runL
  have nl : V arg.b.id = w64 ls.length := by rw [lenL]; exact (w64_of_toNat _).symm
  unfold crankC cutCells
  unfold oldD at runL ⊢
  unfold newD termD
  rw [← ho3, ← ho4] at runL
  rw [← hat, ← ht1, ← ht4, ← ht5, ← ho0, ← ho1, ← ho2, ← ho3, ← ho4, ← ho6, ← ho7, ← ho8, ← ho9, ← hc0, ← hc1, ← hc2, ← hn0, ← hn1, ← hn2, ← hn4, ← hn6, ← hn7, ← hn8]
  dsimp only
  have qt := hrt.2
  rw [show tr.v V = reflexTag by rw [htr, h0]; rfl] at qt
  refine ⟨qt, l₁, s₄, s₅, s₉, hc.2, hc.1.symm.trans s₆, early, late, ⟨rs, xs, ne, q₁, e₁, q₂, e₂, op⟩, ?_, l₂, t₆, by rw [show (at_.v V).d = V at_.d.id from rfl, gained, hgain, h0]; rfl, hkeep⟩
  refine ⟨ls, recAt mem (V sl.id), recAt mem (V fin.id), stAt mem (V sl.id), stAt mem (V fin.id), V arg.b.id, nl, qL, eL.trans hc2.symm, runL, fun k => ?_, fun k => ?_, t₄.trans hfm, t₇.trans hfd, t₂.trans hfw,
    t₈.trans hfx, ?_, ?_⟩
  · have g : (true && (V woke.id).getLsbD 0) = true := by rw [mask_on hwoke]; simp only [Bool.true_and, decide_eq_true_eq]; exact k
    obtain ⟨us, _, ir, p₁, f₁, p₂, f₂, run⟩ := called h11 hkr (by decide) (hrules g rfl) false h0
    change ChainIn H Q (rt.v V) _ at p₁
    change chainFrom H (rt.v V) _ = _ at f₁
    change ChainIn H Q ((zD zero).v V) _ at p₂
    change chainFrom H ((zD zero).v V) _ = recAt mem (V sl.id) at f₂
    change RulesRun H Q (aroundM mem) ⟨false, V zero.id, V luck.id⟩ (recAt mem (V zero.id)) (recK mem (V zero.id) 2) (Amounts H Q false (recK mem (V zero.id) 4)) (stAt mem (V sl.id)) (stAt mem (V sw.id))
      (recAt mem (V sw.id)) us (V zero.id) ((zD zero).v V) at run
    rw [rt_] at p₁ f₁
    rw [zz] at p₂ f₂
    have luck_ : V luck.id = luckW H (chain H (seedCells mem (dgAt cs 0))) (V arg.b.id) := by
      rw [hluck, hlow]
      unfold luckW
      rw [show V lk.a.id = (lk.v V).a from rfl, (hlk g).1, htl, h0, seed_]
      rfl
    have fin_ : V fin.id = V sw.id := by rw [hfin]; exact ite_eq_left k
    rw [zz, luck_, ← fin_] at run
    rw [show V zero.id = 0#64 from h0] at run
    exact ⟨_, _, _, us, ir, p₁, f₁.trans ho3.symm, p₂, f₂, run⟩
  · have fin_ : V fin.id = V sl.id := by rw [hfin]; exact ite_eq_right (not_not_intro k)
    rw [fin_]; exact ⟨rfl, rfl⟩
  · rw [t₀]
    have : (stAt mem (V fin.id)).s = fs.v V := hfs.symm
    rw [this]
    simp only [DW.v, hleft, hpaid, he, h1]
  · rw [t₁]
    have : (stAt mem (V fin.id)).s = fs.v V := hfs.symm
    rw [this]
    simp only [DW.v, hdues, hnew]

set_option maxHeartbeats 16000000 in
theorem entry_region (hs : IsComp H Q sponge) (K : BookContracts book) (hK : ∀ i, 2 ≤ i → i ≤ 8 → K i = fun mem _ _ cs _ => moveC H Q mem (dgAt cs 0) i) (h : K 0 = entryC H Q) :
    RegionSatisfiesContract book sponge K entrySrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h]
  have c_p := carried4 hvc 0 (by decide)
  have c_t := carried4 hvc 4 (by decide)
  clear hvc hcs
  unfold entryProg
  dsimp only [W.fromConsPtr, W.fromHashPtr]
  mstep zero h0
  cell t0 ht0
  cell t1 ht1
  cell t2 ht2
  cell t3 ht3
  cell t4 ht4
  cell t5 ht5
  cell t6 ht6
  bfrag tagM_bwp _ (by widx) (by widx) with tt htt
  chained hs with td htd
  same st
  bfrag tagM_bwp _ (by widx) (by widx) with ta hta
  cell o0 ho0
  cell o1 ho1
  cell o2 ho2
  cell o3 ho3
  cell o4 ho4
  cell o5 ho5
  cell o6 ho6
  cell o7 ho7
  cell o8 ho8
  cell o9 ho9
  chained hs with od hod
  same so
  cell n0 hn0
  cell n1 hn1
  cell n2 hn2
  cell n3 hn3
  cell n4 hn4
  cell n5 hn5
  cell n6 hn6
  cell n7 hn7
  cell n8 hn8
  cell n9 hn9
  chained hs with nd hnd
  cell at_ hat
  mstep least hleast
  mstep most hmost
  mstep u ge
  mstep u le_
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro _ _ _ _ ⟨_, _, hcall, _⟩
  cell tx htx
  cell me hme
  cell inst hinst
  bfrag allocD_bwp (by dlt) with post hpost
  bstep l16 c16
  bstep l15 c15
  bstep l14 c14
  bstep l13 c13
  bstep l12 c12
  bstep l11 c11
  bstep l10 c10
  bstep l9 c9
  bstep l8 c8
  bstep l7 c7
  bstep l6 c6
  bstep l5 c5
  bstep l4 c4
  bstep l3 c3
  bstep l2 c2
  bstep l1 c1
  bstep l0 c0
  bstep ret cr
  refine .pure fun _ _ _ => ?_
  have zz := zD_v h0
  rw [zz] at htd hod hnd
  rw [hleast] at ge
  rw [hmost] at le_
  have mv := hcall rfl rfl
  dsimp only at mv
  rw [hK _ ge le_] at mv
  change moveC H Q mem (DW.v V (dwAt 6)) (V at_.c.id).toNat at mv
  have eT : termCells mem = [tt.v V, t0.v V, t1.v V, t2.v V, t3.v V, t4.v V, t5.v V, t6.v V] := by
    rw [htt, h0, ht0, ht1, ht2, ht3, ht4, ht5, ht6]; rfl
  have eO : oldCells mem = [ta.v V, o0.v V, o1.v V, o2.v V, o3.v V, o4.v V, o5.v V, o6.v V, o7.v V, o8.v V, o9.v V] := by
    rw [hta, h0, ho0, ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9]; rfl
  have eN : newCells mem = [ta.v V, n0.v V, n1.v V, n2.v V, n3.v V, n4.v V, n5.v V, n6.v V, n7.v V, n8.v V, n9.v V] := by
    rw [hta, h0, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9]; rfl
  unfold entryC
  rw [← c_p, ← c_t, eT, eO, eN]
  refine ⟨htd.2, htd.1.symm.trans st, hod.2, hod.1.symm.trans so, hnd.2, by rw [← hat]; exact mv, ?_, ?_⟩
  · rw [cr]; exact hpost.trans hnd.1
  · rw [cr]
    unfold legWords
    rw [← hat, ← htx, ← hme, ← hinst]
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, h0]
    rfl

#assert_std_axioms crank_region entry_region

end PanZk.Zkvm.SolanaSquared.Sovereign.Book
