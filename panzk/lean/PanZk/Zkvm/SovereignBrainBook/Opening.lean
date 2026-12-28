-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBrainBook.Contracts
import PanZk.Zkvm.SovereignBook.Steps

/-! # Open the cut and verify the exact prompt and seed on the child call -/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold (nameWords childM fourM wordM)
open PanZk.Zkvm.SolanaSquared.Fold (childM_bwp fourM_bwp wordM_bwp)
open PanZk.Zkvm.SolanaSquared.Closing (Checked outOf meets_of_bwp)
open PanZk.Zkvm.ProofFission.Book (mulW wp_mulW low high)
open PanZk.Zkvm.TransparentMachine (has_of)
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.SolanaSquared.Sovereign.Book

set_option autoImplicit false
set_option maxRecDepth 4096

section MoveBwp

variable {H : Comp} {Q : Asked} {sponge : SpongeRel} {mem : Heap} {V : Nat → Word} {es₁ : ESt}

set_option maxHeartbeats 12000000 in
theorem brainCrankPreM_bwp (hs : IsComp H Q sponge) {n : Nat} {es : ESt}
    {terms : DW} {zero one two : W .u64} (ht : terms.Lt n) (hz : zero.id < n) (ho : one.id < n) (h2 : two.id < n)
    (h0 : V zero.id = 0#64) (h1 : V one.id = 1#64) (htwo : V two.id = 2#64) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨6⟩ true n es (brainCrankPreM terms zero one two)
      (fun res m _ => n ≤ m ∧ res.1.Lt m ∧ res.2.1.Lt m ∧ res.2.2.1.Lt m ∧ res.2.2.2.1.Lt m ∧ res.2.2.2.2.1.Lt m ∧ res.2.2.2.2.2.Lt m ∧
        res.1.v V = chain H (seedCells mem (terms.v V)) ∧
        res.2.1.v V = cellD mem cBrainDesc ∧
        res.2.2.1.v V = cellD mem cBrainPtr ∧
        res.2.2.2.1.v V = H (cellD mem (cX 2)) (cellD mem cDraw) ∧
        res.2.2.2.2.1.v V = cellD mem cObsSender ∧
        res.2.2.2.2.2.v V = cellD mem cObsWords ∧
        CrankOpens H Q mem (terms.v V)) := by
  unfold brainCrankPreM; dsimp only
  cell at_ hat; cell t1 ht1; cell o0 ho0; cell o3 ho3; cell o4 ho4; cell o6 ho6
  cell c0 hc0; cell c1 hc1; cell c2 hc2; cell c3 hc3; cell arg harg
  amount lAt; chained hs with c hc; same sc
  mstep first hfirst; mstep u hEarly; mstep last hlast; mstep u hLate
  mstep named hnamed; mstep u hSome; mstep s hs_; mstep kb hkb
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro _ _ _ _ ⟨_, _, hbeacon, _⟩
  cell draw hdraw; cell me hme
  bfrag tagM_bwp _ (by widx) (by widx) with ts hts
  chained hs with seed hseed
  cell brainDesc hbd
  refine (eqDM_bwp (by dlt) (by exact ⟨by widx, by widx, by widx, by widx⟩)).step ?_
  intro bdz _ _ _ ⟨_, _, hbdz⟩
  mstep bdnz hbdnz; mstep u hbdreq
  bfrag tagM_bwp _ (by widx) (by widx) with tvk htvk
  chained hs with mindDg hmindDg; same smind
  cell bp hbp; mstep u hmlenLe
  bone (wp_isZeroW (by widx)) with mLen0 hmLen0
  mstep mLen1 hmLen1
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  mstep u hm00
  refine (SemBWP.of_semWP (wp_requireEqW (by widx) (by widx))).weaken ?_; intro _ _ _ _ ⟨_, _, hm01⟩
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by widx) (by widx))).weaken ?_; intro _ _ _ _ ⟨_, _, hm11⟩
  bfrag hashD_bwp hs (by exact ⟨by widx, by widx, by widx, by widx⟩) (by exact ⟨by widx, by widx, by widx, by widx⟩) with mh1 hmh1
  bfrag hashD_bwp hs (by dlt) (by exact ⟨by widx, by widx, by widx, by widx⟩) with mh2 hmh2
  refine (muxD_bwp (by widx) (by dlt) (by dlt)).step ?_; intro mh12 _ _ _ ⟨_, _, hmh12⟩
  refine (muxD_bwp (by widx) (by exact ⟨by widx, by widx, by widx, by widx⟩) (by dlt)).step ?_; intro mh _ _ _ ⟨_, _, hmh⟩
  same smh
  mstep kl hkl
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro _ _ _ _ ⟨_, _, hletters, _⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with obsRoot hobsRoot
  cell obsSender hobsS; cell obsWords hobsW; mstep u hobsCnt
  refine .pure fun _ _ _ => ?_
  have zz := zD_vB h0
  rw [zz] at hc hseed hmindDg hmh1 hmh
  obtain ⟨obsEq, obsQ⟩ := hobsRoot
  obtain ⟨rs, xs, rlen, q1, e1, q2, e2, op⟩ := callKnownF (r := rBeacon) (by decide) hkb (hbeacon rfl) 0 (by show w64 0 = V zero.id; rw [h0]; rfl)
  change rs.length = (V arg.d.id).toNat at rlen
  change ChainIn H Q ((zD zero).v V) rs at q1
  change chainFrom H ((zD zero).v V) rs = _ at e1
  change ChainIn H Q ((zD zero).v V) xs at q2
  change chainFrom H ((zD zero).v V) xs = _ at e2
  change OpensFrom H Q _ (V s.id).toNat 0 rs xs at op
  rw [zz] at q1 e1 q2 e2
  rw [hnamed, maskOf_getLsbD_zero, decide_eq_true_eq] at hSome
  have rne : rs ≠ [] := fun e => hSome (BitVec.eq_of_toNat_eq (by rw [← rlen, e]; rfl))
  have seedEq : seed.v V = chain H (seedCells mem (terms.v V)) ∧ ChainIn H Q Dg.zero (seedCells mem (terms.v V)) := by
    have hsc : seedCells mem (terms.v V) = [ts.v V, me.v V, terms.v V, o3.v V, o4.v V, o6.v V, draw.v V] := by
      unfold seedCells oldD; rw [← ho0, ← hme, ← ho3, ← ho4, ← ho6, ← hdraw, hts]; rfl
    rw [hsc]; exact ⟨hseed.1, hseed.2⟩
  have hbdNe : cellD mem cBrainDesc ≠ Dg.zero := fun e => by
    rw [hbdnz, BitVec.getLsbD_not, hbdz, hbd, zz, e] at hbdreq
    simp at hbdreq
  have htvkEq : tvk.v V = tagD 2 0 0 := by rw [htvk, h0]; rfl
  rw [htvkEq, hbd] at hmindDg
  obtain ⟨ls, llen, eachL, qL, eL, firstL⟩ := callKnownF (r := rLetters) (by decide) hkl (hletters rfl)
  change ls.length = (V arg.b.id).toNat at llen
  change ChainIn H Q ((zD zero).v V) _ at qL
  change chainFrom H ((zD zero).v V) _ = _ at eL
  -- Expose the carried words without elaborating a fresh, dependent match on ls.
  simp only [List.cons_append, List.map_cons, List.getD_cons_zero, List.getD_cons_succ] at firstL
  rw [zz] at qL eL
  have count : V arg.b.id = w64 ls.length := by rw [llen, w64_of_toNat]
  have hlenW : (cellD mem cObsWords).a = w64 ls.length :=
    (congrArg Dg.a hobsW.symm).trans (hobsCnt.trans count)
  have hfirstL := firstL h0
  rw [count] at hfirstL
  obtain ⟨emh1, qmh1⟩ := hmh1
  obtain ⟨emh2, qmh2⟩ := hmh2
  have hb0 : DW.v V ⟨bp.b, zero, zero, zero⟩ = wordB (cellD mem cBrainPtr).b := by
    simp only [DW.v, h0, ← hbp]; rfl
  have hb1 : DW.v V ⟨bp.c, zero, zero, zero⟩ = wordB (cellD mem cBrainPtr).c := by
    simp only [DW.v, h0, ← hbp]; rfl
  rw [hb0] at emh1 qmh1; rw [hb1, emh1] at emh2 qmh2
  have hm0Bit : (V mLen0.id).getLsbD 0 = decide ((cellD mem cBrainPtr).d = 0#64) := by
    rw [hmLen0, maskOf_getLsbD_zero, ← hbp]; rfl
  have hm1Bit : (V mLen1.id).getLsbD 0 = decide ((cellD mem cBrainPtr).d = 1#64) := by
    rw [hmLen1, h1, maskOf_getLsbD_zero, ← hbp]; rfl
  refine ⟨by omega, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt,
    seedEq.1, hbd, hbp, by rw [obsEq, hc2, hdraw], hobsS, hobsW, ?_⟩
  refine
    { slot := by rw [← hat]; exact lAt
      cutIn := by rw [← hc0, ← hc1, ← hc2, ← hc3]; exact hc.2
      cut := by unfold oldD; rw [← hc0, ← hc1, ← hc2, ← hc3, ← ho6]; exact hc.1.symm.trans sc
      early := by rw [← hc0, ← hat]; rw [hfirst, htwo] at hEarly; exact hEarly
      late := by unfold termD; rw [← hc0, ← hat, ← ht1]; rw [hlast] at hLate; exact hLate
      draw := ⟨rs, xs, rne, q1, e1, q2, e2, by rw [← hc0]; rw [hs_, h1] at op; exact op⟩
      seedIn := seedEq.2
      brain := hbdNe
      mindIn := hmindDg.2
      mind := by unfold oldD; rw [← ho3, ← smind]; exact hmindDg.1.symm
      short := by rw [← hbp]; rw [htwo] at hmlenLe; exact hmlenLe
      letters := ⟨ls, eachL, qL, eL, hlenW, hfirstL⟩
      obsIn := by rw [← hc2, ← hdraw]; exact obsQ
      mem0 := ?_
      mem1 := ?_
      mem2 := ?_ }
  · intro hz0
    have t : (true && (V mLen0.id).getLsbD 0) = true := by rw [hm0Bit, hz0]; rfl
    refine ⟨by rw [← hbp]; exact (hm00 t).trans h0, by rw [← hbp]; exact (hm01 t).trans h0, ?_⟩
    unfold oldD
    rw [← ho4, ← smh, hmh, hm0Bit, hz0]; rfl
  · intro hz1
    have t : (true && (V mLen1.id).getLsbD 0) = true := by rw [hm1Bit, hz1]; rfl
    have n0 : (cellD mem cBrainPtr).d ≠ 0#64 := by rw [hz1]; decide
    refine ⟨by rw [← hbp]; exact (hm11 t).trans h0, qmh1, ?_⟩
    unfold oldD
    rw [← ho4, ← smh, hmh, hm0Bit, decide_eq_false n0, hmh12, hm1Bit, hz1]
    simp only [Bool.false_eq_true, ite_false, decide_true, ite_true, emh1]
  · intro hz2
    have n0 : (cellD mem cBrainPtr).d ≠ 0#64 := by rw [hz2]; decide
    have n1 : (cellD mem cBrainPtr).d ≠ 1#64 := by rw [hz2]; decide
    refine ⟨qmh1, qmh2, ?_⟩
    unfold oldD
    rw [← ho4, ← smh, hmh, hm0Bit, decide_eq_false n0, hmh12, hm1Bit, decide_eq_false n1]
    simp only [Bool.false_eq_true, ite_false, emh2]

set_option maxHeartbeats 8000000 in
theorem brainCrankChildM_bwp {n : Nat} {es : ESt}
    {zero : W .u64} {seed brainDesc bp obsRoot obsSender obsWords : DW}
    (hz : zero.id < n) (hsd : seed.Lt n) (hbd : brainDesc.Lt n) (hbp : bp.Lt n)
    (hor : obsRoot.Lt n) (hos : obsSender.Lt n) (how : obsWords.Lt n) (hptr : bp.v V = cellD mem cBrainPtr)
    (h0 : V zero.id = 0#64) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨6⟩ true n es
      (brainCrankChildM zero seed brainDesc bp obsRoot obsSender obsWords)
      (fun out m _ => n ≤ m ∧ out.id < m ∧
        V out.id = (bp.v V).a + (mem ((bp.v V).a + 4#64)).2 ∧
        0 < (bp.v V).a.toNat ∧
        Checked (BookSem brainBook mem sponge) mem (bp.v V).a (brainDesc.v V) ∧
        CrankAsked mem (obsRoot.v V) (obsSender.v V) (obsWords.v V) (seed.v V) (outOf mem (bp.v V).a)) := by
  unfold brainCrankChildM; dsimp only
  cell me hme; cell o0 ho0; cell o4 ho4; cell c0 hc0
  mstep u hbpPos
  refine (childM_bwp (by widx)).step ?_
  intro out _ _ _ ⟨_, _, heven, hlow, hchildCall, houtCell⟩
  refine (fourM_bwp (by widx) 0 0).step ?_; intro outDesc _ _ _ ⟨_, _, houtDesc⟩; same sDesc
  refine (fourM_bwp (by widx) nameWords 0).step ?_; intro p0 _ _ _ ⟨_, _, hp0⟩; same sp0
  refine (fourM_bwp (by widx) nameWords 4).step ?_; intro p4 _ _ _ ⟨_, _, hp4⟩; same sp4
  bfrag wordM_bwp (by widx) _ with p8 hp8; mstep u sp8
  bfrag wordM_bwp (by widx) _ with p9 hp9; mstep u sp9
  bfrag wordM_bwp (by widx) _ with p10 hp10; mstep u sp10
  bfrag wordM_bwp (by widx) _ with p11 hp11; mstep u sp11
  refine (fourM_bwp (by widx) nameWords 12).step ?_; intro p12 _ _ _ ⟨_, _, hp12⟩; same sp12
  bfrag wordM_bwp (by widx) _ with p16 hp16; mstep u sp16
  refine (fourM_bwp (by widx) nameWords 17).step ?_; intro p17 _ _ _ ⟨_, _, hp17⟩; same sp17
  bfrag wordM_bwp (by widx) _ with p21 hp21; mstep u sp21
  bfrag wordM_bwp (by widx) _ with p22 hp22; mstep u sp22
  bfrag wordM_bwp (by widx) _ with p23 hp23; mstep u sp23
  bfrag wordM_bwp (by widx) _ with p24 hp24; mstep u sp24
  bfrag wordM_bwp (by widx) _ with p25 hp25; mstep u sp25
  refine (fourM_bwp (by widx) nameWords 44).step ?_; intro p44 _ _ _ ⟨_, _, hp44⟩; same sp44
  refine .pure fun _ _ _ => ?_
  obtain ⟨f, f', hcf⟩ := hchildCall
  have houtS : heapStream mem (V out.id) = outOf mem (bp.v V).a := by
    unfold outOf; rw [houtCell]; rfl
  rw [houtS] at houtDesc hp0 hp4 hp8 hp9 hp10 hp11 hp12 hp16 hp17 hp21 hp22 hp23 hp24 hp25 hp44
  refine ⟨by omega, by widx, houtCell, by rw [h0] at hbpPos; exact hbpPos,
    ⟨heven, hlow, ⟨f, f', hcf.1⟩, houtDesc.symm.trans sDesc.symm⟩,
    { me := hp0.symm.trans (sp0.symm.trans hme)
      memory := hp4.symm.trans (sp4.symm.trans ho4)
      episode := hp8.symm.trans (sp8.symm.trans (congrArg Dg.d ho0))
      slot := hp9.symm.trans (sp9.symm.trans (congrArg Dg.a hc0))
      budget := hp10.symm.trans (sp10.symm.trans (congrArg Dg.d hc0))
      spent := hp11.symm.trans (sp11.symm.trans (congrArg Dg.c ho0))
      root := hp12.symm.trans sp12.symm
      count := hp16.symm.trans sp16.symm
      sender := hp17.symm.trans sp17.symm
      word0 := hp21.symm.trans sp21.symm
      word1 := hp22.symm.trans sp22.symm
      word2 := hp23.symm.trans sp23.symm
      mem0 := hp24.symm.trans (sp24.symm.trans (congrArg Dg.b hptr))
      mem1 := hp25.symm.trans (sp25.symm.trans (congrArg Dg.c hptr))
      seed := hp44.symm.trans sp44.symm }⟩

end MoveBwp

#assert_std_axioms brainCrankPreM_bwp brainCrankChildM_bwp

end PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook
