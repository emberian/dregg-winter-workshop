-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBrainBook.Contracts
import PanZk.Zkvm.SovereignBook.Steps

/-! # Check the asset spending test and both vault and due roots -/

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

set_option maxHeartbeats 16000000 in
theorem brainCrankPayVecM_bwp (hs : IsComp H Q sponge) {n : Nat} {es : ESt}
    {out zero one two : W .u64} (hout : out.id < n) (hz : zero.id < n) (ho : one.id < n) (h2 : two.id < n)
    (h0 : V zero.id = 0#64) (h1 : V one.id = 1#64) (htwo : V two.id = 2#64) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨6⟩ true n es (brainCrankPayVecM out zero one two)
      (fun _ m _ => n ≤ m ∧
        ∃ ok, CrankPays H Q mem (heapStream mem (V out.id)) ok) := by
  unfold brainCrankPayVecM; dsimp only
  mstep limW hlimW
  cell t1 ht1; cell o9 ho9; cell c0 hc0; cell c1 hc1; cell c3 hc3
  refine (fourM_bwp (by widx) nameWords 35).step ?_; intro pvTo _ _ _ ⟨_, _, hpd35⟩
  bfrag wordM_bwp (by widx) _ with pvCount hpw39
  bfrag wordM_bwp (by widx) _ with pvA0 hpw40
  bfrag wordM_bwp (by widx) _ with pvN0 hpw41
  bfrag wordM_bwp (by widx) _ with pvA1 hpw42
  bfrag wordM_bwp (by widx) _ with pvN1 hpw43
  cell oldV holdV; cell oldAD holdAD
  refine (pairDM_bwp hs (by widx) (by dlt) (by dlt) h0).step ?_; intro po9 _ _ _ ⟨_, _, hpo9, hqo9⟩; same so9
  cell cAS hcAS; cell cAB hcAB
  refine (pairDM_bwp hs (by widx) (by dlt) (by dlt) h0).step ?_; intro pc3 _ _ _ ⟨_, _, hpc3, hqc3⟩; same sc3
  cell aArg haArg; cell aArg2 haArg2
  mstep pv1 hpv1; mstep pv2 hpv2; mstep pvAny hpvAny
  mstep kCaps hkCaps; mstep kAmts hkAmts
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).weaken ?_; intro capRes0Ptr _ _ _ ⟨_, _, hcaps0, _⟩
  refine (bwp_consReadW (by widx)).step ?_
  intro ⟨cap0w, res0w⟩ _ _ _ ⟨_, lc0, lr0, hcr0, _⟩
  dsimp only at lc0 lr0 hcr0 ⊢
  replace hcr0 := hcr0 rfl
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).weaken ?_; intro sA0 _ _ _ ⟨_, _, hsa0, _⟩
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).weaken ?_; intro bA0 _ _ _ ⟨_, _, hba0, _⟩
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).weaken ?_; intro capRes1Ptr _ _ _ ⟨_, _, hcaps1, _⟩
  refine (bwp_consReadW (by widx)).step ?_
  intro ⟨cap1w, res1w⟩ _ _ _ ⟨_, lc1, lr1, hcr1, _⟩
  dsimp only at lc1 lr1 hcr1 ⊢
  replace hcr1 := hcr1 rfl
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).weaken ?_; intro sA1 _ _ _ ⟨_, _, hsa1, _⟩
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).weaken ?_; intro bA1 _ _ _ ⟨_, _, hba1, _⟩
  mstep a0Nz ha0Nz; mstep n0Pos hn0Pos; mstep n0Lim hn0Lim; mstep n0LeB hn0LeB
  mstep s0Next hs0Next; mstep s0Ok hs0Ok; mstep b0Next hb0Next; mstep r0Ok hr0Ok
  mstep l0a hl0a; mstep l0b hl0b; mstep l0c hl0c; mstep l0ab hl0ab; mstep leg0Ok hleg0Ok
  mstep sameA hsameA; mstep s1Eff hs1Eff; mstep b1Eff hb1Eff
  mstep a1Nz ha1Nz; mstep n1Pos hn1Pos; mstep n1Lim hn1Lim; mstep n1LeB hn1LeB
  mstep s1Next hs1Next; mstep s1Ok hs1Ok; mstep b1Next hb1Next; mstep r1Ok hr1Ok
  mstep l1a hl1a; mstep l1b hl1b; mstep l1c hl1c; mstep l1ab hl1ab; mstep leg1Ok hleg1Ok
  mstep bothSame hbothSame; mstep sum01 hsum01; mstep tot0 htot0; mstep tot0Ok htot0Ok
  mstep notSameA hnotSameA; mstep distinct2 hdist2; mstep needAP hneedAP; mstep aPlacesOk haPlOk
  mstep leg1Gate hleg1Gate; mstep pvo1 hpvo1; mstep pvo2 hpvo2; mstep pvo12 hpvo12; mstep payVecOk hpayVecOk
  mstep kVDeb hkVDeb
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).weaken ?_; intro _ _ _ _ ⟨_, _, hvdeb, _⟩
  mstep lapses hlapses
  bfrag hashD_bwp hs (by exact ⟨by widx, by widx, by widx, by widx⟩) (by exact ⟨by widx, by widx, by widx, by widx⟩) with amts0 hamts0
  bfrag hashD_bwp hs (by dlt) (by exact ⟨by widx, by widx, by widx, by widx⟩) with amts01 hamts01
  bfrag hashD_bwp hs (by exact ⟨by widx, by widx, by widx, by widx⟩) (by exact ⟨by widx, by widx, by widx, by widx⟩) with amts1 hamts1
  chained hs with dueSingle hdueS
  chained hs with dueMerged hdueM
  chained hs with dueSecond hdue2
  bfrag hashD_bwp hs (by dlt) (by dlt) with ad1 had1
  bfrag hashD_bwp hs (by dlt) (by dlt) with adMerged hadM
  bfrag hashD_bwp hs (by dlt) (by dlt) with adTwo had2
  refine (muxD_bwp (by widx) (by dlt) (by dlt)).step ?_; intro adM2 _ _ _ ⟨_, _, hadM2⟩
  refine (muxD_bwp (by widx) (by dlt) (by dlt)).step ?_; intro adPaid _ _ _ ⟨_, _, hadPaid⟩
  cell newV hnewV
  refine (pairDM_bwp hs (by widx) (by dlt) (by dlt) h0).step ?_; intro n9Paid _ _ _ ⟨_, _, hn9Paid, hqn9Paid⟩
  cell n9 hn9
  refine (muxD_bwp (by widx) (by dlt) (by dlt)).step ?_; intro n9Mux _ _ _ ⟨_, _, hn9Mux⟩
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_; intro _ _ _ _ ⟨_, sn9⟩; replace sn9 := sn9 rfl
  have zz := zD_vB h0
  rw [zz] at hamts0 hamts1 hdueS hdueM hdue2
  rw [holdV, holdAD] at hpo9 hqo9
  rw [hcAS, hcAB] at hpc3 hqc3
  obtain ⟨eam0, qam0⟩ := hamts0; obtain ⟨eam01, qam01⟩ := hamts01; obtain ⟨eam1, qam1⟩ := hamts1
  obtain ⟨ead1, qad1⟩ := had1; obtain ⟨eadM, qadM⟩ := hadM; obtain ⟨ead2, qad2⟩ := had2
  generalize hS : heapStream mem (V out.id) = S at *
  have limN : (V limW.id).toNat = lim := by rw [hlimW]; decide
  have any := mask_or hpvAny hpv1 hpv2
  rw [h1, htwo, hpw39] at any
  have p1 := hpv1; rw [h1, hpw39] at p1
  have p2 := hpv2; rw [htwo, hpw39] at p2
  have sm := hsameA; rw [hpw40, hpw42] at sm
  have eleg0 : DW.v V ⟨pvA0, pvN0, zero, zero⟩ = leg0W S := by simp only [DW.v, hpw40, hpw41, h0]; rfl
  have eleg1 : DW.v V ⟨pvA1, pvN1, zero, zero⟩ = leg1W S := by simp only [DW.v, hpw42, hpw43, h0]; rfl
  have ehi : DW.v V ⟨zero, zero, zero, lapses⟩ = ⟨0#64, 0#64, 0#64, (cellD mem (cX 0)).a + (termD mem 1).d⟩ := by
    simp only [DW.v, h0, hlapses, show V c0.a.id = (cellD mem (cX 0)).a from congrArg Dg.a hc0,
      show V t1.d.id = (termD mem 1).d from congrArg Dg.d ht1]
  rw [eleg0] at eam0 qam0
  rw [eleg1, eam0] at eam01 qam01
  rw [eleg1] at eam1 qam1
  rw [hpd35, ehi, eam0] at hdueS
  rw [hpd35, ehi, eam01] at hdueM
  rw [hpd35, ehi, eam1] at hdue2
  have dS : dueSingle.v V = chain H (assetDueW mem S (H Dg.zero (leg0W S))) := hdueS.1
  have dM : dueMerged.v V = chain H (assetDueW mem S (H (H Dg.zero (leg0W S)) (leg1W S))) := hdueM.1
  have d2 : dueSecond.v V = chain H (assetDueW mem S (H Dg.zero (leg1W S))) := hdue2.1
  rw [holdAD, dS] at ead1 qad1
  rw [holdAD, dM] at eadM qadM
  rw [ead1, d2] at ead2 qad2
  have paid_ : adPaid.v V = assetDuesW H mem S := by
    rw [hadPaid, ite_mask p1, hadM2, ite_mask sm, ead1, eadM, ead2]; rfl
  rw [hnewV, paid_] at hn9Paid hqn9Paid
  refine ⟨by omega, (V payVecOk.id).getLsbD 0, ?_⟩
  refine
    { old := ⟨hpo9.symm.trans (so9.trans ho9), hqo9⟩
      cut := ⟨hpc3.symm.trans (sc3.trans hc3), hqc3⟩
      test := fun hpv => ?_
      none_ := fun no => ?_
      vaults := fun hok => ?_
      leg0 := qam0
      leg01 := qam01
      leg1 := qam1
      dueIn0 := hdueS.2
      dueIn01 := hdueM.2
      dueIn1 := hdue2.2
      dues0 := qad1
      dues01 := qadM
      dues1 := qad2
      newIn := hqn9Paid
      new := by rw [show newD mem 9 = n9.v V from hn9.symm, sn9, hn9Mux, hn9Paid, show o9.v V = oldD mem 9 from ho9] }
  · have tAny : (true && (V pvAny.id).getLsbD 0) = true := by rw [mask_on any]; simpa using hpv
    obtain ⟨_, qcaps, ecaps, hmem0⟩ := callKnownF (r := rCaps) (by decide) hkCaps (hcaps0 tAny) false h0
    change ChainIn H Q ((zD zero).v V) (heapDgs mem (V aArg.a.id) (V aArg.b.id).toNat) at qcaps
    change chainFrom H ((zD zero).v V) (heapDgs mem (V aArg.a.id) (V aArg.b.id).toNat) = _ at ecaps
    change mem (V capRes0Ptr.id) = capsStep (V pvA0.id) false (V zero.id) (V zero.id) (heapDgs mem (V aArg.a.id) (V aArg.b.id).toNat) at hmem0
    obtain ⟨_, qaSp, eaSp, hsa0V⟩ := callKnownF (r := rAmounts) (by decide) hkAmts (hsa0 tAny) false h0
    change ChainIn H Q ((zD zero).v V) (heapDgs mem (V aArg.c.id) (V aArg.d.id).toNat) at qaSp
    change chainFrom H ((zD zero).v V) (heapDgs mem (V aArg.c.id) (V aArg.d.id).toNat) = cAS.v V at eaSp
    change V sA0.id = amountsStep (V pvA0.id) false (V zero.id) (heapDgs mem (V aArg.c.id) (V aArg.d.id).toNat) at hsa0V
    obtain ⟨_, qaBg, eaBg, hba0V⟩ := callKnownF (r := rAmounts) (by decide) hkAmts (hba0 tAny) false h0
    change ChainIn H Q ((zD zero).v V) (heapDgs mem (V aArg2.a.id) (V aArg2.b.id).toNat) at qaBg
    change chainFrom H ((zD zero).v V) (heapDgs mem (V aArg2.a.id) (V aArg2.b.id).toNat) = cAB.v V at eaBg
    change V bA0.id = amountsStep (V pvA0.id) false (V zero.id) (heapDgs mem (V aArg2.a.id) (V aArg2.b.id).toNat) at hba0V
    rw [zz] at qcaps ecaps qaSp eaSp qaBg eaBg
    rw [hcAS] at eaSp; rw [hcAB] at eaBg
    refine ⟨_, _, _, qcaps, ecaps, qaSp, eaSp, qaBg, eaBg, ?_⟩
    have r0 : V cap0w.id = (capsStep (V pvA0.id) false (V zero.id) (V zero.id) (heapDgs mem (V aArg.a.id) (V aArg.b.id).toNat)).1 ∧
        V res0w.id = (capsStep (V pvA0.id) false (V zero.id) (V zero.id) (heapDgs mem (V aArg.a.id) (V aArg.b.id).toNat)).2 := by
      rw [← hmem0]; exact hcr0
    generalize capsL : heapDgs mem (V aArg.a.id) (V aArg.b.id).toNat = caps at *
    generalize aSpL : heapDgs mem (V aArg.c.id) (V aArg.d.id).toNat = aSp at *
    generalize aBgL : heapDgs mem (V aArg2.a.id) (V aArg2.b.id).toNat = aBg at *
    -- The first leg.
    have leg0 := mask_and hleg0Ok (mask_and hl0ab (mask_and hl0a ha0Nz hn0Pos) (mask_and hl0b hn0Lim hn0LeB)) (mask_and hl0c hs0Ok hr0Ok)
    rw [hs0Next, hb0Next, r0.1, r0.2, hsa0V, hba0V, h0, hpw40, hpw41, limN] at leg0
    have leg0' : V leg0Ok.id = maskOf (decide (LegWords caps (S (nameWords + 40)) (S (nameWords + 41))
        (amountsStep (S (nameWords + 40)) false 0#64 aSp) (amountsStep (S (nameWords + 40)) false 0#64 aBg))) := by
      rw [leg0]
      refine congrArg maskOf (decide_eq_decide.2 ?_)
      unfold LegWords
      simp only [and_assoc]
    -- The rest of the test, with the second leg's own answer.
    have tot := htot0Ok
    rw [htot0, ite_mask (mask_and hbothSame p2 sm), hsum01, hpw41, hpw43, limN] at tot
    have pl := haPlOk
    rw [hneedAP, ite_mask (mask_and hdist2 p2 (mask_not hnotSameA sm)), htwo, h1, show V c1.b.id = (cellD mem (cX 1)).b from congrArg Dg.b hc1] at pl
    have pl' : V aPlacesOk.id = maskOf (decide ((if S (nameWords + 39) = 2#64 ∧ ¬ S (nameWords + 42) = S (nameWords + 40) then 2 else 1) ≤ (cellD mem (cX 1)).b.toNat)) := by
      rw [pl]
      refine congrArg maskOf (decide_eq_decide.2 ?_)
      by_cases c : S (nameWords + 39) = 2#64 ∧ ¬ S (nameWords + 42) = S (nameWords + 40)
      · rw [ite_eq_left c, ite_eq_left c]; exact Iff.rfl
      · rw [ite_eq_right c, ite_eq_right c]; exact Iff.rfl
    rcases hpv with one_ | two_
    · -- One asset: the gate of the second leg is open.
      have gate : (V leg1Gate.id).getLsbD 0 = true := by
        rw [hleg1Gate, BitVec.getLsbD_or, mask_on p1, decide_eq_true one_, Bool.true_or]
      rw [hpayVecOk, BitVec.getLsbD_and, hpvo12, BitVec.getLsbD_and, hpvo1, BitVec.getLsbD_and, hpvo2, BitVec.getLsbD_and,
        gate, mask_on any, mask_on leg0', mask_on tot, mask_on pl']
      unfold PayWords
      simp only [one_, true_or, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, true_and, and_assoc]
    · have t2 : (true && (V pv2.id).getLsbD 0) = true := by rw [mask_on p2, decide_eq_true two_]; rfl
      obtain ⟨_, _, _, hmem1⟩ := callKnownF (r := rCaps) (by decide) hkCaps (hcaps1 t2) false h0
      change mem (V capRes1Ptr.id) = capsStep (V pvA1.id) false (V zero.id) (V zero.id) (heapDgs mem (V aArg.a.id) (V aArg.b.id).toNat) at hmem1
      obtain ⟨_, _, _, hsa1V⟩ := callKnownF (r := rAmounts) (by decide) hkAmts (hsa1 t2) false h0
      change V sA1.id = amountsStep (V pvA1.id) false (V zero.id) (heapDgs mem (V aArg.c.id) (V aArg.d.id).toNat) at hsa1V
      obtain ⟨_, _, _, hba1V⟩ := callKnownF (r := rAmounts) (by decide) hkAmts (hba1 t2) false h0
      change V bA1.id = amountsStep (V pvA1.id) false (V zero.id) (heapDgs mem (V aArg2.a.id) (V aArg2.b.id).toNat) at hba1V
      rw [capsL] at hmem1
      rw [aSpL] at hsa1V
      rw [aBgL] at hba1V
      have r1 : V cap1w.id = (capsStep (V pvA1.id) false (V zero.id) (V zero.id) caps).1 ∧
          V res1w.id = (capsStep (V pvA1.id) false (V zero.id) (V zero.id) caps).2 := by
        rw [← hmem1]; exact hcr1
      have leg1 := mask_and hleg1Ok (mask_and hl1ab (mask_and hl1a ha1Nz hn1Pos) (mask_and hl1b hn1Lim hn1LeB)) (mask_and hl1c hs1Ok hr1Ok)
      rw [hs1Next, hb1Next, hs1Eff, hb1Eff, ite_mask sm, ite_mask sm, hs0Next, hb0Next, r1.1, r1.2, hsa0V, hba0V, hsa1V, hba1V, h0,
        hpw40, hpw41, hpw42, hpw43, limN] at leg1
      have leg1' : V leg1Ok.id = maskOf (decide (LegWords caps (S (nameWords + 42)) (S (nameWords + 43))
          (if S (nameWords + 42) = S (nameWords + 40) then amountsStep (S (nameWords + 40)) false 0#64 aSp + S (nameWords + 41)
            else amountsStep (S (nameWords + 42)) false 0#64 aSp)
          (if S (nameWords + 42) = S (nameWords + 40) then amountsStep (S (nameWords + 40)) false 0#64 aBg - S (nameWords + 41)
            else amountsStep (S (nameWords + 42)) false 0#64 aBg))) := by
        rw [leg1]
        refine congrArg maskOf (decide_eq_decide.2 ?_)
        unfold LegWords
        simp only [and_assoc]
      have all := mask_and hpayVecOk (mask_and hpvo12 (mask_and hpvo1 any leg0') (mask_and hpvo2 (mask_or hleg1Gate p1 leg1') tot)) pl'
      rw [mask_on all, decide_eq_true_eq]
      unfold PayWords
      constructor
      · rintro ⟨⟨⟨_, a⟩, b, c⟩, d⟩; exact ⟨a, b, c, d⟩
      · rintro ⟨a, b, c, d⟩; exact ⟨⟨⟨.inr two_, a⟩, b, c⟩, d⟩
  · rw [hpayVecOk, BitVec.getLsbD_and, hpvo12, BitVec.getLsbD_and, hpvo1, BitVec.getLsbD_and, mask_on any, decide_eq_false no]
    rfl
  · have tOk : (true && (V payVecOk.id).getLsbD 0) = true := by rw [hok]; rfl
    obtain ⟨vs, _, _, qv1, ev1, qv2, ev2, hvprops⟩ := callKnownF (r := rVaultsDebit) (by decide) hkVDeb (hvdeb tOk) false false h0 h0
    change ChainIn H Q ((zD zero).v V) vs at qv1
    change chainFrom H ((zD zero).v V) vs = _ at ev1
    change ChainIn H Q ((zD zero).v V) (debitRows (V pvCount.id) (V pvA0.id) (V pvN0.id) (V pvA1.id) (V pvN1.id) false false vs).2.2.1 at qv2
    change chainFrom H ((zD zero).v V) (debitRows (V pvCount.id) (V pvA0.id) (V pvN0.id) (V pvA1.id) (V pvN1.id) false false vs).2.2.1 = _ at ev2
    change (debitRows (V pvCount.id) (V pvA0.id) (V pvN0.id) (V pvA1.id) (V pvN1.id) false false vs).2.2.2 at hvprops
    rw [zz] at qv1 ev1 qv2 ev2
    rw [hpw39, hpw40, hpw41, hpw42, hpw43] at qv2 ev2 hvprops
    exact ⟨vs, qv1, ev1, qv2, ev2, hvprops⟩

end MoveBwp

#assert_std_axioms brainCrankPayVecM_bwp

end PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook
