-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBrainBook.Contracts
import PanZk.Zkvm.SovereignBook.Steps

/-! # Check the native deed, memory, wake and next mind -/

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
theorem brainCrankNativeM_bwp (hs : IsComp H Q sponge) {n : Nat} {es : ESt}
    {out zero one two : W .u64} (hout : out.id < n) (hz : zero.id < n) (ho : one.id < n) (h2 : two.id < n)
    (h0 : V zero.id = 0#64) (h1 : V one.id = 1#64) (htwo : V two.id = 2#64) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨6⟩ true n es (brainCrankNativeM out zero one two)
      (fun _ m _ => n ≤ m ∧
        CrankNative H Q mem (heapStream mem (V out.id))) := by
  unfold brainCrankNativeM; dsimp only
  cell t0 ht0; cell t1 ht1; cell t2 ht2
  cell o0 ho0; cell o1 ho1; cell o2 ho2; cell o7 ho7; cell o8 ho8
  cell c0 hc0; cell c1 hc1
  bfrag wordM_bwp (by widx) _ with postMemLenRaw hpw26
  bfrag wordM_bwp (by widx) _ with postM0 hpw27
  bfrag wordM_bwp (by widx) _ with postM1 hpw28
  bfrag wordM_bwp (by widx) _ with deedKind hpw29
  refine (fourM_bwp (by widx) nameWords 30).step ?_; intro deedTarget _ _ _ ⟨_, _, hpd30⟩
  bfrag wordM_bwp (by widx) _ with deedAmt hpw34
  mstep lt2 hlt2; mstep cap2 hcap2; mstep ltt1 hlt1; mstep mLen hmLen
  bfrag hashD_bwp hs (by exact ⟨by widx, by widx, by widx, by widx⟩) (by exact ⟨by widx, by widx, by widx, by widx⟩) with pm1 hpm1
  bfrag hashD_bwp hs (by dlt) (by exact ⟨by widx, by widx, by widx, by widx⟩) with pm2 hpm2
  mstep mLenEq1 hmLenEq1
  refine (muxD_bwp (by widx) (by dlt) (by dlt)).step ?_; intro pm12 _ _ _ ⟨_, _, hpm12⟩
  bone (wp_isZeroW (by widx)) with mLenEq0 hmLenEq0
  refine (muxD_bwp (by widx) (by exact ⟨by widx, by widx, by widx, by widx⟩) (by dlt)).step ?_; intro postMemDg _ _ _ ⟨_, _, hpmDg⟩
  cell n4 hn4; same sn4
  mstep isPay hisPay; mstep isSend hisSend; mstep four hfour; mstep five hfive; mstep seven hseven
  mstep isWake hisWake; mstep isBecome hisBecome; mstep isAsk hisAsk
  mstep isPayOrSend hisPS; mstep isNativeCost hisNC
  mstep amtPos hamtPos; mstep amtThere hamtThere; mstep sumNative hsumNat; mstep withinCap hwinCap
  mstep remNative hremNat; mstep aboveRes haboveRes; mstep hasPlace hhasPl
  mstep np1 hnp1; mstep np2 hnp2; mstep np3 hnp3; mstep np12 hnp12; mstep nativeOk hnatOk
  mstep three hthree; mstep way1 hway1; mstep wayTag hwayTag; mstep lapses hlapses
  refine (muxD_bwp (by widx) (by exact ⟨by widx, by widx, by widx, by widx⟩) (by exact ⟨by widx, by widx, by widx, by widx⟩)).step ?_
  intro dueMore _ _ _ ⟨_, _, hdueMore⟩
  chained hs with dueDg hdueDg
  bfrag hashD_bwp hs (by dlt) (by dlt) with n7Due hn7Due
  cell n7 hn7
  refine (muxD_bwp (by widx) (by dlt) (by dlt)).step ?_; intro n7Mux _ _ _ ⟨_, _, hn7Mux⟩; same sn7
  mstep paidNative hpaidNat; mstep duesInc hduesInc; mstep leftTr hleftTr; mstep spentAft hspentAft; mstep epAft hepAft
  amount lepAft
  cell n0 hn0; same sn0
  cell n1 hn1; mstep duesNew hduesNew; same sn1
  mstep woke hwoke
  refine (muxD_bwp (by widx) (by exact ⟨by widx, by widx, by widx, by widx⟩) (by dlt)).step ?_; intro wBase _ _ _ ⟨_, _, hwBase⟩
  mstep far hfar; mstep wakeLt hwakeLt; mstep wakeAft hwakeAft; mstep wakeAt hwakeAt
  refine (muxD_bwp (by widx) (by exact ⟨by widx, by widx, by widx, by widx⟩) (by dlt)).step ?_; intro wNext _ _ _ ⟨_, _, hwNext⟩
  cell n2 hn2; same sn2
  mstep nextAt hnextAt
  bfrag hashD_bwp hs (by dlt) (by exact ⟨by widx, by widx, by widx, by widx⟩) with xHash hxHash
  refine (muxD_bwp (by widx) (by dlt) (by dlt)).step ?_; intro xNext _ _ _ ⟨_, _, hxNext⟩
  cell n8 hn8
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_; intro _ _ _ _ ⟨_, sn8⟩; replace sn8 := sn8 rfl
  have zz := zD_vB h0
  obtain ⟨epm1, qpm1⟩ := hpm1; obtain ⟨epm2, qpm2⟩ := hpm2
  obtain ⟨en7d, qn7d⟩ := hn7Due; obtain ⟨exh, qxh⟩ := hxHash
  rw [zz] at epm1 qpm1 hpmDg hdueMore hdueDg hwBase
  generalize hS : heapStream mem (V out.id) = S at *
  rw [ite_mask hlt2, hpw26, htwo] at hcap2
  rw [ite_mask hlt1] at hmLen
  have hkept : V mLen.id = keptWords mem S := by
    rw [hmLen, hcap2, show V t1.c.id = (termD mem 1).c from congrArg Dg.c ht1]; rfl
  have hnat : V nativeOk.id = maskOf (decide (NativeOk mem S)) := by
    have m := mask_and hnatOk (mask_and hnp12 (mask_and hnp1 (mask_or hisNC (mask_or hisPS hisPay hisSend) hisAsk) hamtPos)
      (mask_and hnp2 hamtThere hwinCap)) (mask_and hnp3 haboveRes hhasPl)
    rw [m, h1, htwo, hseven, hsumNat, hremNat, hpw29, hpw34, show V c0.d.id = (cellD mem (cX 0)).d from congrArg Dg.d hc0,
      show V o0.c.id = (oldD mem 0).c from congrArg Dg.c ho0, show V t0.c.id = (termD mem 0).c from congrArg Dg.c ht0,
      show V t0.b.id = (termD mem 0).b from congrArg Dg.b ht0, show V c1.a.id = (cellD mem (cX 1)).a from congrArg Dg.a hc1]
    refine congrArg maskOf (decide_eq_decide.2 ?_)
    unfold NativeOk
    simp only [and_assoc, or_assoc]
  rw [ite_mask hnat] at hn7Mux hpaidNat hduesInc
  rw [ite_mask hisPay, h1, hpw29] at hwayTag
  rw [ite_mask hisSend, htwo, hpw29] at hway1
  rw [ite_mask hisAsk, hseven, hpw29] at hdueMore
  rw [ite_mask hisWake, hfour, hpw29] at hwNext
  rw [ite_mask hisBecome, hfive, hpw29] at hxNext
  rw [ite_mask hwoke] at hwBase
  rw [ite_mask hwakeLt, hfar, hpw34] at hwakeAft
  have hpm0W : DW.v V ⟨postM0, zero, zero, zero⟩ = wordB (S (nameWords + 27)) := by
    simp only [DW.v, hpw27, h0]; rfl
  have hpm1W : DW.v V ⟨postM1, zero, zero, zero⟩ = wordB (S (nameWords + 28)) := by
    simp only [DW.v, hpw28, h0]; rfl
  rw [hpm0W] at epm1 qpm1; rw [hpm1W, epm1] at epm2 qpm2
  have due : [DW.v V ⟨wayTag, deedAmt, lapses, zero⟩, deedTarget.v V, Dg.zero, dueMore.v V] = nativeDue mem S := by
    unfold nativeDue
    rw [hdueMore, hpd30]
    simp only [DW.v, hwayTag, hway1, hpw34, hlapses, h0, h1, hthree, show V c0.a.id = (cellD mem (cX 0)).a from congrArg Dg.a hc0,
      show V t1.d.id = (termD mem 1).d from congrArg Dg.d ht1, show V o0.d.id = (oldD mem 0).d from congrArg Dg.d ho0]
  rw [due] at hdueDg
  have next_ : DW.v V ⟨zero, zero, zero, nextAt⟩ = ⟨0#64, 0#64, 0#64, (cellD mem (cX 0)).a + (termD mem 2).a⟩ := by
    simp only [DW.v, h0, hnextAt, show V c0.a.id = (cellD mem (cX 0)).a from congrArg Dg.a hc0,
      show V t2.a.id = (termD mem 2).a from congrArg Dg.a ht2]
  rw [hpd30, next_] at exh qxh
  have eD : dueDg.v V = chain H (nativeDue mem S) := hdueDg.1
  have o7 : o7.v V = oldD mem 7 := ho7
  rw [eD, o7] at en7d qn7d
  refine ⟨by omega, ?_⟩
  exact
    { word0 := qpm1
      word1 := qpm2
      memory := by
        rw [show newD mem 4 = n4.v V from hn4.symm, sn4, hpmDg, ite_mask hmLenEq0, hpm12, ite_mask hmLenEq1, h1, hkept, epm1, epm2]
      dueIn := hdueDg.2
      duesIn := qn7d
      dues := by rw [show newD mem 7 = n7.v V from hn7.symm, sn7, hn7Mux, en7d, o7]
      episode := by rw [hepAft, h1] at lepAft; rw [← show V o0.d.id = (oldD mem 0).d from congrArg Dg.d ho0]; exact lepAft
      numbers := by
        rw [show newD mem 0 = n0.v V from hn0.symm, sn0, ← show o0.v V = oldD mem 0 from ho0]
        simp only [DW.v, hleftTr, hspentAft, hepAft, hpaidNat, hpw34, h0, h1]
      counts := by
        rw [show newD mem 1 = n1.v V from hn1.symm, sn1, ← show o1.v V = oldD mem 1 from ho1]
        simp only [DW.v, hduesNew, hduesInc, h0, h1]
      wake := by
        rw [show newD mem 2 = n2.v V from hn2.symm, sn2, hwNext, hwBase, ← show o2.v V = oldD mem 2 from ho2, ← hc0]
        simp only [DW.v, hwakeAt, hwakeAft, h0, h1]
        rfl
      nextIn := qxh
      next := by rw [show newD mem 8 = n8.v V from hn8.symm, sn8, hxNext, exh, show o8.v V = oldD mem 8 from ho8] }

end MoveBwp

#assert_std_axioms brainCrankNativeM_bwp

end PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook
