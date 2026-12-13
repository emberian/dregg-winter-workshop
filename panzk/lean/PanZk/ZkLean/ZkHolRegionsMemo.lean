import PanZk.ZkLean.ZkHolRegionsCore

/-!
# `PanZk.ZkLean.ZkHolRegionsMemo`: `R_6: zhMemoSrc` Substitution / Alpha-Equivalence Memo Soundness
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.ExecLookup
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean.SemVmBook
open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkHol

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem zhMemoSrc_satisfies (H : Sponge64) (QRun : Block64 → Prop) :
    RegionSatisfiesContract zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun QRun) zhMemoSrc := by
  apply regionSatisfiesContract_of_opsBWP0 zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun QRun)
    zhMemoSrc rfl (by decide +kernel)
  intro mem itemPtr bundlePtr fuelIn
  sop_bvcgen
  sop_norm_traps
  dsimp only [zkHolContracts]
  obtain ⟨hRet0, hRet1⟩ := ‹mem _ = _ ∧ mem (_ ^^^ 1#64) = _›
  refine ⟨readHash4_of_alloc hRet0 hRet1, ?_⟩
  intro hTab hItemEq hIdxLt
  dsimp only [MemoEntryCert]
  rw [← hItemEq]
  refine ⟨hTab, fun hMemoPin hEnvSort tbExt hTablesOk => ?_⟩
  let ar := extractHolArena mem bundlePtr
  let W  := extractHolWitness mem bundlePtr tbExt
  let nA := ((mem (bundlePtr + 13#64)).2 &&& 0xFFFF#64).toNat
  let nM := (((mem (bundlePtr + 13#64)).2 >>> 16) &&& 0xFFFF#64).toNat
  let hdr := (mem itemPtr).1
  let mw0 := (mem itemPtr).2
  let mw1 := (mem (itemPtr ^^^ 1#64)).1
  let mw2 := (mem (itemPtr ^^^ 1#64)).2
  let m2_m3 := (mem (itemPtr + 2#64)).1
  let envLookWord := (mem (itemPtr + 2#64)).2
  let myIdx := (hdr &&& 0xFFFFFFFF#64).toNat
  have hMyLtNM : myIdx < nM := by rwa [extractHolMemo_length] at hIdxLt
  let kindBv := mw0 &&& 0xFFFFFFFF#64
  let cutBv  := mw0 >>> 32
  let srcBv  := mw1 &&& 0xFFFFFFFF#64
  let envBv  := mw1 >>> 32
  let dstBv  := mw2 &&& 0xFFFFFFFF#64
  let m1Bv   := mw2 >>> 32
  let m2Bv   := m2_m3 &&& 0xFFFFFFFF#64
  let m3Bv   := m2_m3 >>> 32
  have hKindLt11 : kindBv.toNat < 11 := ‹_ < 11›
  have hSrcLtNA  : srcBv.toNat < nA := ‹srcBv.toNat < nA›
  have hDstLtNA  : dstBv.toNat < nA := ‹dstBv.toNat < nA›
  let rS := (mem ((mem (bundlePtr + 2#64)).1 + srcBv)).2
  let rD := (mem ((mem (bundlePtr + 2#64)).1 + dstBv)).2
  let sTag := (mem rS).1 &&& 0xFF#64
  let sRng := ((mem rS).1 >>> 8) &&& 0xFFFF#64
  let sA   := (mem rS).1 >>> 32
  let sB   := (mem rS).2 &&& 0xFFFFFFFF#64
  let sC   := (mem rS).2 >>> 32
  let dTag := (mem rD).1 &&& 0xFF#64
  let dA   := (mem rD).1 >>> 32
  let dB   := (mem rD).2 &&& 0xFFFFFFFF#64
  let dC   := (mem rD).2 >>> 32
  have vS := viewAt_of_tag hSrcLtNA
  have vD := viewAt_of_tag hDstLtNA
  have hRngS : rngAt ar srcBv.toNat = sRng.toNat := (viewAt_extractHolArena hSrcLtNA).2
  have hCutLt32 : cutBv.toNat < 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := mw0.isLt; omega
  have hCutIncNat : (cutBv + 1#64).toNat = cutBv.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide]
    exact Nat.mod_eq_of_lt (by omega)
  match hKN : kindBv.toNat with
  | 0 =>
    have hK : kindBv = 0#64 := BitVec.eq_of_toNat_eq hKN
    sop_fire
    have hEnvLtNA : envBv.toNat < nA := ‹envBv.toNat < nA›
    have hSTmB : 4 ≤ sTag.toNat ∧ sTag.toNat < 9 := by
      have h := ‹(decide (4 ≤ sTag.toNat) && decide (sTag.toNat < 9)) = true›
      simpa using h
    have hETmB : 4 ≤ ((mem (mem ((mem (bundlePtr + 2#64)).1 + envBv)).2).1 &&& 0xFF#64).toNat ∧
        ((mem (mem ((mem (bundlePtr + 2#64)).1 + envBv)).2).1 &&& 0xFF#64).toNat < 9 := by
      have h := ‹(decide (4 ≤ ((if _ then _ else 0#64) &&& 0xFF#64).toNat) && _) = true›
      simpa [hK] using h
    have hSTm : (viewAt ar srcBv.toNat).isTm = true := by
      rw [(viewAt_extractHolArena hSrcLtNA).1, decodeHolNode_view_isTm]; exact hSTmB
    have hETm : (viewAt ar envBv.toNat).isTm = true := by
      rw [(viewAt_extractHolArena hEnvLtNA).1, decodeHolNode_view_isTm]; exact hETmB
    unfold memoOk decodeHolMRow
    dsimp only [normalizeMemoEnv]
    rw [hKN]
    dsimp only [reduceCtorEq, or_self, ↓reduceIte]
    change ( (viewAt ar srcBv.toNat).isTm && (viewAt ar envBv.toNat).isTm && _ ) = true
    rw [hSTm, hETm]; dsimp only [Bool.true_and]
    rw [hRngS]
    by_cases hRngLe : sRng.toNat ≤ cutBv.toNat
    · sop_fire; sop_prune_lets
      simp [hRngLe, congrArg BitVec.toNat ‹dstBv = srcBv›]
    · sop_fire
      simp only [hRngLe, ↓reduceIte]
      match hST : sTag.toNat with
      | 4 =>
        have hSTBv : sTag = 4#64 := BitVec.eq_of_toNat_eq hST
        sop_fire; sop_prune_lets
        rw [vS.2.2.2.2.1 hSTBv]; simp [congrArg BitVec.toNat ‹dstBv = srcBv›]
      | 5 =>
        have hSTBv : sTag = 5#64 := BitVec.eq_of_toNat_eq hST
        sop_fire; sop_prune_lets
        rw [vS.2.2.2.2.2.1 hSTBv]; simp [congrArg BitVec.toNat ‹dstBv = srcBv›]
      | 6 =>
        have hSTBv : sTag = 6#64 := BitVec.eq_of_toNat_eq hST
        sop_fire
        rw [vS.2.2.2.2.2.2.1 hSTBv]
        by_cases hEqC : sA.toNat = cutBv.toNat
        · have hEqBv : sA = cutBv := BitVec.eq_of_toNat_eq hEqC
          sop_fire; sop_prune_lets
          simp [hEqC, congrArg BitVec.toNat ‹dstBv = envBv›]
        · by_cases hGtC : cutBv.toNat < sA.toNat
          · sop_fire; sop_prune_lets
            have hSub1 : dA.toNat = sA.toNat - 1 := by
              have hA1 : dA + 1#64 = sA := ‹_›
              have hdA32 : dA.toNat < 2 ^ 32 := by
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := (mem rD).1.isLt; omega
              have hN := congrArg BitVec.toNat hA1
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide,
                  Nat.mod_eq_of_lt (by omega)] at hN
              omega
            rw [vD.2.2.2.2.2.2.1 ‹dTag = 6#64›, hSub1, congrArg BitVec.toNat ‹dB = sB›]
            simp [hEqC, hGtC]
          · have hLtC : sA.toNat < cutBv.toNat := by omega
            sop_fire; sop_prune_lets
            simp [hEqC, hGtC, congrArg BitVec.toNat ‹dstBv = srcBv›]
      | 7 =>
        have hSTBv : sTag = 7#64 := BitVec.eq_of_toNat_eq hST
        sop_fire; sop_fire; sop_prune_lets
        rw [vS.2.2.2.2.2.2.2.1 hSTBv, vD.2.2.2.2.2.2.2.1 ‹dTag = 7#64›]
        obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
          (by simpa [readHash4] using ‹_ = 0#64›) (by simpa [readHash4] using ‹_ = cutBv›)
          (by simpa [readHash4] using ‹_ = sA›) (by simpa [readHash4] using ‹_ = envBv›)
        obtain ⟨hp2, hd2⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
          (by simpa [readHash4] using ‹_ = 0#64›) (by simpa [readHash4] using ‹_ = cutBv›)
          (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
        dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, ↓reduceIte] at hp1 hp2
        have hDA : dA.toNat = dstAt W m1Bv.toNat := by
          rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dA = _›
        have hDB : dB.toNat = dstAt W m2Bv.toNat := by
          rw [hd2]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
        simp [hp1, hp2, hDA, hDB, congrArg BitVec.toNat ‹dC = sC›]
      | 8 =>
        have hSTBv : sTag = 8#64 := BitVec.eq_of_toNat_eq hST
        sop_fire; sop_fire; sop_prune_lets
        rw [vS.2.2.2.2.2.2.2.2.1 hSTBv, vD.2.2.2.2.2.2.2.2.1 ‹dTag = 8#64›]
        obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
          (by simpa [readHash4] using ‹_ = 0#64›) (by simpa [readHash4] using ‹_ = cutBv + 1#64›)
          (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
        dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, ↓reduceIte] at hp1
        rw [hCutIncNat] at hp1
        have hDB : dB.toNat = dstAt W m1Bv.toNat := by
          rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
        simp [hp1, hDB, congrArg BitVec.toNat ‹dA = sA›, congrArg BitVec.toNat ‹dC = sC›]
      | 0 | 1 | 2 | 3 | _ + 9 => omega
  | 1 =>
    have hK : kindBv = 1#64 := BitVec.eq_of_toNat_eq hKN
    sop_fire
    have hEnvLtNA : envBv.toNat < nA := ‹envBv.toNat < nA›
    let rE := (mem ((mem (bundlePtr + 2#64)).1 + envBv)).2
    have vE := viewAt_of_tag hEnvLtNA
    have hETag5 : ((mem rE).1 &&& 0xFF#64) = 5#64 := by simpa [hK] using ‹(_ &&& 0xFF#64) = 5#64›
    have hSTmB : 4 ≤ sTag.toNat ∧ sTag.toNat < 9 := by
      have h := ‹(decide (4 ≤ sTag.toNat) && decide (sTag.toNat < 9)) = true›
      simpa using h
    unfold memoOk decodeHolMRow
    dsimp only [normalizeMemoEnv]
    rw [hKN]; dsimp only [reduceCtorEq, or_self, ↓reduceIte]
    change (match viewAt ar envBv.toNat with | .fvar vn vty => _ | _ => false) = true
    rw [vE.2.2.2.2.2.1 hETag5]; dsimp only
    match hST : sTag.toNat with
    | 4 =>
      have hSTBv : sTag = 4#64 := BitVec.eq_of_toNat_eq hST
      sop_fire; sop_prune_lets
      rw [vS.2.2.2.2.1 hSTBv]; simp [congrArg BitVec.toNat ‹dstBv = srcBv›]
    | 5 =>
      have hSTBv : sTag = 5#64 := BitVec.eq_of_toNat_eq hST
      sop_fire
      rw [vS.2.2.2.2.2.1 hSTBv]
      by_cases hFvEq : sA.toNat = ((mem rE).1 >>> 32).toNat ∧ sB.toNat = ((mem rE).2 &&& 0xFFFFFFFF#64).toNat
      · have hAEq : sA = ((if (decide (kindBv = 0#64) || (decide (kindBv = 1#64) || decide (kindBv = 2#64))) = true then (mem rE).1 else 0#64) >>> 32) := by
          simpa [hK] using BitVec.eq_of_toNat_eq hFvEq.1
        have hBEq : sB = ((if (decide (kindBv = 0#64) || (decide (kindBv = 1#64) || decide (kindBv = 2#64))) = true then (mem rE).2 else 0#64) &&& 0xFFFFFFFF#64) := by
          simpa [hK] using BitVec.eq_of_toNat_eq hFvEq.2
        sop_fire; sop_prune_lets
        rw [vD.2.2.2.2.2.2.1 ‹dTag = 6#64›]
        simp [hFvEq, congrArg BitVec.toNat ‹dA = cutBv›, show dB.toNat = ((mem rE).2 &&& 0xFFFFFFFF#64).toNat by simpa [hK] using congrArg BitVec.toNat ‹dB = _›]
      · have hNotBoth : ¬ (sA = ((if (decide (kindBv = 0#64) || (decide (kindBv = 1#64) || decide (kindBv = 2#64))) = true then (mem rE).1 else 0#64) >>> 32) ∧
            sB = ((if (decide (kindBv = 0#64) || (decide (kindBv = 1#64) || decide (kindBv = 2#64))) = true then (mem rE).2 else 0#64) &&& 0xFFFFFFFF#64)) := by
          rintro ⟨h1, h2⟩
          exact hFvEq ⟨by simpa [hK] using congrArg BitVec.toNat h1, by simpa [hK] using congrArg BitVec.toNat h2⟩
        by_cases h1 : sA = ((if (decide (kindBv = 0#64) || (decide (kindBv = 1#64) || decide (kindBv = 2#64))) = true then (mem rE).1 else 0#64) >>> 32)
        · have h2 : sB ≠ ((if (decide (kindBv = 0#64) || (decide (kindBv = 1#64) || decide (kindBv = 2#64))) = true then (mem rE).2 else 0#64) &&& 0xFFFFFFFF#64) :=
            fun h => hNotBoth ⟨h1, h⟩
          sop_fire; sop_prune_lets
          simp [hFvEq, congrArg BitVec.toNat ‹dstBv = srcBv›]
        · sop_fire; sop_prune_lets
          simp [hFvEq, congrArg BitVec.toNat ‹dstBv = srcBv›]
    | 6 =>
      have hSTBv : sTag = 6#64 := BitVec.eq_of_toNat_eq hST
      sop_fire; sop_prune_lets
      rw [vS.2.2.2.2.2.2.1 hSTBv]; simp [congrArg BitVec.toNat ‹dstBv = srcBv›]
    | 7 =>
      have hSTBv : sTag = 7#64 := BitVec.eq_of_toNat_eq hST
      sop_fire; sop_fire; sop_prune_lets
      rw [vS.2.2.2.2.2.2.2.1 hSTBv, vD.2.2.2.2.2.2.2.1 ‹dTag = 7#64›]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 1#64›) (by simpa [readHash4] using ‹_ = cutBv›)
        (by simpa [readHash4] using ‹_ = sA›) (by simpa [readHash4] using ‹_ = envBv›)
      obtain ⟨hp2, hd2⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 1#64›) (by simpa [readHash4] using ‹_ = cutBv›)
        (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
      dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, ↓reduceIte] at hp1 hp2
      have hDA : dA.toNat = dstAt W m1Bv.toNat := by rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dA = _›
      have hDB : dB.toNat = dstAt W m2Bv.toNat := by rw [hd2]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
      simp [hp1, hp2, hDA, hDB, congrArg BitVec.toNat ‹dC = sC›]
    | 8 =>
      have hSTBv : sTag = 8#64 := BitVec.eq_of_toNat_eq hST
      sop_fire; sop_fire; sop_prune_lets
      rw [vS.2.2.2.2.2.2.2.2.1 hSTBv, vD.2.2.2.2.2.2.2.2.1 ‹dTag = 8#64›]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 1#64›) (by simpa [readHash4] using ‹_ = cutBv + 1#64›)
        (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
      dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, ↓reduceIte] at hp1
      rw [hCutIncNat] at hp1
      have hDB : dB.toNat = dstAt W m1Bv.toNat := by rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
      simp [hp1, hDB, congrArg BitVec.toNat ‹dA = sA›, congrArg BitVec.toNat ‹dC = sC›]
    | 0 | 1 | 2 | 3 | _ + 9 => omega
  | 2 =>
    have hK : kindBv = 2#64 := BitVec.eq_of_toNat_eq hKN
    sop_fire
    have hEnvLtNA : envBv.toNat < nA := ‹envBv.toNat < nA›
    let rE := (mem ((mem (bundlePtr + 2#64)).1 + envBv)).2
    have vE := viewAt_of_tag hEnvLtNA
    have hETag5 : ((mem rE).1 &&& 0xFF#64) = 5#64 := by simpa [hK] using ‹(_ &&& 0xFF#64) = 5#64›
    have hSTmB : 4 ≤ sTag.toNat ∧ sTag.toNat < 9 := by
      have h := ‹(decide (4 ≤ sTag.toNat) && decide (sTag.toNat < 9)) = true›
      simpa using h
    unfold memoOk decodeHolMRow
    dsimp only [normalizeMemoEnv]
    rw [hKN]; dsimp only [reduceCtorEq, or_self, ↓reduceIte]
    change (match viewAt ar envBv.toNat with | .fvar vn vty => _ | _ => false) = true
    rw [vE.2.2.2.2.2.1 hETag5]; dsimp only
    match hST : sTag.toNat with
    | 4 =>
      have hSTBv : sTag = 4#64 := BitVec.eq_of_toNat_eq hST
      rw [vS.2.2.2.2.1 hSTBv]
    | 5 =>
      have hSTBv : sTag = 5#64 := BitVec.eq_of_toNat_eq hST
      sop_fire; sop_prune_lets
      rw [vS.2.2.2.2.2.1 hSTBv]
      have hNotEq : (!(decide (sA = ((mem rE).1 >>> 32)) && decide (sB = ((mem rE).2 &&& 0xFFFFFFFF#64)))) = true := by
        simpa [hK] using ‹(!(decide (sA = _) && decide (sB = _))) = true›
      rw [Bool.not_eq_true'] at hNotEq
      have hNePair : ¬ (sA.toNat = ((mem rE).1 >>> 32).toNat ∧ sB.toNat = ((mem rE).2 &&& 0xFFFFFFFF#64).toNat) := by
        rintro ⟨e1, e2⟩
        have b1 : decide (sA = ((mem rE).1 >>> 32)) = true := decide_eq_true (BitVec.eq_of_toNat_eq e1)
        have b2 : decide (sB = ((mem rE).2 &&& 0xFFFFFFFF#64)) = true := decide_eq_true (BitVec.eq_of_toNat_eq e2)
        rw [b1, b2] at hNotEq; simp at hNotEq
      simp [hNePair]
    | 6 =>
      have hSTBv : sTag = 6#64 := BitVec.eq_of_toNat_eq hST
      rw [vS.2.2.2.2.2.2.1 hSTBv]
    | 7 =>
      have hSTBv : sTag = 7#64 := BitVec.eq_of_toNat_eq hST
      sop_fire; sop_fire; sop_prune_lets
      rw [vS.2.2.2.2.2.2.2.1 hSTBv]
      obtain ⟨hp1, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 2#64›) (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = sA›) (by simpa [readHash4] using ‹_ = envBv›)
      obtain ⟨hp2, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 2#64›) (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
      dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, ↓reduceIte] at hp1 hp2
      simp [hp1, hp2]
    | 8 =>
      have hSTBv : sTag = 8#64 := BitVec.eq_of_toNat_eq hST
      sop_fire; sop_fire; sop_prune_lets
      rw [vS.2.2.2.2.2.2.2.2.1 hSTBv]
      obtain ⟨hp1, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 2#64›) (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
      dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, ↓reduceIte] at hp1
      exact hp1
    | 0 | 1 | 2 | 3 | _ + 9 => omega
  | 3 =>
    have hK : kindBv = 3#64 := BitVec.eq_of_toNat_eq hKN
    sop_fire
    have hSTmB : 4 ≤ sTag.toNat ∧ sTag.toNat < 9 := by
      have h := ‹(decide (4 ≤ sTag.toNat) && decide (sTag.toNat < 9)) = true›
      simpa using h
    have hSTm : (viewAt ar srcBv.toNat).isTm = true := by
      rw [(viewAt_extractHolArena hSrcLtNA).1, decodeHolNode_view_isTm]; exact hSTmB
    unfold memoOk decodeHolMRow
    dsimp only [normalizeMemoEnv]
    rw [hKN]; dsimp only [reduceCtorEq, or_self, ↓reduceIte]
    change ((viewAt ar srcBv.toNat).isTm && _) = true
    rw [hSTm]; dsimp only [Bool.true_and]
    rw [hRngS]
    by_cases hRngLe : sRng.toNat ≤ cutBv.toNat
    · simp [hRngLe]
    · sop_fire
      simp only [hRngLe, ↓reduceIte]
      match hST : sTag.toNat with
      | 4 => rw [vS.2.2.2.2.1 (BitVec.eq_of_toNat_eq hST)]
      | 5 => rw [vS.2.2.2.2.2.1 (BitVec.eq_of_toNat_eq hST)]
      | 6 =>
        have hSTBv : sTag = 6#64 := BitVec.eq_of_toNat_eq hST
        sop_fire; sop_prune_lets
        rw [vS.2.2.2.2.2.2.1 hSTBv]
        have hOr := ‹((!decide (sA = cutBv)) || decide (sB = envBv)) = true›
        rw [Bool.or_eq_true] at hOr
        rcases hOr with hNe | hEqB
        · rw [Bool.not_eq_true', decide_eq_false_iff_not] at hNe
          have hNeN : sA.toNat ≠ cutBv.toNat := fun e => hNe (BitVec.eq_of_toNat_eq e)
          simp [hNeN]
        · rw [decide_eq_true_eq] at hEqB
          simp [congrArg BitVec.toNat hEqB]
      | 7 =>
        have hSTBv : sTag = 7#64 := BitVec.eq_of_toNat_eq hST
        sop_fire; sop_fire; sop_prune_lets
        rw [vS.2.2.2.2.2.2.2.1 hSTBv]
        obtain ⟨hp1, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
          (by simpa [readHash4] using ‹_ = 3#64›) (by simpa [readHash4] using ‹_ = cutBv›)
          (by simpa [readHash4] using ‹_ = sA›) (by simpa [readHash4] using ‹_ = envBv›)
        obtain ⟨hp2, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
          (by simpa [readHash4] using ‹_ = 3#64›) (by simpa [readHash4] using ‹_ = cutBv›)
          (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
        dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, ↓reduceIte] at hp1 hp2
        simp [hp1, hp2]
      | 8 =>
        have hSTBv : sTag = 8#64 := BitVec.eq_of_toNat_eq hST
        sop_fire; sop_fire; sop_prune_lets
        rw [vS.2.2.2.2.2.2.2.2.1 hSTBv]
        obtain ⟨hp1, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
          (by simpa [readHash4] using ‹_ = 3#64›) (by simpa [readHash4] using ‹_ = cutBv + 1#64›)
          (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
        dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, ↓reduceIte] at hp1
        rwa [hCutIncNat] at hp1
      | 0 | 1 | 2 | 3 | _ + 9 => omega
  | 4 =>
    have hK : kindBv = 4#64 := BitVec.eq_of_toNat_eq hKN
    sop_fire
    have hSTLt4 : sTag.toNat < 4 := by simpa using ‹decide (sTag.toNat < 4) = true›
    unfold memoOk decodeHolMRow
    dsimp only [normalizeMemoEnv]
    rw [hKN]; dsimp only [↓reduceIte, true_or]
    match hST : sTag.toNat with
    | 0 =>
      have hSTBv : sTag = 0#64 := BitVec.eq_of_toNat_eq hST
      sop_fire
      rw [vS.1 hSTBv]; dsimp only
      let eid := (envBv &&& 0x3FFFFFFF#64).toNat
      have hEid30 : eid < 2 ^ 30 := by
        dsimp only [eid]; rw [BitVec.toNat_and, show (0x3FFFFFFF#64 : BitVec 64).toNat = 2 ^ 30 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod]; omega
      have hSA32 : sA.toNat < 2 ^ 32 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := (mem rS).1.isLt; omega
      have hQKeyEq : (((muxVal64 _ srcBv sA) &&& 0xFFFFFFFF#64) |||
          (((envBv &&& 0x3FFFFFFF#64) ||| (0x40000000#64 ||| muxVal64 _ 0x80000000#64 0#64)) <<< 32)) =
          encodeHolEnvKey64 false eid sA.toNat := by
        unfold encodeHolEnvKey64 muxVal64
        dsimp only [eid]
        rw [bv64_ofNat_toNat, bv64_ofNat_toNat]
        have hSALo : (sA &&& 0xFFFFFFFF#64) = sA := by
          rw [← bv64_ofNat_toNat (sA &&& 0xFFFFFFFF#64), BitVec.toNat_and,
              show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
              Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hSA32, bv64_ofNat_toNat]
        simp [hK, maskOf_getLsbD_zero, hSALo]
      let eIdxBv := envLookWord &&& 0xFFFFFFFF#64
      have hEIdxBv : BitVec.ofNat 64 eIdxBv.toNat = eIdxBv := bv64_ofNat_toNat _
      by_cases hHit : (envLookWord >>> 32) = 0#64
      · -- Miss:
        sop_fire; sop_prune_lets
        have hE1Lt : (eIdxBv + 1#64).toNat < ((mem (bundlePtr + 13#64)).2 >>> 48).toNat := ‹_›
        have hNEnv16 : ((mem (bundlePtr + 13#64)).2 >>> 48).toNat < 65536 := by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := (mem (bundlePtr + 13#64)).2.isLt; omega
        have hEIdxLt16 : eIdxBv.toNat < 65536 := by
          have : eIdxBv.toNat < 2 ^ 32 := by
            rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
                Nat.and_two_pow_sub_one_eq_mod]; omega
          have hAdd : (eIdxBv + 1#64).toNat = eIdxBv.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide]; exact Nat.mod_eq_of_lt (by omega)
          omega
        have hE1Nat : (eIdxBv + 1#64).toNat = eIdxBv.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide]; exact Nat.mod_eq_of_lt (by omega)
        have hE1Bv : BitVec.ofNat 64 (eIdxBv.toNat + 1) = eIdxBv + 1#64 := by rw [← hE1Nat, bv64_ofNat_toNat]
        have hMiss := envTableSorted_lookTy_miss (tbExt := tbExt) hEnvSort hEid30 hSA32
          (eIdx := eIdxBv.toNat) (by rwa [← hE1Nat])
          (by rw [hEIdxBv, ← hQKeyEq]; simpa [hK, hSTBv] using ‹(if _ then (mem (mem (_ + eIdxBv)).2).1 else 0#64).toNat < _›)
          (by rw [hE1Bv, ← hQKeyEq]; simpa [hK, hSTBv, hHit] using ‹_ < (if _ then (mem (mem (_ + (eIdxBv + 1#64))).2).1 else 0#64).toNat›)
        change (match lookTy W eid sA.toNat with | some p => dstBv.toNat == p.2 | none => dstBv.toNat == srcBv.toNat) = true
        rw [hMiss]; simp [congrArg BitVec.toNat ‹dstBv = srcBv›]
      · -- Hit:
        sop_fire; sop_prune_lets
        have hELt : eIdxBv.toNat < ((mem (bundlePtr + 13#64)).2 >>> 48).toNat := ‹_›
        have hHitEq := envTableSorted_lookTy_hit (tbExt := tbExt) hEnvSort hEid30 hSA32 hELt
          (vLo := (mem (mem ((mem (bundlePtr + 3#64)).2 + eIdxBv)).2).2)
          (by rw [hEIdxBv, ← hQKeyEq]; simpa [hK, hSTBv] using ‹(if _ then (mem (mem (_ + eIdxBv)).2).1 else 0#64) = _›)
          (by rw [hEIdxBv])
        change (match lookTy W eid sA.toNat with | some p => dstBv.toNat == p.2 | none => dstBv.toNat == srcBv.toNat) = true
        rw [hHitEq]; dsimp only
        have hDstV : dstBv = (mem (mem ((mem (bundlePtr + 3#64)).2 + eIdxBv)).2).2 := by
          simpa [hK, hSTBv] using ‹dstBv = (if _ then (mem (mem (_ + eIdxBv)).2).2 else 0#64)›
        simp [congrArg BitVec.toNat hDstV]
    | 1 =>
      have hSTBv : sTag = 1#64 := BitVec.eq_of_toNat_eq hST
      sop_fire; sop_prune_lets
      rw [vS.2.1 hSTBv]; simp [congrArg BitVec.toNat ‹dstBv = srcBv›]
    | 2 =>
      have hSTBv : sTag = 2#64 := BitVec.eq_of_toNat_eq hST
      sop_fire; sop_fire; sop_prune_lets
      rw [vS.2.2.1 hSTBv, vD.2.2.1 ‹dTag = 2#64›]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 4#64›) (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
      dsimp only [normalizeMemoEnv, ↓reduceIte, true_or] at hp1
      have hDB : dB.toNat = dstAt W m1Bv.toNat := by rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
      simp [hp1, hDB, congrArg BitVec.toNat ‹dA = sA›]
    | 3 =>
      have hSTBv : sTag = 3#64 := BitVec.eq_of_toNat_eq hST
      sop_fire; sop_fire; sop_prune_lets
      rw [vS.2.2.2.1 hSTBv, vD.2.2.2.1 ‹dTag = 3#64›]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 4#64›) (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
      obtain ⟨hp2, hd2⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 4#64›) (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = sC›) (by simpa [readHash4] using ‹_ = envBv›)
      dsimp only [normalizeMemoEnv, ↓reduceIte, true_or] at hp1 hp2
      have hDB : dB.toNat = dstAt W m1Bv.toNat := by rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
      have hDC : dC.toNat = dstAt W m2Bv.toNat := by rw [hd2]; simpa [readHash4] using congrArg BitVec.toNat ‹dC = _›
      simp [hp1, hp2, hDB, hDC, congrArg BitVec.toNat ‹dA = sA›]
    | _ + 4 => omega
  | 5 =>
    have hK : kindBv = 5#64 := BitVec.eq_of_toNat_eq hKN
    sop_fire
    have hSTmB : 4 ≤ sTag.toNat ∧ sTag.toNat < 9 := by
      have h := ‹(decide (4 ≤ sTag.toNat) && decide (sTag.toNat < 9)) = true›
      simpa using h
    unfold memoOk decodeHolMRow
    dsimp only [normalizeMemoEnv]
    rw [hKN]; dsimp only [reduceCtorEq, true_or, or_true, ↓reduceIte]
    match hST : sTag.toNat with
    | 4 =>
      have hSTBv : sTag = 4#64 := BitVec.eq_of_toNat_eq hST
      sop_fire; sop_fire; sop_prune_lets
      rw [vS.2.2.2.2.1 hSTBv, vD.2.2.2.2.1 (‹dTag = sTag›.trans hSTBv)]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 4#64›) (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
      dsimp only [normalizeMemoEnv, ↓reduceIte, true_or] at hp1
      have hDB : dB.toNat = dstAt W m1Bv.toNat := by rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
      simp [hp1, hDB, congrArg BitVec.toNat ‹dA = sA›]
    | 5 =>
      have hSTBv : sTag = 5#64 := BitVec.eq_of_toNat_eq hST
      sop_fire; sop_fire; sop_prune_lets
      rw [vS.2.2.2.2.2.1 hSTBv, vD.2.2.2.2.2.1 (‹dTag = sTag›.trans hSTBv)]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 4#64›) (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
      dsimp only [normalizeMemoEnv, ↓reduceIte, true_or] at hp1
      have hDB : dB.toNat = dstAt W m1Bv.toNat := by rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
      simp [hp1, hDB, congrArg BitVec.toNat ‹dA = sA›]
    | 6 =>
      have hSTBv : sTag = 6#64 := BitVec.eq_of_toNat_eq hST
      sop_fire; sop_fire; sop_prune_lets
      rw [vS.2.2.2.2.2.2.1 hSTBv, vD.2.2.2.2.2.2.1 (‹dTag = sTag›.trans hSTBv)]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 4#64›) (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
      dsimp only [normalizeMemoEnv, ↓reduceIte, true_or] at hp1
      have hDB : dB.toNat = dstAt W m1Bv.toNat := by rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
      simp [hp1, hDB, congrArg BitVec.toNat ‹dA = sA›]
    | 7 =>
      have hSTBv : sTag = 7#64 := BitVec.eq_of_toNat_eq hST
      sop_fire; sop_fire; sop_prune_lets
      rw [vS.2.2.2.2.2.2.2.1 hSTBv, vD.2.2.2.2.2.2.2.1 ‹dTag = 7#64›]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 5#64›) (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = sA›) (by simpa [readHash4] using ‹_ = envBv›)
      obtain ⟨hp2, hd2⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 5#64›) (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
      obtain ⟨hp3, hd3⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m3Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 4#64›) (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = sC›) (by simpa [readHash4] using ‹_ = envBv›)
      dsimp only [normalizeMemoEnv, reduceCtorEq, true_or, or_true, ↓reduceIte] at hp1 hp2 hp3
      have hDA : dA.toNat = dstAt W m1Bv.toNat := by rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dA = _›
      have hDB : dB.toNat = dstAt W m2Bv.toNat := by rw [hd2]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
      have hDC : dC.toNat = dstAt W m3Bv.toNat := by rw [hd3]; simpa [readHash4] using congrArg BitVec.toNat ‹dC = _›
      simp [hp1, hp2, hp3, hDA, hDB, hDC]
    | 8 =>
      have hSTBv : sTag = 8#64 := BitVec.eq_of_toNat_eq hST
      sop_fire; sop_fire; sop_prune_lets
      rw [vS.2.2.2.2.2.2.2.2.1 hSTBv, vD.2.2.2.2.2.2.2.2.1 ‹dTag = 8#64›]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 4#64›) (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = sA›) (by simpa [readHash4] using ‹_ = envBv›)
      obtain ⟨hp2, hd2⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 5#64›) (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
      obtain ⟨hp3, hd3⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m3Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 4#64›) (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = sC›) (by simpa [readHash4] using ‹_ = envBv›)
      dsimp only [normalizeMemoEnv, reduceCtorEq, true_or, or_true, ↓reduceIte] at hp1 hp2 hp3
      have hDA : dA.toNat = dstAt W m1Bv.toNat := by rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dA = _›
      have hDB : dB.toNat = dstAt W m2Bv.toNat := by rw [hd2]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
      have hDC : dC.toNat = dstAt W m3Bv.toNat := by rw [hd3]; simpa [readHash4] using congrArg BitVec.toNat ‹dC = _›
      simp [hp1, hp2, hp3, hDA, hDB, hDC]
    | 0 | 1 | 2 | 3 | _ + 9 => omega
  | 6 =>
    have hK : kindBv = 6#64 := BitVec.eq_of_toNat_eq hKN
    sop_fire
    have hSTmB : 4 ≤ sTag.toNat ∧ sTag.toNat < 9 := by
      have h := ‹(decide (4 ≤ sTag.toNat) && decide (sTag.toNat < 9)) = true›
      simpa using h
    unfold memoOk decodeHolMRow
    dsimp only [normalizeMemoEnv]
    rw [hKN]; dsimp only [reduceCtorEq, true_or, or_true, ↓reduceIte]
    match hST : sTag.toNat with
    | 4 =>
      have hSTBv : sTag = 4#64 := BitVec.eq_of_toNat_eq hST
      sop_fire; sop_prune_lets
      rw [vS.2.2.2.2.1 hSTBv]; simp [congrArg BitVec.toNat ‹dstBv = srcBv›]
    | 5 =>
      have hSTBv : sTag = 5#64 := BitVec.eq_of_toNat_eq hST
      sop_fire
      have hViewFv := vS.2.2.2.2.2.1 hSTBv
      rw [hViewFv]; dsimp only
      let eid := (envBv &&& 0x3FFFFFFF#64).toNat
      have hEid30 : eid < 2 ^ 30 := by
        dsimp only [eid]; rw [BitVec.toNat_and, show (0x3FFFFFFF#64 : BitVec 64).toNat = 2 ^ 30 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod]; omega
      have hSrcAr : srcBv.toNat < ar.length := by rwa [extractHolArena_length]
      have hQKeyEq : (((muxVal64 _ srcBv sA) &&& 0xFFFFFFFF#64) |||
          (((envBv &&& 0x3FFFFFFF#64) ||| (0x40000000#64 ||| muxVal64 _ 0x80000000#64 0#64)) <<< 32)) =
          encodeHolEnvKey64 true eid srcBv.toNat := by
        unfold encodeHolEnvKey64 muxVal64
        dsimp only [eid]
        rw [bv64_ofNat_toNat, bv64_ofNat_toNat]
        simp [hK, hSTBv, maskOf_getLsbD_zero]
      let eIdxBv := envLookWord &&& 0xFFFFFFFF#64
      have hEIdxBv : BitVec.ofNat 64 eIdxBv.toNat = eIdxBv := bv64_ofNat_toNat _
      by_cases hHit : (envLookWord >>> 32) = 0#64
      · sop_fire; sop_prune_lets
        have hE1Lt : (eIdxBv + 1#64).toNat < ((mem (bundlePtr + 13#64)).2 >>> 48).toNat := ‹_›
        have hNEnv16 : ((mem (bundlePtr + 13#64)).2 >>> 48).toNat < 65536 := by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := (mem (bundlePtr + 13#64)).2.isLt; omega
        have hEIdxLt32 : eIdxBv.toNat < 2 ^ 32 := by
          rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
              Nat.and_two_pow_sub_one_eq_mod]; omega
        have hE1Nat : (eIdxBv + 1#64).toNat = eIdxBv.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide]; exact Nat.mod_eq_of_lt (by omega)
        have hE1Bv : BitVec.ofNat 64 (eIdxBv.toNat + 1) = eIdxBv + 1#64 := by rw [← hE1Nat, bv64_ofNat_toNat]
        have hMiss := envTableSorted_lookFv_miss (tbExt := tbExt) hEnvSort hTablesOk hEid30 hSrcAr hViewFv
          (eIdx := eIdxBv.toNat) (by rwa [← hE1Nat])
          (by rw [hEIdxBv, ← hQKeyEq]; simpa [hK, hSTBv] using ‹(if _ then (mem (mem (_ + eIdxBv)).2).1 else 0#64).toNat < _›)
          (by rw [hE1Bv, ← hQKeyEq]; simpa [hK, hSTBv, hHit] using ‹_ < (if _ then (mem (mem (_ + (eIdxBv + 1#64))).2).1 else 0#64).toNat›)
        change (match lookFv W eid sA.toNat sB.toNat with | some p => dstBv.toNat == p.2 | none => dstBv.toNat == srcBv.toNat) = true
        rw [hMiss]; simp [congrArg BitVec.toNat ‹dstBv = srcBv›]
      · sop_fire; sop_prune_lets
        have hELt : eIdxBv.toNat < ((mem (bundlePtr + 13#64)).2 >>> 48).toNat := ‹_›
        have hHitEq := envTableSorted_lookFv_hit (tbExt := tbExt) hEnvSort hTablesOk hEid30 hSrcAr hViewFv hELt
          (vLo := (mem (mem ((mem (bundlePtr + 3#64)).2 + eIdxBv)).2).2)
          (by rw [hEIdxBv, ← hQKeyEq]; simpa [hK, hSTBv] using ‹(if _ then (mem (mem (_ + eIdxBv)).2).1 else 0#64) = _›)
          (by rw [hEIdxBv])
        change (match lookFv W eid sA.toNat sB.toNat with | some p => dstBv.toNat == p.2 | none => dstBv.toNat == srcBv.toNat) = true
        rw [hHitEq]; dsimp only
        have hDstV : dstBv = (mem (mem ((mem (bundlePtr + 3#64)).2 + eIdxBv)).2).2 := by
          simpa [hK, hSTBv] using ‹dstBv = (if _ then (mem (mem (_ + eIdxBv)).2).2 else 0#64)›
        simp [congrArg BitVec.toNat hDstV]
    | 6 =>
      have hSTBv : sTag = 6#64 := BitVec.eq_of_toNat_eq hST
      sop_fire; sop_prune_lets
      rw [vS.2.2.2.2.2.2.1 hSTBv]; simp [congrArg BitVec.toNat ‹dstBv = srcBv›]
    | 7 =>
      have hSTBv : sTag = 7#64 := BitVec.eq_of_toNat_eq hST
      sop_fire; sop_fire; sop_prune_lets
      rw [vS.2.2.2.2.2.2.2.1 hSTBv, vD.2.2.2.2.2.2.2.1 ‹dTag = 7#64›]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 6#64›) (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = sA›) (by simpa [readHash4] using ‹_ = envBv›)
      obtain ⟨hp2, hd2⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 6#64›) (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
      dsimp only [normalizeMemoEnv, reduceCtorEq, true_or, or_true, ↓reduceIte] at hp1 hp2
      have hDA : dA.toNat = dstAt W m1Bv.toNat := by rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dA = _›
      have hDB : dB.toNat = dstAt W m2Bv.toNat := by rw [hd2]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
      simp [hp1, hp2, hDA, hDB, congrArg BitVec.toNat ‹dC = sC›]
    | 8 =>
      have hSTBv : sTag = 8#64 := BitVec.eq_of_toNat_eq hST
      sop_fire; sop_fire; sop_prune_lets
      rw [vS.2.2.2.2.2.2.2.2.1 hSTBv, vD.2.2.2.2.2.2.2.2.1 ‹dTag = 8#64›]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 6#64›) (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
      dsimp only [normalizeMemoEnv, reduceCtorEq, true_or, or_true, ↓reduceIte] at hp1
      have hDB : dB.toNat = dstAt W m1Bv.toNat := by rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
      simp [hp1, hDB, congrArg BitVec.toNat ‹dA = sA›, congrArg BitVec.toNat ‹dC = sC›]
    | 0 | 1 | 2 | 3 | _ + 9 => omega
  | 7 =>
    have hK : kindBv = 7#64 := BitVec.eq_of_toNat_eq hKN
    sop_fire
    have hSTBv : sTag = 10#64 := by simpa using ‹decide (sTag = 10#64) = true›
    unfold memoOk decodeHolMRow
    dsimp only [normalizeMemoEnv]
    rw [hKN]; dsimp only [reduceCtorEq, or_self, ↓reduceIte]
    change (match viewAt ar srcBv.toNat with | .hcons hd tl => _ | _ => false) = true
    rw [vS.2.2.2.2.2.2.2.2.2.2 hSTBv]; dsimp only
    by_cases hEqSA : envBv = sA
    · simp [congrArg BitVec.toNat hEqSA]
    · sop_fire; sop_fire; sop_prune_lets
      obtain ⟨hp1, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 7#64›) (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
      dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, ↓reduceIte] at hp1
      simp [hp1]
  | 8 =>
    have hK : kindBv = 8#64 := BitVec.eq_of_toNat_eq hKN
    sop_fire
    have hListTag : sTag = 9#64 ∨ sTag = 10#64 := by
      have h := ‹(decide (sTag = 9#64) || decide (sTag = 10#64)) = true›
      simpa [Bool.or_eq_true, decide_eq_true_eq] using h
    unfold memoOk decodeHolMRow
    dsimp only [normalizeMemoEnv]
    rw [hKN]; dsimp only [reduceCtorEq, or_self, ↓reduceIte]
    change (match viewAt ar srcBv.toNat with | .hnil => true | .hcons hd tl => _ | _ => false) = true
    rcases hListTag with h9 | h10
    · rw [vS.2.2.2.2.2.2.2.2.2.1 h9]
    · rw [vS.2.2.2.2.2.2.2.2.2.2 h10]; dsimp only
      sop_fire; sop_fire
      have hSA32 : sA.toNat < 2 ^ 32 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := (mem rS).1.isLt; omega
      have hSA1Nat : (sA + 1#64).toNat = sA.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide]; exact Nat.mod_eq_of_lt (by omega)
      by_cases hSkip : cutBv ≠ 0#64 ∧ sA + 1#64 = cutBv
      · sop_prune_lets
        obtain ⟨hp2, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
          (by simpa [readHash4] using ‹_ = 8#64›) (by simpa [readHash4] using ‹_ = cutBv›)
          (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
        dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, ↓reduceIte] at hp2
        have hCutNe0 : cutBv.toNat ≠ 0 := fun hz => hSkip.1 (BitVec.eq_of_toNat_eq hz)
        have hSAEq : sA.toNat = cutBv.toNat - 1 := by
          have := congrArg BitVec.toNat hSkip.2; rw [hSA1Nat] at this; omega
        simp [hCutNe0, hSAEq, hp2]
      · by_cases hC0 : cutBv = 0#64
        · sop_fire; sop_fire; sop_prune_lets
          obtain ⟨hp1, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
            (by simpa [readHash4] using ‹_ = 7#64›) (by simpa [readHash4] using ‹_ = 0#64›)
            (by simpa [readHash4] using ‹_ = envBv›) (by simpa [readHash4] using ‹_ = sA›)
          obtain ⟨hp2, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
            (by simpa [readHash4] using ‹_ = 8#64›) (by simpa [readHash4] using ‹_ = 0#64›)
            (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
          dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, ↓reduceIte] at hp1 hp2
          simp [hC0, hp1, hp2]
        · have hNe1 : sA + 1#64 ≠ cutBv := fun h => hSkip ⟨hC0, h⟩
          sop_fire; sop_fire; sop_prune_lets
          obtain ⟨hp1, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
            (by simpa [readHash4] using ‹_ = 7#64›) (by simpa [readHash4] using ‹_ = 0#64›)
            (by simpa [readHash4] using ‹_ = envBv›) (by simpa [readHash4] using ‹_ = sA›)
          obtain ⟨hp2, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
            (by simpa [readHash4] using ‹_ = 8#64›) (by simpa [readHash4] using ‹_ = cutBv›)
            (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
          dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, ↓reduceIte] at hp1 hp2
          simp [hp1, hp2]
  | 9 =>
    have hK : kindBv = 9#64 := BitVec.eq_of_toNat_eq hKN
    sop_fire
    have hListTag : sTag = 9#64 ∨ sTag = 10#64 := by
      have h := ‹(decide (sTag = 9#64) || decide (sTag = 10#64)) = true›
      simpa [Bool.or_eq_true, decide_eq_true_eq] using h
    unfold memoOk decodeHolMRow
    dsimp only [normalizeMemoEnv]
    rw [hKN]; dsimp only [reduceCtorEq, or_self, ↓reduceIte]
    change (match viewAt ar srcBv.toNat with | .hnil => true | .hcons hd tl => _ | _ => false) = true
    rcases hListTag with h9 | h10
    · rw [vS.2.2.2.2.2.2.2.2.2.1 h9]
    · rw [vS.2.2.2.2.2.2.2.2.2.2 h10]
      sop_fire; sop_fire; sop_prune_lets
      obtain ⟨hp1, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 2#64›) (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = sA›) (by simpa [readHash4] using ‹_ = envBv›)
      obtain ⟨hp2, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 9#64›) (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
      dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, ↓reduceIte] at hp1 hp2
      simp [hp1, hp2]
  | 10 =>
    have hK : kindBv = 10#64 := BitVec.eq_of_toNat_eq hKN
    sop_fire
    have hListTag : sTag = 9#64 ∨ sTag = 10#64 := by
      have h := ‹(decide (sTag = 9#64) || decide (sTag = 10#64)) = true›
      simpa [Bool.or_eq_true, decide_eq_true_eq] using h
    unfold memoOk decodeHolMRow
    dsimp only [normalizeMemoEnv]
    rw [hKN]; dsimp only [reduceCtorEq, or_true, ↓reduceIte]
    change (match viewAt ar srcBv.toNat with | .hnil => true | .hcons hd tl => _ | _ => false) = true
    rcases hListTag with h9 | h10
    · rw [vS.2.2.2.2.2.2.2.2.2.1 h9]
    · rw [vS.2.2.2.2.2.2.2.2.2.2 h10]
      sop_fire; sop_fire; sop_prune_lets
      let subKBv : BitVec 64 := if cutBv = 0#64 then 6#64 else 5#64
      have hMuxSubK : muxVal64 (isZeroMask64 cutBv) 6#64 5#64 = subKBv := by
        unfold muxVal64 isZeroMask64; rw [maskOf_getLsbD_zero]; by_cases hc : cutBv = 0#64 <;> simp [subKBv, hc]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (expK := subKBv)
        (by simpa [readHash4, hMuxSubK] using ‹_ = muxVal64 (isZeroMask64 cutBv) 6#64 5#64›)
        (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = sA›)
        (by simpa [readHash4] using ‹_ = envBv›)
      obtain ⟨hp2, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 7#64›) (by simpa [readHash4] using ‹_ = 0#64›)
        (by simpa [readHash4] using ‹_ = dstBv›)
        (by simpa [readHash4] using (rfl : _ = _))
      obtain ⟨hp3, hd3⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m3Bv.toNat < myIdx›
        (by simpa [readHash4] using ‹_ = 10#64›) (by simpa [readHash4] using ‹_ = cutBv›)
        (by simpa [readHash4] using ‹_ = sB›) (by simpa [readHash4] using ‹_ = envBv›)
      have hSubKNat : subKBv.toNat = (if cutBv.toNat = 0 then 6 else 5) := by
        by_cases hc : cutBv = 0#64
        · subst hc; rfl
        · have hcN : cutBv.toNat ≠ 0 := fun hz => hc (BitVec.eq_of_toNat_eq hz)
          simp [subKBv, hc, hcN]
      have hSubKEnv : normalizeMemoEnv subKBv.toNat envBv = (envBv &&& 0x3FFFFFFF#64).toNat := by
        by_cases hc : cutBv = 0#64 <;> simp [subKBv, hc, normalizeMemoEnv]
      dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, or_true, ↓reduceIte] at hp2 hp3
      rw [hSubKEnv, hSubKNat] at hp1
      rw [← hd1] at hp2
      have hD3Eq : dstAt W m3Bv.toNat = dstBv.toNat := by
        rw [hd3]; simpa [readHash4] using congrArg BitVec.toNat ‹_ = dstBv›
      simp [hp1, hp2, hp3, hD3Eq]
  | _ + 11 => omega





open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkHol

/-- `R_7 (HOL): zhStepSrc` satisfies its `StepEntryCert` contract (`PanZk.ZkHol.stepOk` across all 11 rules `0..10`

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zhMemoSrc_satisfies
