import PanZk.ZkLean.ZkHolRegionsCore

/-!
# `PanZk.ZkLean.ZkHolRegionsNode`: `R_4: zhNodeSrc` Semantic Hash & Arena Node Soundness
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

private theorem maxU_toNat (x y : BitVec 64) :
    (muxVal64 (ltuMask64 x y) y x).toNat = max x.toNat y.toNat := by
  unfold muxVal64 ltuMask64
  rw [maskOf_getLsbD_zero]
  by_cases h : x.toNat < y.toNat
  · simp [h]; omega
  · simp [h]; omega

private theorem sub1Sat_toNat (x : BitVec 64) (hx : x.toNat < 65536) :
    (muxVal64 (neZeroMask64 x) (x - 1#64) 0#64).toNat = x.toNat - 1 := by
  by_cases hz : x = 0#64
  · subst hz; rfl
  · have hPos : 0 < x.toNat := by
      by_cases h0 : x.toNat = 0
      · exact absurd (BitVec.eq_of_toNat_eq h0) hz
      · omega
    have hm : (neZeroMask64 x).getLsbD 0 = true := by
      simp only [neZeroMask64, maskOf_getLsbD_zero]; exact decide_eq_true hz
    simp only [muxVal64, hm, ↓reduceIte, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

/-- The kernel reads the region's constants as literals. -/
private theorem domHolSem_lit : domHolSem = 6505536850969840945#64 := by decide

/-- `R_4 (HOL): zhNodeSrc` satisfies its `NodeEntryCert` contract (`rowOk`, `NodeCanonicalFields`,
`NodeSemHashStep`, and `absCovered` witness). -/
theorem zhNodeSrc_satisfies (H : Sponge64) (QRun : Block64 → Prop) :
    RegionSatisfiesContract zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun) zhNodeSrc := by
  refine regionSatisfiesContract_of_opsBWP0 zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun)
    zhNodeSrc (by decide +kernel) (by decide +kernel) ?_
  intro mem itemPtr bundlePtr fuelIn
  sop_bvcgen (kernel)
  sop_norm_traps
  simp only [zkHolContracts, show zhNodeSrc.regionId = 4 by decide +kernel]
  -- Extract the 3 allocations at the end of `zhNodeSrc` (`hdrOut`, `semOut`, `ret`):
  have hRetPair : mem _ = (_, _) := ‹mem _ = (_, _)›
  refine ⟨_, _, hRetPair, ?_, ?_⟩
  · -- `hdrOut` holds `(w0, w1, 0#64, 0#64)`:
    obtain ⟨h0, h1⟩ := ‹mem _ = ((mem itemPtr).2, (mem (itemPtr ^^^ 1#64)).1) ∧ _›
    exact readHash4_of_alloc h0 h1
  · intro hTab0 hTab2 hIdxLt
    let ar := extractHolArena mem bundlePtr
    let semAt := extractHolSemAt mem bundlePtr
    let w0 := (mem itemPtr).2
    let w1 := (mem (itemPtr ^^^ 1#64)).1
    let myIdxBv := (mem itemPtr).1 &&& 0xFFFFFFFF#64
    have hArLen : ar.length = ((mem (bundlePtr + 13#64)).2 &&& 0xFFFFF#64).toNat :=
      extractHolArena_length mem bundlePtr
    have hMyLtNA : myIdxBv.toNat < ((mem (bundlePtr + 13#64)).2 &&& 0xFFFFF#64).toNat := by
      rwa [← hArLen]
    have hMyBv : BitVec.ofNat 64 myIdxBv.toNat = myIdxBv := bv64_ofNat_toNat _
    let tabPtr := (mem ((mem (bundlePtr + 2#64)).1 + BitVec.ofNat 64 myIdxBv.toNat)).2
    have hTabW0 : (mem tabPtr).1 = w0 := congrArg Prod.fst hTab0
    have hTabW1 : (mem tabPtr).2 = w1 := congrArg (·.2.1) hTab0
    have hPad0 : ((w0 >>> 24) &&& 0xFF#64) = 0#64 := ‹_›
    have hOkTag : (w0 &&& 0xFF#64).toNat < 11 := by
      have h : ((decide ((w0 &&& 0xFF#64).toNat < 4) || (decide (4 ≤ (w0 &&& 0xFF#64).toNat) &&
          decide ((w0 &&& 0xFF#64).toNat < 9))) ||
          (decide ((w0 &&& 0xFF#64) = 9#64) || decide ((w0 &&& 0xFF#64) = 10#64))) = true := ‹_›
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with (h | ⟨_, h⟩) | (h | h)
      · omega
      · omega
      · rw [h]; decide
      · rw [h]; decide
    have hItem : (readHash4 mem itemPtr).1 = (mem itemPtr).1 := rfl
    simp only [hItem] at hTab2 ⊢
    rw [hTabW0, hTabW1]
    have df := decodeHolNode_fields w0 w1
    have hTabW0' : (mem (mem ((mem (bundlePtr + 2#64)).1 + myIdxBv)).2).1 = w0 := by
      rw [← hMyBv]; exact hTabW0
    have hTabW1' : (mem (mem ((mem (bundlePtr + 2#64)).1 + myIdxBv)).2).2 = w1 := by
      rw [← hMyBv]; exact hTabW1
    have hViewMy : viewAt ar myIdxBv.toNat = (decodeHolNode w0 w1).view := by
      rw [← hTabW0', ← hTabW1']; exact (viewAt_extractHolArena hMyLtNA).1
    have hRngMy : rngAt ar myIdxBv.toNat = ((w0 >>> 8) &&& 0xFFFF#64).toNat := by
      rw [← hTabW0']; exact (viewAt_extractHolArena hMyLtNA).2
    have ha32 : (w0 >>> 32).toNat < 2 ^ 32 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := w0.isLt; omega
    have hb32 : (w1 &&& 0xFFFFFFFF#64).toNat < 2 ^ 32 := by
      rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod]; omega
    have hc32 : (w1 >>> 32).toNat < 2 ^ 32 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := w1.isLt; omega
    match hTagN : (w0 &&& 0xFF#64).toNat with
    | 0 =>
      have hTag : (w0 &&& 0xFF#64) = 0#64 := BitVec.eq_of_toNat_eq hTagN
      have hT13 : v13 = 0#64 := hTag
      have hG4 : decide (v13.toNat < (4#64).toNat) = true :=
        (congrArg (fun x : BitVec 64 => decide (x.toNat < (4#64).toNat)) hT13).trans rfl
      have hG4' : decide ((4#64).toNat ≤ v13.toNat) = false :=
        (congrArg (fun x : BitVec 64 => decide ((4#64).toNat ≤ x.toNat)) hT13).trans rfl
      have hG9 : decide (v13.toNat < (9#64).toNat) = true :=
        (congrArg (fun x : BitVec 64 => decide (x.toNat < (9#64).toNat)) hT13).trans rfl
      sop_fire; sop_elim_hashes; sop_prune_wires
      have hTk : (mem itemPtr).2 &&& 0xFF#64 = 0#64 := hTag
      simp (config := { decide := true }) only [hTk, isZeroMask64, ltuMask64, neZeroMask64, muxVal64,
        maskOf_getLsbD_zero, maskOf_getElem_zero, BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_not, ↓reduceIte] at *
      have hView0 : viewAt ar myIdxBv.toNat = .tyvar (w0 >>> 32).toNat := by
        rw [hViewMy]; unfold Node.view; rw [df.1, hTagN, df.2.2.1]; rfl
      refine ⟨hPad0, ⟨by omega, fun h => by omega, fun _ => by rw [df.2.2.2.1, ‹(w1 &&& 0xFFFFFFFF#64) = 0#64›]; rfl,
        fun _ => by rw [df.2.2.2.2, ‹(w1 >>> 32) = 0#64›]; rfl,
        fun _ => by rw [df.2.1, ‹((w0 >>> 8) &&& 0xFFFF#64) = 0#64›]; rfl⟩, ?_, ?_⟩
      · unfold NodeSemHashStep; rw [hView0]
        refine ⟨ha32, ?_⟩
        rw [bv64_ofNat_toNat]
        unfold extractHolSemAt; dsimp only
        rw [hTab2]; simp_all (config := { decide := true, zetaDelta := true }) only [domHolSem_lit, readHash4, hashPair, hashPairBlock, muxVal64, isZeroMask64,
          ltuMask64, neZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero, decide_true,
          decide_false, ↓reduceIte, reduceCtorEq, Prod.mk.injEq, and_self]
      · intro _ tbExt _ hStrs; refine ⟨?_, by rw [hView0]; trivial⟩
        unfold rowOk; rw [hView0]; simp only [decide_eq_true_eq]
        have : (w0 >>> 32).toNat < (mem (bundlePtr + 12#64)).2.toNat := ‹_›
        omega
    | 1 =>
      have hTag : (w0 &&& 0xFF#64) = 1#64 := BitVec.eq_of_toNat_eq hTagN
      have hT13 : v13 = 1#64 := hTag
      have hG4 : decide (v13.toNat < (4#64).toNat) = true :=
        (congrArg (fun x : BitVec 64 => decide (x.toNat < (4#64).toNat)) hT13).trans rfl
      have hG4' : decide ((4#64).toNat ≤ v13.toNat) = false :=
        (congrArg (fun x : BitVec 64 => decide ((4#64).toNat ≤ x.toNat)) hT13).trans rfl
      have hG9 : decide (v13.toNat < (9#64).toNat) = true :=
        (congrArg (fun x : BitVec 64 => decide (x.toNat < (9#64).toNat)) hT13).trans rfl
      sop_fire; sop_elim_hashes; sop_prune_wires
      have hTk : (mem itemPtr).2 &&& 0xFF#64 = 1#64 := hTag
      simp (config := { decide := true }) only [hTk, isZeroMask64, ltuMask64, neZeroMask64, muxVal64,
        maskOf_getLsbD_zero, maskOf_getElem_zero, BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_not, ↓reduceIte] at *
      have hView1 : viewAt ar myIdxBv.toNat = .tyop0 (w0 >>> 32).toNat := by
        rw [hViewMy]; unfold Node.view; rw [df.1, hTagN, df.2.2.1]; rfl
      refine ⟨hPad0, ⟨by omega, fun h => by omega, fun _ => by rw [df.2.2.2.1, ‹(w1 &&& 0xFFFFFFFF#64) = 0#64›]; rfl,
        fun _ => by rw [df.2.2.2.2, ‹(w1 >>> 32) = 0#64›]; rfl,
        fun _ => by rw [df.2.1, ‹((w0 >>> 8) &&& 0xFFFF#64) = 0#64›]; rfl⟩, ?_, ?_⟩
      · unfold NodeSemHashStep; rw [hView1]
        refine ⟨ha32, ?_⟩
        rw [bv64_ofNat_toNat]
        unfold extractHolSemAt; dsimp only
        rw [hTab2]; simp_all (config := { decide := true, zetaDelta := true }) only [domHolSem_lit, readHash4, hashPair, hashPairBlock, muxVal64, isZeroMask64,
          ltuMask64, neZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero, decide_true,
          decide_false, ↓reduceIte, reduceCtorEq, Prod.mk.injEq, and_self]
      · intro _ tbExt hNames _; refine ⟨?_, by rw [hView1]; trivial⟩
        unfold rowOk; rw [hView1]; simp only [decide_eq_true_eq]
        have : (w0 >>> 32).toNat < (mem (bundlePtr + 12#64)).1.toNat := ‹_›
        omega
    | 2 =>
      have hTag : (w0 &&& 0xFF#64) = 2#64 := BitVec.eq_of_toNat_eq hTagN
      have hT13 : v13 = 2#64 := hTag
      have hG4 : decide (v13.toNat < (4#64).toNat) = true :=
        (congrArg (fun x : BitVec 64 => decide (x.toNat < (4#64).toNat)) hT13).trans rfl
      have hG4' : decide ((4#64).toNat ≤ v13.toNat) = false :=
        (congrArg (fun x : BitVec 64 => decide ((4#64).toNat ≤ x.toNat)) hT13).trans rfl
      have hG9 : decide (v13.toNat < (9#64).toNat) = true :=
        (congrArg (fun x : BitVec 64 => decide (x.toNat < (9#64).toNat)) hT13).trans rfl
      sop_fire; sop_elim_hashes; sop_prune_wires
      have hTk : (mem itemPtr).2 &&& 0xFF#64 = 2#64 := hTag
      simp (config := { decide := true }) only [hTk, isZeroMask64, ltuMask64, neZeroMask64, muxVal64,
        maskOf_getLsbD_zero, maskOf_getElem_zero, BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_not, ↓reduceIte] at *
      have hView2 : viewAt ar myIdxBv.toNat = .tyop1 (w0 >>> 32).toNat (w1 &&& 0xFFFFFFFF#64).toNat := by
        rw [hViewMy]; unfold Node.view; rw [df.1, hTagN, df.2.2.1, df.2.2.2.1]; rfl
      have hbLt : (w1 &&& 0xFFFFFFFF#64).toNat < myIdxBv.toNat := ‹_›
      have hbNA : (w1 &&& 0xFFFFFFFF#64).toNat < ((mem (bundlePtr + 13#64)).2 &&& 0xFFFFF#64).toNat :=
        Nat.lt_trans hbLt hMyLtNA
      refine ⟨hPad0, ⟨by omega, fun h => by omega, fun h => by omega,
        fun _ => by rw [df.2.2.2.2, ‹(w1 >>> 32) = 0#64›]; rfl,
        fun _ => by rw [df.2.1, ‹((w0 >>> 8) &&& 0xFFFF#64) = 0#64›]; rfl⟩, ?_, ?_⟩
      · unfold NodeSemHashStep; rw [hView2]
        refine ⟨ha32, hbLt, ?_⟩
        rw [bv64_ofNat_toNat]
        unfold extractHolSemAt; dsimp only
        rw [bv64_ofNat_toNat, hTab2]
        simp_all (config := { decide := true, zetaDelta := true }) only [domHolSem_lit, readHash4, hashPair, hashPairBlock, muxVal64, isZeroMask64,
          ltuMask64, neZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero, decide_true,
          decide_false, ↓reduceIte, reduceCtorEq, Prod.mk.injEq, and_self]
      · intro _ tbExt hNames _; refine ⟨?_, by rw [hView2]; trivial⟩
        unfold rowOk; rw [hView2]
        have hBTy : (viewAt ar (w1 &&& 0xFFFFFFFF#64).toNat).isTy = true := by
          rw [(viewAt_extractHolArena hbNA).1, decodeHolNode_view_isTy]
          simpa [hTag] using ‹_ < 4›
        have : (w0 >>> 32).toNat < (mem (bundlePtr + 12#64)).1.toNat := ‹_›
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        repeat' apply And.intro
        all_goals first | assumption | omega | rfl
    | 3 =>
      have hTag : (w0 &&& 0xFF#64) = 3#64 := BitVec.eq_of_toNat_eq hTagN
      have hT13 : v13 = 3#64 := hTag
      have hG4 : decide (v13.toNat < (4#64).toNat) = true :=
        (congrArg (fun x : BitVec 64 => decide (x.toNat < (4#64).toNat)) hT13).trans rfl
      have hG4' : decide ((4#64).toNat ≤ v13.toNat) = false :=
        (congrArg (fun x : BitVec 64 => decide ((4#64).toNat ≤ x.toNat)) hT13).trans rfl
      have hG9 : decide (v13.toNat < (9#64).toNat) = true :=
        (congrArg (fun x : BitVec 64 => decide (x.toNat < (9#64).toNat)) hT13).trans rfl
      sop_fire; sop_elim_hashes; sop_prune_wires
      have hTk : (mem itemPtr).2 &&& 0xFF#64 = 3#64 := hTag
      simp (config := { decide := true }) only [hTk, isZeroMask64, ltuMask64, neZeroMask64, muxVal64,
        maskOf_getLsbD_zero, maskOf_getElem_zero, BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_not, ↓reduceIte] at *
      have hView3 : viewAt ar myIdxBv.toNat =
          .tyop2 (w0 >>> 32).toNat (w1 &&& 0xFFFFFFFF#64).toNat (w1 >>> 32).toNat := by
        rw [hViewMy]; unfold Node.view; rw [df.1, hTagN, df.2.2.1, df.2.2.2.1, df.2.2.2.2]; rfl
      have hbLt : (w1 &&& 0xFFFFFFFF#64).toNat < myIdxBv.toNat := ‹_›
      have hcLt : (w1 >>> 32).toNat < myIdxBv.toNat := ‹_›
      have hbNA := Nat.lt_trans hbLt hMyLtNA
      have hcNA := Nat.lt_trans hcLt hMyLtNA
      refine ⟨hPad0, ⟨by omega, fun h => by omega, fun h => by omega, fun h => absurd (Or.inl df.1 |>.imp_left (fun e => e.trans hTagN)) h,
        fun _ => by rw [df.2.1, ‹((w0 >>> 8) &&& 0xFFFF#64) = 0#64›]; rfl⟩, ?_, ?_⟩
      · unfold NodeSemHashStep; rw [hView3]
        refine ⟨ha32, hbLt, hcLt, ?_⟩
        rw [bv64_ofNat_toNat]
        unfold extractHolSemAt; dsimp only
        rw [bv64_ofNat_toNat, bv64_ofNat_toNat, hTab2]
        simp_all (config := { decide := true, zetaDelta := true }) only [domHolSem_lit, readHash4, hashPair, hashPairBlock, muxVal64, isZeroMask64,
          ltuMask64, neZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero, decide_true,
          decide_false, ↓reduceIte, reduceCtorEq, Prod.mk.injEq, and_self]
      · intro _ tbExt hNames _; refine ⟨?_, by rw [hView3]; trivial⟩
        unfold rowOk; rw [hView3]
        have hBTy : (viewAt ar (w1 &&& 0xFFFFFFFF#64).toNat).isTy = true := by
          rw [(viewAt_extractHolArena hbNA).1, decodeHolNode_view_isTy]
          simpa [hTag] using ‹((mem (mem ((mem (bundlePtr + 2#64)).1 + (w1 &&& 0xFFFFFFFF#64))).2).1 &&& 0xFF#64).toNat < 4›
        have hCTy : (viewAt ar (w1 >>> 32).toNat).isTy = true := by
          rw [(viewAt_extractHolArena hcNA).1, decodeHolNode_view_isTy]
          simpa [hTag] using ‹((mem (mem ((mem (bundlePtr + 2#64)).1 + (w1 >>> 32))).2).1 &&& 0xFF#64).toNat < 4›
        have : (w0 >>> 32).toNat < (mem (bundlePtr + 12#64)).1.toNat := ‹_›
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        repeat' apply And.intro
        all_goals first | assumption | omega | rfl
    | 4 =>
      have hTag : (w0 &&& 0xFF#64) = 4#64 := BitVec.eq_of_toNat_eq hTagN
      have hT13 : v13 = 4#64 := hTag
      have hG4 : decide (v13.toNat < (4#64).toNat) = false :=
        (congrArg (fun x : BitVec 64 => decide (x.toNat < (4#64).toNat)) hT13).trans rfl
      have hG4' : decide ((4#64).toNat ≤ v13.toNat) = true :=
        (congrArg (fun x : BitVec 64 => decide ((4#64).toNat ≤ x.toNat)) hT13).trans rfl
      have hG9 : decide (v13.toNat < (9#64).toNat) = true :=
        (congrArg (fun x : BitVec 64 => decide (x.toNat < (9#64).toNat)) hT13).trans rfl
      sop_fire; sop_elim_hashes; sop_prune_wires
      have hTk : (mem itemPtr).2 &&& 0xFF#64 = 4#64 := hTag
      simp (config := { decide := true }) only [hTk, isZeroMask64, ltuMask64, neZeroMask64, muxVal64,
        maskOf_getLsbD_zero, maskOf_getElem_zero, BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_not, ↓reduceIte] at *
      have hView4 : viewAt ar myIdxBv.toNat = .const (w0 >>> 32).toNat (w1 &&& 0xFFFFFFFF#64).toNat := by
        rw [hViewMy]; unfold Node.view; rw [df.1, hTagN, df.2.2.1, df.2.2.2.1]; rfl
      have hbLt : (w1 &&& 0xFFFFFFFF#64).toNat < myIdxBv.toNat := ‹_›
      have hbNA := Nat.lt_trans hbLt hMyLtNA
      refine ⟨hPad0, ⟨by omega, fun h => by omega, fun h => by omega,
        fun _ => by rw [df.2.2.2.2, ‹(w1 >>> 32) = 0#64›]; rfl,
        fun h => by omega⟩, ?_, ?_⟩
      · unfold NodeSemHashStep; rw [hView4]
        refine ⟨ha32, hbLt, ?_⟩
        rw [bv64_ofNat_toNat]
        unfold extractHolSemAt; dsimp only
        rw [bv64_ofNat_toNat, hTab2]
        simp_all (config := { decide := true, zetaDelta := true }) only [domHolSem_lit, readHash4, hashPair, hashPairBlock, muxVal64, isZeroMask64,
          ltuMask64, neZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero, decide_true,
          decide_false, ↓reduceIte, reduceCtorEq, Prod.mk.injEq, and_self]
      · intro _ tbExt hNames _; refine ⟨?_, by rw [hView4]; trivial⟩
        unfold rowOk; rw [hView4, hRngMy, ‹((w0 >>> 8) &&& 0xFFFF#64) = 0#64›]
        have hBTy : (viewAt ar (w1 &&& 0xFFFFFFFF#64).toNat).isTy = true := by
          rw [(viewAt_extractHolArena hbNA).1, decodeHolNode_view_isTy]
          simpa [hTag] using ‹_ < 4›
        have : (w0 >>> 32).toNat < (mem (bundlePtr + 12#64)).1.toNat := ‹_›
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        repeat' apply And.intro
        all_goals first | assumption | omega | rfl
    | 5 =>
      have hTag : (w0 &&& 0xFF#64) = 5#64 := BitVec.eq_of_toNat_eq hTagN
      have hT13 : v13 = 5#64 := hTag
      have hG4 : decide (v13.toNat < (4#64).toNat) = false :=
        (congrArg (fun x : BitVec 64 => decide (x.toNat < (4#64).toNat)) hT13).trans rfl
      have hG4' : decide ((4#64).toNat ≤ v13.toNat) = true :=
        (congrArg (fun x : BitVec 64 => decide ((4#64).toNat ≤ x.toNat)) hT13).trans rfl
      have hG9 : decide (v13.toNat < (9#64).toNat) = true :=
        (congrArg (fun x : BitVec 64 => decide (x.toNat < (9#64).toNat)) hT13).trans rfl
      sop_fire; sop_elim_hashes; sop_prune_wires
      have hTk : (mem itemPtr).2 &&& 0xFF#64 = 5#64 := hTag
      simp (config := { decide := true }) only [hTk, isZeroMask64, ltuMask64, neZeroMask64, muxVal64,
        maskOf_getLsbD_zero, maskOf_getElem_zero, BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_not, ↓reduceIte] at *
      have hView5 : viewAt ar myIdxBv.toNat = .fvar (w0 >>> 32).toNat (w1 &&& 0xFFFFFFFF#64).toNat := by
        rw [hViewMy]; unfold Node.view; rw [df.1, hTagN, df.2.2.1, df.2.2.2.1]; rfl
      have hbLt : (w1 &&& 0xFFFFFFFF#64).toNat < myIdxBv.toNat := ‹_›
      have hbNA := Nat.lt_trans hbLt hMyLtNA
      refine ⟨hPad0, ⟨by omega, fun h => by omega, fun h => by omega,
        fun _ => by rw [df.2.2.2.2, ‹(w1 >>> 32) = 0#64›]; rfl,
        fun h => by omega⟩, ?_, ?_⟩
      · unfold NodeSemHashStep; rw [hView5]
        refine ⟨ha32, hbLt, ?_⟩
        rw [bv64_ofNat_toNat]
        unfold extractHolSemAt; dsimp only
        rw [bv64_ofNat_toNat, hTab2]
        simp_all (config := { decide := true, zetaDelta := true }) only [domHolSem_lit, readHash4, hashPair, hashPairBlock, muxVal64, isZeroMask64,
          ltuMask64, neZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero, decide_true,
          decide_false, ↓reduceIte, reduceCtorEq, Prod.mk.injEq, and_self]
      · intro _ tbExt hNames _; refine ⟨?_, by rw [hView5]; trivial⟩
        unfold rowOk; rw [hView5, hRngMy, ‹((w0 >>> 8) &&& 0xFFFF#64) = 0#64›]
        have hBTy : (viewAt ar (w1 &&& 0xFFFFFFFF#64).toNat).isTy = true := by
          rw [(viewAt_extractHolArena hbNA).1, decodeHolNode_view_isTy]
          simpa [hTag] using ‹_ < 4›
        have : (w0 >>> 32).toNat < (mem (bundlePtr + 12#64)).1.toNat := ‹_›
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        repeat' apply And.intro
        all_goals first | assumption | omega | rfl
    | 6 =>
      have hTag : (w0 &&& 0xFF#64) = 6#64 := BitVec.eq_of_toNat_eq hTagN
      have hT13 : v13 = 6#64 := hTag
      have hG4 : decide (v13.toNat < (4#64).toNat) = false :=
        (congrArg (fun x : BitVec 64 => decide (x.toNat < (4#64).toNat)) hT13).trans rfl
      have hG4' : decide ((4#64).toNat ≤ v13.toNat) = true :=
        (congrArg (fun x : BitVec 64 => decide ((4#64).toNat ≤ x.toNat)) hT13).trans rfl
      have hG9 : decide (v13.toNat < (9#64).toNat) = true :=
        (congrArg (fun x : BitVec 64 => decide (x.toNat < (9#64).toNat)) hT13).trans rfl
      sop_fire; sop_elim_hashes; sop_prune_wires
      have hTk : (mem itemPtr).2 &&& 0xFF#64 = 6#64 := hTag
      simp (config := { decide := true }) only [hTk, isZeroMask64, ltuMask64, neZeroMask64, muxVal64,
        maskOf_getLsbD_zero, maskOf_getElem_zero, BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_not, ↓reduceIte] at *
      have hView6 : viewAt ar myIdxBv.toNat = .bvar (w0 >>> 32).toNat (w1 &&& 0xFFFFFFFF#64).toNat := by
        rw [hViewMy]; unfold Node.view; rw [df.1, hTagN, df.2.2.1, df.2.2.2.1]; rfl
      have hbLt : (w1 &&& 0xFFFFFFFF#64).toNat < myIdxBv.toNat := ‹_›
      have hbNA := Nat.lt_trans hbLt hMyLtNA
      refine ⟨hPad0, ⟨by omega, fun h => by omega, fun h => by omega,
        fun _ => by rw [df.2.2.2.2, ‹(w1 >>> 32) = 0#64›]; rfl,
        fun h => by omega⟩, ?_, ?_⟩
      · unfold NodeSemHashStep; rw [hView6]
        refine ⟨ha32, hbLt, ?_⟩
        rw [bv64_ofNat_toNat]
        unfold extractHolSemAt; dsimp only
        rw [bv64_ofNat_toNat, hTab2]
        simp_all (config := { decide := true, zetaDelta := true }) only [domHolSem_lit, readHash4, hashPair, hashPairBlock, muxVal64, isZeroMask64,
          ltuMask64, neZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero, decide_true,
          decide_false, ↓reduceIte, reduceCtorEq, Prod.mk.injEq, and_self]
      · intro _ tbExt _ _; refine ⟨?_, by rw [hView6]; trivial⟩
        unfold rowOk; rw [hView6, hRngMy, ‹((w0 >>> 8) &&& 0xFFFF#64) = (w0 >>> 32) + 1#64›]
        have hAdd1 : ((w0 >>> 32) + 1#64).toNat = (w0 >>> 32).toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide]
          exact Nat.mod_eq_of_lt (by omega)
        have hBTy : (viewAt ar (w1 &&& 0xFFFFFFFF#64).toNat).isTy = true := by
          rw [(viewAt_extractHolArena hbNA).1, decodeHolNode_view_isTy]
          simpa [hTag] using ‹_ < 4›
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        repeat' apply And.intro
        all_goals first | assumption | omega | rfl
    | 7 =>
      have hTag : (w0 &&& 0xFF#64) = 7#64 := BitVec.eq_of_toNat_eq hTagN
      have hT13 : v13 = 7#64 := hTag
      have hG4 : decide (v13.toNat < (4#64).toNat) = false :=
        (congrArg (fun x : BitVec 64 => decide (x.toNat < (4#64).toNat)) hT13).trans rfl
      have hG4' : decide ((4#64).toNat ≤ v13.toNat) = true :=
        (congrArg (fun x : BitVec 64 => decide ((4#64).toNat ≤ x.toNat)) hT13).trans rfl
      have hG9 : decide (v13.toNat < (9#64).toNat) = true :=
        (congrArg (fun x : BitVec 64 => decide (x.toNat < (9#64).toNat)) hT13).trans rfl
      sop_fire; sop_elim_hashes; sop_prune_wires
      have hTk : (mem itemPtr).2 &&& 0xFF#64 = 7#64 := hTag
      simp (config := { decide := true }) only [hTk, ↓reduceIte] at *
      have hView7 : viewAt ar myIdxBv.toNat =
          .app (w0 >>> 32).toNat (w1 &&& 0xFFFFFFFF#64).toNat (w1 >>> 32).toNat := by
        rw [hViewMy]; unfold Node.view; rw [df.1, hTagN, df.2.2.1, df.2.2.2.1, df.2.2.2.2]; rfl
      have haLt : (w0 >>> 32).toNat < myIdxBv.toNat := ‹_›
      have hbLt : (w1 &&& 0xFFFFFFFF#64).toNat < myIdxBv.toNat := ‹_›
      have hcLt : (w1 >>> 32).toNat < myIdxBv.toNat := ‹_›
      have haNA := Nat.lt_trans haLt hMyLtNA
      have hbNA := Nat.lt_trans hbLt hMyLtNA
      have hcNA := Nat.lt_trans hcLt hMyLtNA
      refine ⟨hPad0, ⟨by omega, fun h => by omega, fun h => by omega,
        fun h => absurd (Or.inr (Or.inl (df.1.trans hTagN))) h,
        fun h => by omega⟩, ?_, ?_⟩
      · unfold NodeSemHashStep; rw [hView7]
        refine ⟨haLt, hbLt, hcLt, ?_⟩
        unfold extractHolSemAt; dsimp only
        rw [bv64_ofNat_toNat, bv64_ofNat_toNat, bv64_ofNat_toNat, hTab2]
        simp_all (config := { decide := true, zetaDelta := true }) only [domHolSem_lit, readHash4, hashPair, hashPairBlock, muxVal64, isZeroMask64,
          ltuMask64, neZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero, decide_true,
          decide_false, ↓reduceIte, reduceCtorEq, Prod.mk.injEq, and_self]
      · intro _ tbExt _ _; refine ⟨?_, by rw [hView7]; trivial⟩
        unfold rowOk; rw [hView7]
        let rA := (mem ((mem (bundlePtr + 2#64)).1 + (w0 >>> 32))).2
        let rB := (mem ((mem (bundlePtr + 2#64)).1 + (w1 &&& 0xFFFFFFFF#64))).2
        let rC := (mem ((mem (bundlePtr + 2#64)).1 + (w1 >>> 32))).2
        have hATmB : 4 ≤ ((mem rA).1 &&& 0xFF#64).toNat ∧ ((mem rA).1 &&& 0xFF#64).toNat < 9 := by
          have h := ‹(decide (4 ≤ ((mem rA).1 &&& 0xFF#64).toNat) && _) = true›
          simpa [hTag] using h
        have hBTmB : 4 ≤ ((mem rB).1 &&& 0xFF#64).toNat ∧ ((mem rB).1 &&& 0xFF#64).toNat < 9 := by
          have h := ‹(decide (4 ≤ ((mem rB).1 &&& 0xFF#64).toNat) && _) = true›
          simpa [hTag] using h
        have hATm : (viewAt ar (w0 >>> 32).toNat).isTm = true := by
          rw [(viewAt_extractHolArena haNA).1, decodeHolNode_view_isTm]; exact hATmB
        have hBTm : (viewAt ar (w1 &&& 0xFFFFFFFF#64).toNat).isTm = true := by
          rw [(viewAt_extractHolArena hbNA).1, decodeHolNode_view_isTm]; exact hBTmB
        have hCTy : (viewAt ar (w1 >>> 32).toNat).isTy = true := by
          rw [(viewAt_extractHolArena hcNA).1, decodeHolNode_view_isTy]
          simpa [hTag] using ‹((mem rC).1 &&& 0xFF#64).toNat < 4›
        let aTyBv := if 7 ≤ ((mem rA).1 &&& 0xFF#64).toNat then (mem rA).2 >>> 32 else (mem rA).2 &&& 0xFFFFFFFF#64
        have hATyEq : tyAt ar (w0 >>> 32).toNat = aTyBv.toNat := by
          unfold tyAt; rw [(viewAt_extractHolArena haNA).1, decodeHolNode_view_ty hATmB]
        let bTyBv := if 7 ≤ ((mem rB).1 &&& 0xFF#64).toNat then (mem rB).2 >>> 32 else (mem rB).2 &&& 0xFFFFFFFF#64
        have hBTyEq : tyAt ar (w1 &&& 0xFFFFFFFF#64).toNat = bTyBv.toNat := by
          unfold tyAt; rw [(viewAt_extractHolArena hbNA).1, decodeHolNode_view_ty hBTmB]
        have hMuxATy : muxVal64 (~~~ltuMask64 ((mem rA).1 &&& 0xFF#64) 7#64)
            ((mem rA).2 >>> 32)
            ((mem rA).2 &&& 0xFFFFFFFF#64) = aTyBv := by
          unfold muxVal64; rw [leMask_bit0]; by_cases h7 : 7 ≤ ((mem rA).1 &&& 0xFF#64).toNat <;> simp [aTyBv, h7]
        have hMuxBTy : muxVal64 (~~~ltuMask64 ((mem rB).1 &&& 0xFF#64) 7#64)
            ((mem rB).2 >>> 32)
            ((mem rB).2 &&& 0xFFFFFFFF#64) = bTyBv := by
          unfold muxVal64; rw [leMask_bit0]; by_cases h7 : 7 ≤ ((mem rB).1 &&& 0xFF#64).toNat <;> simp [bTyBv, h7]
        have hATyLt : aTyBv.toNat < myIdxBv.toNat := by
          rw [← hMuxATy]; assumption
        have hATyNA := Nat.lt_trans hATyLt hMyLtNA
        let rFT := (mem ((mem (bundlePtr + 2#64)).1 + aTyBv)).2
        have dFT := decodeHolNode_fields (mem rFT).1 (mem rFT).2
        have hViewFT : viewAt ar (tyAt ar (w0 >>> 32).toNat) =
            .tyop2 NAME_ARROW (tyAt ar (w1 &&& 0xFFFFFFFF#64).toNat) (w1 >>> 32).toNat := by
          rw [hATyEq, (viewAt_extractHolArena hATyNA).1, hBTyEq]
          unfold Node.view
          have ht3 : ((mem rFT).1 &&& 0xFF#64) = 3#64 := by
            show ((mem (mem ((mem (bundlePtr + 2#64)).1 + aTyBv)).2).1 &&& 0xFF#64) = 3#64
            rw [← hMuxATy]; assumption
          have hn1 : ((mem rFT).1 >>> 32) = 1#64 := by
            show ((mem (mem ((mem (bundlePtr + 2#64)).1 + aTyBv)).2).1 >>> 32) = 1#64
            rw [← hMuxATy]; assumption
          have hd1 : ((mem rFT).2 &&& 0xFFFFFFFF#64) = bTyBv := by
            show ((mem (mem ((mem (bundlePtr + 2#64)).1 + aTyBv)).2).2 &&& 0xFFFFFFFF#64) = bTyBv
            rw [← hMuxATy, ← hMuxBTy]; assumption
          have hc1 : ((mem rFT).2 >>> 32) = (w1 >>> 32) := by
            show ((mem (mem ((mem (bundlePtr + 2#64)).1 + aTyBv)).2).2 >>> 32) = (w1 >>> 32)
            rw [← hMuxATy]; assumption
          rw [dFT.1, ht3, dFT.2.2.1, hn1, dFT.2.2.2.1, hd1, dFT.2.2.2.2, hc1]; rfl
        have hRngEq : rngAt ar myIdxBv.toNat = max (rngAt ar (w0 >>> 32).toNat) (rngAt ar (w1 &&& 0xFFFFFFFF#64).toNat) := by
          rw [hRngMy, (viewAt_extractHolArena haNA).2, (viewAt_extractHolArena hbNA).2]
          have hr7 : ((w0 >>> 8) &&& 0xFFFF#64) = muxVal64 (ltuMask64 (((mem rA).1 >>> 8) &&& 0xFFFF#64) (((mem rB).1 >>> 8) &&& 0xFFFF#64))
              (((mem rB).1 >>> 8) &&& 0xFFFF#64) (((mem rA).1 >>> 8) &&& 0xFFFF#64) := by
            simpa [hTag] using ‹((w0 >>> 8) &&& 0xFFFF#64) = muxVal64 (ltuMask64 _ _) _ _›
          rw [hr7, maxU_toNat]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        repeat' apply And.intro
        all_goals first | assumption | omega | rfl
    | 8 =>
      have hTag : (w0 &&& 0xFF#64) = 8#64 := BitVec.eq_of_toNat_eq hTagN
      have hT13 : v13 = 8#64 := hTag
      have hG4 : decide (v13.toNat < (4#64).toNat) = false :=
        (congrArg (fun x : BitVec 64 => decide (x.toNat < (4#64).toNat)) hT13).trans rfl
      have hG4' : decide ((4#64).toNat ≤ v13.toNat) = true :=
        (congrArg (fun x : BitVec 64 => decide ((4#64).toNat ≤ x.toNat)) hT13).trans rfl
      have hG9 : decide (v13.toNat < (9#64).toNat) = true :=
        (congrArg (fun x : BitVec 64 => decide (x.toNat < (9#64).toNat)) hT13).trans rfl
      sop_fire; sop_elim_hashes; sop_prune_wires
      have hTk : (mem itemPtr).2 &&& 0xFF#64 = 8#64 := hTag
      simp (config := { decide := true }) only [hTk, ↓reduceIte] at *
      have hView8 : viewAt ar myIdxBv.toNat =
          .abs (w0 >>> 32).toNat (w1 &&& 0xFFFFFFFF#64).toNat (w1 >>> 32).toNat := by
        rw [hViewMy]; unfold Node.view; rw [df.1, hTagN, df.2.2.1, df.2.2.2.1, df.2.2.2.2]; rfl
      have haLt : (w0 >>> 32).toNat < myIdxBv.toNat := ‹_›
      have hbLt : (w1 &&& 0xFFFFFFFF#64).toNat < myIdxBv.toNat := ‹_›
      have hcLt : (w1 >>> 32).toNat < myIdxBv.toNat := ‹_›
      have haNA := Nat.lt_trans haLt hMyLtNA
      have hbNA := Nat.lt_trans hbLt hMyLtNA
      have hcNA := Nat.lt_trans hcLt hMyLtNA
      refine ⟨hPad0, ⟨by omega, fun h => by omega, fun h => by omega,
        fun h => absurd (Or.inr (Or.inr (df.1.trans hTagN))) h,
        fun h => by omega⟩, ?_, ?_⟩
      · unfold NodeSemHashStep; rw [hView8]
        refine ⟨haLt, hbLt, hcLt, ?_⟩
        unfold extractHolSemAt; dsimp only
        rw [bv64_ofNat_toNat, bv64_ofNat_toNat, bv64_ofNat_toNat, hTab2]
        simp_all (config := { decide := true, zetaDelta := true }) only [domHolSem_lit, readHash4, hashPair, hashPairBlock, muxVal64, isZeroMask64,
          ltuMask64, neZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero, decide_true,
          decide_false, ↓reduceIte, reduceCtorEq, Prod.mk.injEq, and_self]
      · intro hMemoPin tbExt _ _
        rw [hView8]
        refine ⟨?_, ?_⟩
        · unfold rowOk; rw [hView8]
          let rA := (mem ((mem (bundlePtr + 2#64)).1 + (w0 >>> 32))).2
          let rB := (mem ((mem (bundlePtr + 2#64)).1 + (w1 &&& 0xFFFFFFFF#64))).2
          let rC := (mem ((mem (bundlePtr + 2#64)).1 + (w1 >>> 32))).2
          have hATy : (viewAt ar (w0 >>> 32).toNat).isTy = true := by
            rw [(viewAt_extractHolArena haNA).1, decodeHolNode_view_isTy]
            simpa [hTag] using ‹((mem rA).1 &&& 0xFF#64).toNat < 4›
          have hBTmB : 4 ≤ ((mem rB).1 &&& 0xFF#64).toNat ∧ ((mem rB).1 &&& 0xFF#64).toNat < 9 := by
            have h := ‹(decide (4 ≤ ((mem rB).1 &&& 0xFF#64).toNat) && _) = true›
            simpa [hTag] using h
          have hBTm : (viewAt ar (w1 &&& 0xFFFFFFFF#64).toNat).isTm = true := by
            rw [(viewAt_extractHolArena hbNA).1, decodeHolNode_view_isTm]; exact hBTmB
          have hCTy : (viewAt ar (w1 >>> 32).toNat).isTy = true := by
            rw [(viewAt_extractHolArena hcNA).1, decodeHolNode_view_isTy]
            simpa [hTag] using ‹((mem rC).1 &&& 0xFF#64).toNat < 4›
          let bTyBv := if 7 ≤ ((mem rB).1 &&& 0xFF#64).toNat then (mem rB).2 >>> 32 else (mem rB).2 &&& 0xFFFFFFFF#64
          have hBTyEq : tyAt ar (w1 &&& 0xFFFFFFFF#64).toNat = bTyBv.toNat := by
            unfold tyAt; rw [(viewAt_extractHolArena hbNA).1, decodeHolNode_view_ty hBTmB]
          have hMuxBTy : muxVal64 (~~~ltuMask64 ((mem rB).1 &&& 0xFF#64) 7#64)
              ((mem rB).2 >>> 32)
              ((mem rB).2 &&& 0xFFFFFFFF#64) = bTyBv := by
            unfold muxVal64; rw [leMask_bit0]; by_cases h7 : 7 ≤ ((mem rB).1 &&& 0xFF#64).toNat <;> simp [bTyBv, h7]
          have dC := decodeHolNode_fields (mem rC).1 (mem rC).2
          have hViewC : viewAt ar (w1 >>> 32).toNat =
              .tyop2 NAME_ARROW (w0 >>> 32).toNat (tyAt ar (w1 &&& 0xFFFFFFFF#64).toNat) := by
            rw [(viewAt_extractHolArena hcNA).1, hBTyEq]
            unfold Node.view
            have ht3 : ((mem rC).1 &&& 0xFF#64) = 3#64 := by simpa [hTag] using ‹((mem rC).1 &&& 0xFF#64) = 3#64›
            have hn1 : ((mem rC).1 >>> 32) = 1#64 := by simpa [hTag] using ‹((mem rC).1 >>> 32) = 1#64›
            have hd1 : ((mem rC).2 &&& 0xFFFFFFFF#64) = (w0 >>> 32) := by simpa [hTag] using ‹((mem rC).2 &&& 0xFFFFFFFF#64) = (w0 >>> 32)›
            have hc1 : ((mem rC).2 >>> 32) = bTyBv := by rw [← hMuxBTy]; assumption
            rw [dC.1, ht3, dC.2.2.1, hn1, dC.2.2.2.1, hd1, dC.2.2.2.2, hc1]; rfl
          have hRngEq : rngAt ar myIdxBv.toNat = rngAt ar (w1 &&& 0xFFFFFFFF#64).toNat - 1 := by
            rw [hRngMy, (viewAt_extractHolArena hbNA).2]
            have hr8 : ((w0 >>> 8) &&& 0xFFFF#64) =
                muxVal64 (neZeroMask64 (((mem rB).1 >>> 8) &&& 0xFFFF#64))
                  ((((mem rB).1 >>> 8) &&& 0xFFFF#64) - 1#64) 0#64 := by
              simpa [hTag] using ‹((w0 >>> 8) &&& 0xFFFF#64) = muxVal64 (neZeroMask64 _) _ 0#64›
            have hBRng16 : (((mem rB).1 >>> 8) &&& 0xFFFF#64).toNat < 65536 := by
              rw [BitVec.toNat_and, show (0xFFFF#64 : BitVec 64).toNat = 2 ^ 16 - 1 by decide,
                  Nat.and_two_pow_sub_one_eq_mod]; omega
            rw [hr8, sub1Sat_toNat _ hBRng16]
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          repeat' apply And.intro
          all_goals first | assumption | omega | rfl
        · -- `absCovered` witness in `memoCertArr[bvMemoIdx]`:
          let bvIdx := (mem (itemPtr ^^^ 1#64)).2
          have hBvLtNM : bvIdx.toNat < (((mem (bundlePtr + 13#64)).2 >>> 20) &&& 0xFFFFFF#64).toNat := ‹_›
          obtain ⟨q, hqGet, qk, qc, qs, qe, _, _⟩ :=
            memoPinned_row_fields (tbExt := tbExt) hMemoPin hBvLtNM
          have hMw0 : (mem (mem ((mem (bundlePtr + 2#64)).2 + bvIdx)).2).1 = 3#64 := by
            simpa [hTag, readHash4] using ‹(mem (mem ((mem (bundlePtr + 2#64)).2 + bvIdx)).2).1 = _›
          have hMw1 : (mem (mem ((mem (bundlePtr + 2#64)).2 + bvIdx)).2).2 =
              (((w1 &&& 0xFFFFFFFF#64) &&& 0xFFFFFFFF#64) ||| ((w0 >>> 32) <<< 32)) := by
            simpa [hTag, readHash4] using ‹(mem (mem ((mem (bundlePtr + 2#64)).2 + bvIdx)).2).2 = _›
          obtain ⟨uB, uA⟩ := pack32_unpack (w1 &&& 0xFFFFFFFF#64) (w0 >>> 32)
          have hAMask : ((w0 >>> 32) &&& 0xFFFFFFFF#64) = (w0 >>> 32) := by
            rw [← bv64_ofNat_toNat ((w0 >>> 32) &&& 0xFFFFFFFF#64), BitVec.toNat_and,
                show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
                Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha32, bv64_ofNat_toNat]
          rw [hMw0] at qk qc
          rw [hMw1, uB, BitVec.and_assoc, BitVec.and_self] at qs
          rw [hMw1, uA, hAMask] at qe
          have hqk3 : q.kind = 3 := qk
          rw [hqk3] at qe
          dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, ↓reduceIte] at qe
          exact List.any_eq_true.mpr ⟨q, List.mem_of_getElem? hqGet, by simp [hqk3, qc, qs, qe]⟩
    | 9 =>
      have hTag : (w0 &&& 0xFF#64) = 9#64 := BitVec.eq_of_toNat_eq hTagN
      have hT13 : v13 = 9#64 := hTag
      have hG4 : decide (v13.toNat < (4#64).toNat) = false :=
        (congrArg (fun x : BitVec 64 => decide (x.toNat < (4#64).toNat)) hT13).trans rfl
      have hG4' : decide ((4#64).toNat ≤ v13.toNat) = true :=
        (congrArg (fun x : BitVec 64 => decide ((4#64).toNat ≤ x.toNat)) hT13).trans rfl
      have hG9 : decide (v13.toNat < (9#64).toNat) = false :=
        (congrArg (fun x : BitVec 64 => decide (x.toNat < (9#64).toNat)) hT13).trans rfl
      sop_fire; sop_elim_hashes; sop_prune_wires
      have hTk : (mem itemPtr).2 &&& 0xFF#64 = 9#64 := hTag
      simp (config := { decide := true }) only [hTk, isZeroMask64, ltuMask64, neZeroMask64, muxVal64,
        maskOf_getLsbD_zero, maskOf_getElem_zero, BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_not, ↓reduceIte] at *
      have hView9 : viewAt ar myIdxBv.toNat = .hnil := by
        rw [hViewMy]; unfold Node.view; rw [df.1, hTagN]; rfl
      refine ⟨hPad0, ⟨by omega,
        fun _ => by rw [df.2.2.1, ‹(w0 >>> 32) = 0#64›]; rfl,
        fun _ => by rw [df.2.2.2.1, ‹(w1 &&& 0xFFFFFFFF#64) = 0#64›]; rfl,
        fun _ => by rw [df.2.2.2.2, ‹(w1 >>> 32) = 0#64›]; rfl,
        fun _ => by rw [df.2.1, ‹((w0 >>> 8) &&& 0xFFFF#64) = 0#64›]; rfl⟩, ?_, ?_⟩
      · unfold NodeSemHashStep; rw [hView9]
        unfold extractHolSemAt; dsimp only
        rw [hTab2]; simp_all (config := { decide := true, zetaDelta := true }) only [domHolSem_lit, readHash4, hashPair, hashPairBlock, muxVal64, isZeroMask64,
          ltuMask64, neZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero, decide_true,
          decide_false, ↓reduceIte, reduceCtorEq, Prod.mk.injEq, and_self]
      · intro _ tbExt _ _; exact ⟨by unfold rowOk; rw [hView9], by rw [hView9]; trivial⟩
    | 10 =>
      have hTag : (w0 &&& 0xFF#64) = 10#64 := BitVec.eq_of_toNat_eq hTagN
      have hT13 : v13 = 10#64 := hTag
      have hG4 : decide (v13.toNat < (4#64).toNat) = false :=
        (congrArg (fun x : BitVec 64 => decide (x.toNat < (4#64).toNat)) hT13).trans rfl
      have hG4' : decide ((4#64).toNat ≤ v13.toNat) = true :=
        (congrArg (fun x : BitVec 64 => decide ((4#64).toNat ≤ x.toNat)) hT13).trans rfl
      have hG9 : decide (v13.toNat < (9#64).toNat) = false :=
        (congrArg (fun x : BitVec 64 => decide (x.toNat < (9#64).toNat)) hT13).trans rfl
      sop_fire; sop_elim_hashes; sop_prune_wires
      have hTk : (mem itemPtr).2 &&& 0xFF#64 = 10#64 := hTag
      simp (config := { decide := true }) only [hTk, ↓reduceIte] at *
      have hView10 : viewAt ar myIdxBv.toNat = .hcons (w0 >>> 32).toNat (w1 &&& 0xFFFFFFFF#64).toNat := by
        rw [hViewMy]; unfold Node.view; rw [df.1, hTagN, df.2.2.1, df.2.2.2.1]; rfl
      have haLt : (w0 >>> 32).toNat < myIdxBv.toNat := ‹_›
      have hbLt : (w1 &&& 0xFFFFFFFF#64).toNat < myIdxBv.toNat := ‹_›
      have haNA := Nat.lt_trans haLt hMyLtNA
      have hbNA := Nat.lt_trans hbLt hMyLtNA
      refine ⟨hPad0, ⟨by omega, fun h => by omega, fun h => by omega,
        fun _ => by rw [df.2.2.2.2, ‹(w1 >>> 32) = 0#64›]; rfl,
        fun _ => by rw [df.2.1, ‹((w0 >>> 8) &&& 0xFFFF#64) = 0#64›]; rfl⟩, ?_, ?_⟩
      · unfold NodeSemHashStep; rw [hView10]
        refine ⟨haLt, hbLt, ?_⟩
        unfold extractHolSemAt; dsimp only
        rw [bv64_ofNat_toNat, bv64_ofNat_toNat, hTab2]
        simp_all (config := { decide := true, zetaDelta := true }) only [domHolSem_lit, readHash4, hashPair, hashPairBlock, muxVal64, isZeroMask64,
          ltuMask64, neZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero, decide_true,
          decide_false, ↓reduceIte, reduceCtorEq, Prod.mk.injEq, and_self]
      · intro _ tbExt _ _; refine ⟨?_, by rw [hView10]; trivial⟩
        unfold rowOk; rw [hView10]
        let rA := (mem ((mem (bundlePtr + 2#64)).1 + (w0 >>> 32))).2
        let rB := (mem ((mem (bundlePtr + 2#64)).1 + (w1 &&& 0xFFFFFFFF#64))).2
        have hATmB : 4 ≤ ((mem rA).1 &&& 0xFF#64).toNat ∧ ((mem rA).1 &&& 0xFF#64).toNat < 9 := by
          have h := ‹(decide (4 ≤ ((mem rA).1 &&& 0xFF#64).toNat) && _) = true›
          simpa [hTag] using h
        have hATm : (viewAt ar (w0 >>> 32).toNat).isTm = true := by
          rw [(viewAt_extractHolArena haNA).1, decodeHolNode_view_isTm]; exact hATmB
        have hBList : (viewAt ar (w1 &&& 0xFFFFFFFF#64).toNat).isList = true := by
          rw [(viewAt_extractHolArena hbNA).1, decodeHolNode_view_isList]
          have h := ‹(decide (((mem rB).1 &&& 0xFF#64) = 9#64) ||
            decide (((mem rB).1 &&& 0xFF#64) = 10#64)) = true›
          simpa [hTag, Bool.or_eq_true, decide_eq_true_eq] using h
        let aTyBv := if 7 ≤ ((mem rA).1 &&& 0xFF#64).toNat then (mem rA).2 >>> 32 else (mem rA).2 &&& 0xFFFFFFFF#64
        have hATyEq : tyAt ar (w0 >>> 32).toNat = aTyBv.toNat := by
          unfold tyAt; rw [(viewAt_extractHolArena haNA).1, decodeHolNode_view_ty hATmB]
        have hMuxATy : muxVal64 (~~~ltuMask64 ((mem rA).1 &&& 0xFF#64) 7#64)
            ((mem rA).2 >>> 32)
            ((mem rA).2 &&& 0xFFFFFFFF#64) = aTyBv := by
          unfold muxVal64; rw [leMask_bit0]; by_cases h7 : 7 ≤ ((mem rA).1 &&& 0xFF#64).toNat <;> simp [aTyBv, h7]
        have hATyLt : aTyBv.toNat < myIdxBv.toNat := by
          rw [← hMuxATy]; assumption
        have hATyNA := Nat.lt_trans hATyLt hMyLtNA
        let rFT := (mem ((mem (bundlePtr + 2#64)).1 + aTyBv)).2
        have dFT := decodeHolNode_fields (mem rFT).1 (mem rFT).2
        have hViewFT : viewAt ar (tyAt ar (w0 >>> 32).toNat) = .tyop0 NAME_BOOL := by
          rw [hATyEq, (viewAt_extractHolArena hATyNA).1]
          unfold Node.view
          have ht1 : ((mem rFT).1 &&& 0xFF#64) = 1#64 := by
            show ((mem (mem ((mem (bundlePtr + 2#64)).1 + aTyBv)).2).1 &&& 0xFF#64) = 1#64
            rw [← hMuxATy]; assumption
          have hn2 : ((mem rFT).1 >>> 32) = 2#64 := by
            show ((mem (mem ((mem (bundlePtr + 2#64)).1 + aTyBv)).2).1 >>> 32) = 2#64
            rw [← hMuxATy]; assumption
          rw [dFT.1, ht1, dFT.2.2.1, hn2]; rfl
        have hARng0 : rngAt ar (w0 >>> 32).toNat = 0 := by
          rw [(viewAt_extractHolArena haNA).2]
          have hr0 : (((mem rA).1 >>> 8) &&& 0xFFFF#64) = 0#64 := by
            simpa [hTag] using ‹(((mem rA).1 >>> 8) &&& 0xFFFF#64) = 0#64›
          rw [hr0]; rfl
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        repeat' apply And.intro
        all_goals first | assumption | omega | rfl
    | _ + 11 => omega

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zhNodeSrc_satisfies
