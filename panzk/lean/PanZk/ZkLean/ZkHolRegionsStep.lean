import PanZk.ZkLean.ZkHolRegionsCore

/-!
# `PanZk.ZkLean.ZkHolRegionsStep`: `R_7: zhStepSrc` 11-Rule HOL Inference & Axiom Opening Soundness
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

theorem zhStepSrc_satisfies (H : Sponge64) (QRun : Block64 → Prop) :
    RegionSatisfiesContract zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun QRun) zhStepSrc := by
  apply regionSatisfiesContract_of_opsBWP0 zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun QRun)
    zhStepSrc rfl (by decide +kernel)
  intro mem itemPtr bundlePtr fuelIn
  sop_bvcgen
  sop_norm_traps
  dsimp only [zkHolContracts]
  obtain ⟨hRet0, hRet1⟩ := ‹mem _ = _ ∧ mem (_ ^^^ 1#64) = _›
  refine ⟨readHash4_of_alloc hRet0 hRet1, ?_⟩
  intro hTab hItemEq hkLt
  dsimp only [StepEntryCert]
  rw [← hItemEq]
  refine ⟨hTab, fun hMemoPin hStepPin tbExt => ?_⟩
  let ar := extractHolArena mem bundlePtr
  let D  := extractHolDag mem bundlePtr tbExt
  let semAt := extractHolSemAt mem bundlePtr
  let nA := ((mem (bundlePtr + 13#64)).2 &&& 0xFFFF#64).toNat
  let nM := (((mem (bundlePtr + 13#64)).2 >>> 16) &&& 0xFFFF#64).toNat
  let nS := (((mem (bundlePtr + 13#64)).2 >>> 32) &&& 0xFFFF#64).toNat
  let hdr := (mem itemPtr).1
  let rule_aux := (mem itemPtr).2
  let p0_p1 := (mem (itemPtr ^^^ 1#64)).1
  let hyps_concl := (mem (itemPtr ^^^ 1#64)).2
  let o1_o2 := (mem (itemPtr + 2#64)).1
  let o3_o4 := (mem (itemPtr + 2#64)).2
  let myIdx := (hdr &&& 0xFFFFFFFF#64).toNat
  let ruleBv := rule_aux &&& 0xFFFFFFFF#64
  let auxBv  := rule_aux >>> 32
  let p0Bv   := p0_p1 &&& 0xFFFFFFFF#64
  let p1Bv   := p0_p1 >>> 32
  let hypsBv := hyps_concl &&& 0xFFFFFFFF#64
  let conclBv := hyps_concl >>> 32
  let o1Bv   := o1_o2 &&& 0xFFFFFFFF#64
  let o2Bv   := o1_o2 >>> 32
  let o3Bv   := o3_o4 &&& 0xFFFFFFFF#64
  let o4Bv   := o3_o4 >>> 32

  -- Shared `stepOk` header (`concl` is a closed `bool` term, `hyps` is a list):
  have hRuleLt11 : ruleBv.toNat < 11 := ‹_ < 11›
  have hConclLtNA : conclBv.toNat < nA := ‹conclBv.toNat < nA›
  have hHypsLtNA  : hypsBv.toNat < nA := ‹hypsBv.toNat < nA›
  let rConcl := (mem ((mem (bundlePtr + 2#64)).1 + conclBv)).2
  let rHyps  := (mem ((mem (bundlePtr + 2#64)).1 + hypsBv)).2
  have hCTmB : 4 ≤ ((mem rConcl).1 &&& 0xFF#64).toNat ∧ ((mem rConcl).1 &&& 0xFF#64).toNat < 9 := by
    have h := ‹(decide (4 ≤ ((mem rConcl).1 &&& 0xFF#64).toNat) && _) = true›
    simpa using h
  have hConclIsTm : (viewAt ar conclBv.toNat).isTm = true := by
    rw [(viewAt_extractHolArena hConclLtNA).1, decodeHolNode_view_isTm]; exact hCTmB
  have hConclRng0 : rngAt ar conclBv.toNat = 0 := by
    rw [(viewAt_extractHolArena hConclLtNA).2, ‹(((mem rConcl).1 >>> 8) &&& 0xFFFF#64) = 0#64›]; rfl
  let cTyBv := if 7 ≤ ((mem rConcl).1 &&& 0xFF#64).toNat then (mem rConcl).2 >>> 32 else (mem rConcl).2 &&& 0xFFFFFFFF#64
  have hMuxCTy : muxVal64 (~~~ltuMask64 ((mem rConcl).1 &&& 0xFF#64) 7#64)
      ((mem rConcl).2 >>> 32) ((mem rConcl).2 &&& 0xFFFFFFFF#64) = cTyBv := by
    unfold muxVal64; rw [leMask_bit0]; by_cases h7 : 7 ≤ ((mem rConcl).1 &&& 0xFF#64).toNat <;> simp [cTyBv, h7]
  have hCTyLtNA : cTyBv.toNat < nA := by
    have h := ‹(muxVal64 _ ((mem rConcl).2 >>> 32) ((mem rConcl).2 &&& 0xFFFFFFFF#64)).toNat < nA›
    rwa [hMuxCTy] at h
  have hConclBool : viewAt ar (tyAt ar conclBv.toNat) = .tyop0 NAME_BOOL := by
    have hTyEq : tyAt ar conclBv.toNat = cTyBv.toNat := by
      unfold tyAt; rw [(viewAt_extractHolArena hConclLtNA).1, decodeHolNode_view_ty hCTmB]
    rw [hTyEq, (viewAt_of_tag hCTyLtNA).2.1 (by simpa [hMuxCTy] using ‹(_ &&& 0xFF#64) = 1#64›)]
    have hn2 : ((mem (mem ((mem (bundlePtr + 2#64)).1 + cTyBv)).2).1 >>> 32) = 2#64 := by
      simpa [hMuxCTy] using ‹(_ >>> 32) = 2#64›
    rw [hn2]; rfl
  have hHypsIsList : (viewAt ar hypsBv.toNat).isList = true := by
    rw [(viewAt_extractHolArena hHypsLtNA).1, decodeHolNode_view_isList]
    have h := ‹(decide (((mem rHyps).1 &&& 0xFF#64) = 9#64) || decide (((mem rHyps).1 &&& 0xFF#64) = 10#64)) = true›
    simpa [Bool.or_eq_true, decide_eq_true_eq] using h

  dsimp only
  unfold stepOk
  change (((viewAt ar conclBv.toNat).isTm &&
    (viewAt ar (tyAt ar conclBv.toNat) == View.tyop0 NAME_BOOL) &&
    (rngAt ar conclBv.toNat == 0) &&
    (viewAt ar hypsBv.toNat).isList &&
    ruleOk D myIdx (decodeHolStep mem bundlePtr myIdx rule_aux p0_p1 hyps_concl o1_o2 o3_o4)) = true) ∧ _
  rw [hConclIsTm, hConclBool, hConclRng0, hHypsIsList]
  dsimp only [beq_self_eq_true, Bool.true_and]

  match hRN : ruleBv.toNat with
  | 0 =>
    have hR : ruleBv = 0#64 := BitVec.eq_of_toNat_eq hRN
    sop_fire; sop_prune_lets
    refine ⟨?_, fun h10 => by rw [hR] at h10; exact absurd h10 (by decide)⟩
    have hEqC := ‹ContractCallOk (zkHolContracts H QRun QRun) mem ⟨8#64, conclBv, bundlePtr, _, _, _, 0#64, []⟩› rfl
    dsimp only [zkHolContracts] at hEqC
    obtain ⟨cL, cR, cAl, hcL32, hcR32, _, hEqPartsC, hRetEqC⟩ := hEqC
    unfold ruleOk decodeHolStep; dsimp only; rw [hRN]
    change (match eqParts ar conclBv.toNat with | some (l, r, _) => l == r | none => false) = true
    rw [hEqPartsC]
    have hLR : BitVec.ofNat 64 cL = BitVec.ofNat 64 cR := by
      have h1 : (readHash4 mem _).1 = BitVec.ofNat 64 cL := congrArg Prod.fst hRetEqC
      have h2 : (readHash4 mem _).2.1 = BitVec.ofNat 64 cR := congrArg (·.2.1) hRetEqC
      rw [← h1, ← h2]
      simpa [readHash4, hR] using ‹_ = _›
    simp [nat_eq_of_bv64_lt32 hcL32 hcR32 hLR]
  | 1 =>
    have hR : ruleBv = 1#64 := BitVec.eq_of_toNat_eq hRN
    sop_fire; sop_prune_lets
    refine ⟨?_, fun h10 => by rw [hR] at h10; exact absurd h10 (by decide)⟩
    have hp0Lt : p0Bv.toNat < myIdx := ‹_›
    have hp1Lt : p1Bv.toNat < myIdx := ‹_›
    obtain ⟨s0H, s0C⟩ := stepAt_of_stepPinned (tbExt := tbExt) hStepPin (Nat.lt_trans hp0Lt hkLt)
    obtain ⟨s1H, s1C⟩ := stepAt_of_stepPinned (tbExt := tbExt) hStepPin (Nat.lt_trans hp1Lt hkLt)
    simp only [hR, decide_true, Bool.true_or, Bool.or_true, ↓reduceIte] at *
    have hEqC := ‹ContractCallOk (zkHolContracts H QRun QRun) mem ⟨8#64, conclBv, bundlePtr, _, _, _, 0#64, []⟩› rfl
    have hEq0 := ‹ContractCallOk (zkHolContracts H QRun QRun) mem ⟨8#64, (mem (mem ((mem (bundlePtr + 3#64)).1 + p0Bv)).2).2, bundlePtr, _, _, _, 0#64, []⟩› rfl
    have hEq1 := ‹ContractCallOk (zkHolContracts H QRun QRun) mem ⟨8#64, (mem (mem ((mem (bundlePtr + 3#64)).1 + p1Bv)).2).2, bundlePtr, _, _, _, 0#64, []⟩› rfl
    dsimp only [zkHolContracts] at hEqC hEq0 hEq1
    obtain ⟨cL, cR, cAl, hcL32, hcR32, hcAl32, hEPC, hRC⟩ := hEqC
    obtain ⟨e0L, e0R, e0Al, he0L32, he0R32, he0Al32, hEP0, hR0⟩ := hEq0
    obtain ⟨e1L, e1R, e1Al, he1L32, he1R32, he1Al32, hEP1, hR1⟩ := hEq1
    have hOb1 := obN_of_memoPinned (tbExt := tbExt) hMemoPin ‹o1Bv.toNat < nM›
      (expK := 8#64) (expC := 0#64)
      (expS := (mem (mem ((mem (bundlePtr + 3#64)).1 + p0Bv)).2).1) (expE := hypsBv)
      (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4])
    have hOb2 := obN_of_memoPinned (tbExt := tbExt) hMemoPin ‹o2Bv.toNat < nM›
      (expK := 8#64) (expC := 0#64)
      (expS := (mem (mem ((mem (bundlePtr + 3#64)).1 + p1Bv)).2).1) (expE := hypsBv)
      (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4])
    dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, ↓reduceIte] at hOb1 hOb2
    unfold ruleOk decodeHolStep; dsimp only; rw [hRN]
    change (decide (p0Bv.toNat < myIdx) && decide (p1Bv.toNat < myIdx) && _) = true
    rw [s0C, s1C, s0H, s1H]; dsimp only [readHash4] at s0C s1C s0H s1H ⊢
    rw [hEP0, hEP1, hEPC]
    dsimp only [readHash4] at hRC hR0 hR1
    have em : e0R = e1L := nat_eq_of_bv64_lt32 he0R32 he1L32 ((congrArg (·.2.1) hR0).symm.trans (‹_ = _›.trans (congrArg Prod.fst hR1)))
    have ea : e0Al = e1Al := nat_eq_of_bv64_lt32 he0Al32 he1Al32 ((congrArg (·.2.2.1) hR0).symm.trans (‹_ = _›.trans (congrArg (·.2.2.1) hR1)))
    have el : cL = e0L := nat_eq_of_bv64_lt32 hcL32 he0L32 ((congrArg Prod.fst hRC).symm.trans (‹_ = _›.trans (congrArg Prod.fst hR0)))
    have er : cR = e1R := nat_eq_of_bv64_lt32 hcR32 he1R32 ((congrArg (·.2.1) hRC).symm.trans (‹_ = _›.trans (congrArg (·.2.1) hR1)))
    have eca : cAl = e0Al := nat_eq_of_bv64_lt32 hcAl32 he0Al32 ((congrArg (·.2.2.1) hRC).symm.trans (‹_ = _›.trans (congrArg (·.2.2.1) hR0)))
    simp [hp0Lt, hp1Lt, em, ea, el, er, eca, hOb1, hOb2]
  | 2 =>
    have hR : ruleBv = 2#64 := BitVec.eq_of_toNat_eq hRN
    sop_fire; sop_prune_lets
    refine ⟨?_, fun h10 => by rw [hR] at h10; exact absurd h10 (by decide)⟩
    have hp0Lt : p0Bv.toNat < myIdx := ‹_›
    have hp1Lt : p1Bv.toNat < myIdx := ‹_›
    obtain ⟨s0H, s0C⟩ := stepAt_of_stepPinned (tbExt := tbExt) hStepPin (Nat.lt_trans hp0Lt hkLt)
    obtain ⟨s1H, s1C⟩ := stepAt_of_stepPinned (tbExt := tbExt) hStepPin (Nat.lt_trans hp1Lt hkLt)
    simp only [hR, muxVal64, maskOf_getLsbD_zero, decide_true, decide_false,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, ↓reduceIte, reduceCtorEq] at *
    have hEqC := ‹ContractCallOk (zkHolContracts H QRun QRun) mem ⟨8#64, conclBv, bundlePtr, _, _, _, 0#64, []⟩› rfl
    have hEq0 := ‹ContractCallOk (zkHolContracts H QRun QRun) mem ⟨8#64, (mem (mem ((mem (bundlePtr + 3#64)).1 + p0Bv)).2).2, bundlePtr, _, _, _, 0#64, []⟩› rfl
    have hEq1 := ‹ContractCallOk (zkHolContracts H QRun QRun) mem ⟨8#64, (mem (mem ((mem (bundlePtr + 3#64)).1 + p1Bv)).2).2, bundlePtr, _, _, _, 0#64, []⟩› rfl
    dsimp only [zkHolContracts] at hEqC hEq0 hEq1
    obtain ⟨cL, cR, cAl, hcL32, hcR32, hcAl32, hEPC, hRC⟩ := hEqC
    obtain ⟨e0L, e0R, e0Al, he0L32, he0R32, he0Al32, hEP0, hR0⟩ := hEq0
    obtain ⟨e1L, e1R, e1Al, he1L32, he1R32, he1Al32, hEP1, hR1⟩ := hEq1
    have hOb1 := obN_of_memoPinned (tbExt := tbExt) hMemoPin ‹o1Bv.toNat < nM›
      (expK := 8#64) (expC := 0#64)
      (expS := (mem (mem ((mem (bundlePtr + 3#64)).1 + p0Bv)).2).1) (expE := hypsBv)
      (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4])
    have hOb2 := obN_of_memoPinned (tbExt := tbExt) hMemoPin ‹o2Bv.toNat < nM›
      (expK := 8#64) (expC := 0#64)
      (expS := (mem (mem ((mem (bundlePtr + 3#64)).1 + p1Bv)).2).1) (expE := hypsBv)
      (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4])
    dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, ↓reduceIte] at hOb1 hOb2
    dsimp only [readHash4] at hRC hR0 hR1 s0C s1C s0H s1H
    have he0AlBv : (mem (_ ^^^ 1#64)).1 = BitVec.ofNat 64 e0Al := congrArg (·.2.2.1) hR0
    have hcLBv : (mem _).1 = BitVec.ofNat 64 cL := congrArg Prod.fst hRC
    have hcRBv : (mem _).2 = BitVec.ofNat 64 cR := congrArg (·.2.1) hRC
    have vn1 := (viewAt_of_tag (idx := (readHash4 mem _).2.2.1) ‹_ < nA›).2.2.2.1 ‹_ = 3#64›
    have vn2 := (viewAt_of_tag (idx := (readHash4 mem _).1) ‹_ < nA›).2.2.2.2.2.2.2.1 ‹_ = 7#64›
    have vn3 := (viewAt_of_tag (idx := (readHash4 mem _).2.1) ‹_ < nA›).2.2.2.2.2.2.2.1 ‹_ = 7#64›
    unfold ruleOk decodeHolStep; dsimp only; rw [hRN]
    change (decide (p0Bv.toNat < myIdx) && decide (p1Bv.toNat < myIdx) && _) = true
    rw [s0C, s1C, s0H, s1H, hEP0, hEP1, hEPC]
    have hE0AlNat : (readHash4 mem _).2.2.1.toNat = e0Al := by
      rw [congrArg (·.2.2.1) hR0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hCLNat : (readHash4 mem _).1.toNat = cL := by
      rw [congrArg Prod.fst hRC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hCRNat : (readHash4 mem _).2.1.toNat = cR := by
      rw [congrArg (·.2.1) hRC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hE0AlNat] at vn1; rw [hCLNat] at vn2; rw [hCRNat] at vn3
    rw [vn1, vn2, vn3]
    simp_all only [readHash4, Prod.mk.injEq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hcL32 (by decide : 2 ^ 32 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans hcR32 (by decide : 2 ^ 32 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans hcAl32 (by decide : 2 ^ 32 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans he0L32 (by decide : 2 ^ 32 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans he0R32 (by decide : 2 ^ 32 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans he0Al32 (by decide : 2 ^ 32 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans he1L32 (by decide : 2 ^ 32 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans he1R32 (by decide : 2 ^ 32 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans he1Al32 (by decide : 2 ^ 32 < 2 ^ 64)),
      NAME_ARROW, beq_self_eq_true, Bool.and_self, decide_true]
  | 3 =>
    have hR : ruleBv = 3#64 := BitVec.eq_of_toNat_eq hRN
    sop_fire; sop_prune_lets
    refine ⟨?_, fun h10 => by rw [hR] at h10; exact absurd h10 (by decide)⟩
    have hp0Lt : p0Bv.toNat < myIdx := ‹_›
    obtain ⟨s0H, s0C⟩ := stepAt_of_stepPinned (tbExt := tbExt) hStepPin (Nat.lt_trans hp0Lt hkLt)
    simp only [hR, muxVal64, maskOf_getLsbD_zero, decide_true, decide_false,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, ↓reduceIte, reduceCtorEq] at *
    have hEqC := ‹ContractCallOk (zkHolContracts H QRun QRun) mem ⟨8#64, conclBv, bundlePtr, _, _, _, 0#64, []⟩› rfl
    have hEq0 := ‹ContractCallOk (zkHolContracts H QRun QRun) mem ⟨8#64, (mem (mem ((mem (bundlePtr + 3#64)).1 + p0Bv)).2).2, bundlePtr, _, _, _, 0#64, []⟩› rfl
    dsimp only [zkHolContracts] at hEqC hEq0
    obtain ⟨cL, cR, cAl, hcL32, hcR32, hcAl32, hEPC, hRC⟩ := hEqC
    obtain ⟨e0L, e0R, e0Al, he0L32, he0R32, he0Al32, hEP0, hR0⟩ := hEq0
    have hOb1 := obD_of_memoPinned (tbExt := tbExt) hMemoPin ‹o1Bv.toNat < nM›
      (expK := 1#64) (expC := 0#64) (expE := auxBv)
      (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4])
    have hOb2 := obD_of_memoPinned (tbExt := tbExt) hMemoPin ‹o2Bv.toNat < nM›
      (expK := 1#64) (expC := 0#64) (expE := auxBv)
      (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4])
    have hOb3 := obN_of_memoPinned (tbExt := tbExt) hMemoPin ‹o3Bv.toNat < nM›
      (expK := 9#64) (expC := 0#64)
      (expS := (mem (mem ((mem (bundlePtr + 3#64)).1 + p0Bv)).2).1) (expE := auxBv)
      (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4])
    have hOb4 := obN_of_memoPinned (tbExt := tbExt) hMemoPin ‹o4Bv.toNat < nM›
      (expK := 8#64) (expC := 0#64)
      (expS := (mem (mem ((mem (bundlePtr + 3#64)).1 + p0Bv)).2).1) (expE := hypsBv)
      (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4])
    dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, ↓reduceIte] at hOb1 hOb2 hOb3 hOb4
    have vn1 := (viewAt_of_tag (idx := auxBv) ‹auxBv.toNat < nA›).2.2.2.2.2.1 ‹_ = 5#64›
    have vn2 := (viewAt_of_tag ‹_ < nA›).2.2.2.1 ‹_ = 3#64›
    have vn3 := (viewAt_of_tag ‹_ < nA›).2.2.2.2.2.2.2.2.1 ‹_ = 8#64›
    have vcr := (viewAt_of_tag ‹_ < nA›).2.2.2.2.2.2.2.2.1 ‹_ = 8#64›
    unfold ruleOk decodeHolStep; dsimp only; rw [hRN]
    dsimp only [reduceCtorEq, or_self, ↓reduceIte]
    change (decide (p0Bv.toNat < myIdx) && _) = true
    dsimp only [readHash4] at hRC hR0 s0C s0H
    rw [s0C, s0H, vn1, hEP0, hEPC]
    have hCAlNat : ((mem (_ ^^^ 1#64)).1).toNat = cAl := by
      rw [congrArg (·.2.2.1) hRC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hCLNat : ((mem _).1).toNat = cL := by
      rw [congrArg Prod.fst hRC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hCRNat : ((mem _).2).toNat = cR := by
      rw [congrArg (·.2.1) hRC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hCAlNat] at vn2; rw [hCLNat] at vn3; rw [hCRNat] at vcr
    rw [vn3, vcr, vn2]
    simp_all only [readHash4, Prod.mk.injEq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hcL32 (by decide : 2 ^ 32 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans hcR32 (by decide : 2 ^ 32 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans hcAl32 (by decide : 2 ^ 32 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans he0L32 (by decide : 2 ^ 32 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans he0R32 (by decide : 2 ^ 32 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans he0Al32 (by decide : 2 ^ 32 < 2 ^ 64)),
      NAME_ARROW, beq_self_eq_true, Bool.and_self, decide_true]
  | 4 =>
    have hR : ruleBv = 4#64 := BitVec.eq_of_toNat_eq hRN
    sop_fire; sop_prune_lets
    refine ⟨?_, fun h10 => by rw [hR] at h10; exact absurd h10 (by decide)⟩
    simp only [hR, muxVal64, maskOf_getLsbD_zero, decide_true, decide_false,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, ↓reduceIte, reduceCtorEq] at *
    have hEqC := ‹ContractCallOk (zkHolContracts H QRun QRun) mem ⟨8#64, conclBv, bundlePtr, _, _, _, 0#64, []⟩› rfl
    dsimp only [zkHolContracts] at hEqC
    obtain ⟨cL, cR, cAl, hcL32, hcR32, hcAl32, hEPC, hRC⟩ := hEqC
    have hOb1 := obD_of_memoPinned (tbExt := tbExt) hMemoPin ‹o1Bv.toNat < nM›
      (expK := 0#64) (expC := 0#64)
      (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4])
    dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, ↓reduceIte] at hOb1
    dsimp only [readHash4] at hRC
    have vn1 := (viewAt_of_tag ‹_ < nA›).2.2.2.2.2.2.2.1 ‹_ = 7#64›
    have vn2 := (viewAt_of_tag ‹_ < nA›).2.2.2.2.2.2.2.2.1 ‹_ = 8#64›
    have vn3 := (viewAt_of_tag ‹_ < nA›).2.2.2.1 ‹_ = 3#64›
    unfold ruleOk decodeHolStep; dsimp only; rw [hRN]
    change (match eqParts ar conclBv.toNat with | some (L, res, cod) => _ | none => false) = true
    rw [hEPC]
    have hCLNat : ((mem _).1).toNat = cL := by
      rw [congrArg Prod.fst hRC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hCLNat] at vn1
    rw [vn1, vn2, vn3]
    simp_all only [readHash4, Prod.mk.injEq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hcL32 (by decide : 2 ^ 32 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans hcR32 (by decide : 2 ^ 32 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans hcAl32 (by decide : 2 ^ 32 < 2 ^ 64)),
      NAME_ARROW, beq_self_eq_true, Bool.and_self]
  | 5 =>
    have hR : ruleBv = 5#64 := BitVec.eq_of_toNat_eq hRN
    sop_fire; sop_prune_lets
    refine ⟨?_, fun h10 => by rw [hR] at h10; exact absurd h10 (by decide)⟩
    simp only [hR, decide_false, Bool.not_false] at *
    have hOb1 := obN_of_memoPinned (tbExt := tbExt) hMemoPin ‹o1Bv.toNat < nM›
      (expK := 7#64) (expC := 0#64) (expS := hypsBv) (expE := conclBv)
      (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4])
    dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, ↓reduceIte] at hOb1
    unfold ruleOk decodeHolStep; dsimp only; rw [hRN]
    exact hOb1
  | 6 =>
    have hR : ruleBv = 6#64 := BitVec.eq_of_toNat_eq hRN
    sop_fire; sop_prune_lets
    refine ⟨?_, fun h10 => by rw [hR] at h10; exact absurd h10 (by decide)⟩
    have hp0Lt : p0Bv.toNat < myIdx := ‹_›
    have hp1Lt : p1Bv.toNat < myIdx := ‹_›
    obtain ⟨s0H, s0C⟩ := stepAt_of_stepPinned (tbExt := tbExt) hStepPin (Nat.lt_trans hp0Lt hkLt)
    obtain ⟨s1H, s1C⟩ := stepAt_of_stepPinned (tbExt := tbExt) hStepPin (Nat.lt_trans hp1Lt hkLt)
    simp only [hR, muxVal64, maskOf_getLsbD_zero, decide_true, decide_false,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, ↓reduceIte, reduceCtorEq] at *
    have hEq0 := ‹ContractCallOk (zkHolContracts H QRun QRun) mem ⟨8#64, (mem (mem ((mem (bundlePtr + 3#64)).1 + p0Bv)).2).2, bundlePtr, _, _, _, 0#64, []⟩› rfl
    dsimp only [zkHolContracts] at hEq0
    obtain ⟨e0L, e0R, e0Al, he0L32, he0R32, he0Al32, hEP0, hR0⟩ := hEq0
    have hOb1 := obN_of_memoPinned (tbExt := tbExt) hMemoPin ‹o1Bv.toNat < nM›
      (expK := 8#64) (expC := 0#64)
      (expS := (mem (mem ((mem (bundlePtr + 3#64)).1 + p0Bv)).2).1) (expE := hypsBv)
      (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4])
    have hOb2 := obN_of_memoPinned (tbExt := tbExt) hMemoPin ‹o2Bv.toNat < nM›
      (expK := 8#64) (expC := 0#64)
      (expS := (mem (mem ((mem (bundlePtr + 3#64)).1 + p1Bv)).2).1) (expE := hypsBv)
      (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4])
    dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, ↓reduceIte] at hOb1 hOb2
    dsimp only [readHash4] at hR0 s0C s1C s0H s1H
    have vn1 := (viewAt_of_tag ‹_ < nA›).2.1 ‹_ = 1#64›
    have hE0AlNat : ((mem (_ ^^^ 1#64)).1).toNat = e0Al := by
      rw [congrArg (·.2.2.1) hR0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hE0AlNat] at vn1
    unfold ruleOk decodeHolStep; dsimp only; rw [hRN]
    change (decide (p0Bv.toNat < myIdx) && decide (p1Bv.toNat < myIdx) && _) = true
    rw [s0C, s1C, s0H, s1H, hEP0, vn1]
    simp_all only [readHash4, Prod.mk.injEq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans he0L32 (by decide : 2 ^ 32 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans he0R32 (by decide : 2 ^ 32 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans he0Al32 (by decide : 2 ^ 32 < 2 ^ 64)),
      NAME_BOOL, beq_self_eq_true, Bool.and_self, decide_true]
  | 7 =>
    have hR : ruleBv = 7#64 := BitVec.eq_of_toNat_eq hRN
    sop_fire; sop_prune_lets
    refine ⟨?_, fun h10 => by rw [hR] at h10; exact absurd h10 (by decide)⟩
    have hp0Lt : p0Bv.toNat < myIdx := ‹_›
    have hp1Lt : p1Bv.toNat < myIdx := ‹_›
    obtain ⟨s0H, s0C⟩ := stepAt_of_stepPinned (tbExt := tbExt) hStepPin (Nat.lt_trans hp0Lt hkLt)
    obtain ⟨s1H, s1C⟩ := stepAt_of_stepPinned (tbExt := tbExt) hStepPin (Nat.lt_trans hp1Lt hkLt)
    simp only [hR, muxVal64, maskOf_getLsbD_zero, decide_true, decide_false,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, ↓reduceIte, reduceCtorEq] at *
    have hEqC := ‹ContractCallOk (zkHolContracts H QRun QRun) mem ⟨8#64, conclBv, bundlePtr, _, _, _, 0#64, []⟩› rfl
    dsimp only [zkHolContracts] at hEqC
    obtain ⟨cL, cR, cAl, hcL32, hcR32, hcAl32, hEPC, hRC⟩ := hEqC
    have hOb1 := obN_of_memoPinned (tbExt := tbExt) hMemoPin ‹o1Bv.toNat < nM›
      (expK := 8#64)
      (expC := (mem (mem ((mem (bundlePtr + 3#64)).1 + p1Bv)).2).2 + 1#64)
      (expS := (mem (mem ((mem (bundlePtr + 3#64)).1 + p0Bv)).2).1) (expE := hypsBv)
      (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4])
    have hOb2 := obN_of_memoPinned (tbExt := tbExt) hMemoPin ‹o2Bv.toNat < nM›
      (expK := 8#64)
      (expC := (mem (mem ((mem (bundlePtr + 3#64)).1 + p0Bv)).2).2 + 1#64)
      (expS := (mem (mem ((mem (bundlePtr + 3#64)).1 + p1Bv)).2).1) (expE := hypsBv)
      (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4])
    dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, ↓reduceIte] at hOb1 hOb2
    dsimp only [readHash4] at hRC s0C s1C s0H s1H
    have vn1 := (viewAt_of_tag ‹_ < nA›).2.1 ‹_ = 1#64›
    have hCAlNat : ((mem (_ ^^^ 1#64)).1).toNat = cAl := by
      rw [congrArg (·.2.2.1) hRC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hCAlNat] at vn1
    have hS0EqCL : (mem (mem ((mem (bundlePtr + 3#64)).1 + p0Bv)).2).2 = BitVec.ofNat 64 cL :=
      ‹_ = _›.symm.trans (congrArg Prod.fst hRC)
    have hS1EqCR : (mem (mem ((mem (bundlePtr + 3#64)).1 + p1Bv)).2).2 = BitVec.ofNat 64 cR :=
      ‹_ = _›.symm.trans (congrArg (·.2.1) hRC)
    have hAddS0 : ((mem (mem ((mem (bundlePtr + 3#64)).1 + p0Bv)).2).2 + 1#64).toNat =
        (mem (mem ((mem (bundlePtr + 3#64)).1 + p0Bv)).2).2.toNat + 1 := by
      rw [hS0EqCL, BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 by decide]
      omega
    have hAddS1 : ((mem (mem ((mem (bundlePtr + 3#64)).1 + p1Bv)).2).2 + 1#64).toNat =
        (mem (mem ((mem (bundlePtr + 3#64)).1 + p1Bv)).2).2.toNat + 1 := by
      rw [hS1EqCR, BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 by decide]
      omega
    rw [hAddS1] at hOb1; rw [hAddS0] at hOb2
    unfold ruleOk decodeHolStep; dsimp only; rw [hRN]
    change (decide (p0Bv.toNat < myIdx) && decide (p1Bv.toNat < myIdx) && _) = true
    rw [s0C, s1C, s0H, s1H, hEPC, vn1]
    simp_all only [readHash4, Prod.mk.injEq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hcL32 (by decide : 2 ^ 32 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans hcR32 (by decide : 2 ^ 32 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans hcAl32 (by decide : 2 ^ 32 < 2 ^ 64)),
      NAME_BOOL, beq_self_eq_true, Bool.and_self, decide_true]
  | 8 =>
    have hR : ruleBv = 8#64 := BitVec.eq_of_toNat_eq hRN
    sop_fire; sop_prune_lets
    refine ⟨?_, fun h10 => by rw [hR] at h10; exact absurd h10 (by decide)⟩
    have hp0Lt : p0Bv.toNat < myIdx := ‹_›
    obtain ⟨s0H, s0C⟩ := stepAt_of_stepPinned (tbExt := tbExt) hStepPin (Nat.lt_trans hp0Lt hkLt)
    simp only [hR, decide_true, decide_false, Bool.true_or, Bool.or_true,
      Bool.false_or, Bool.or_false, Bool.not_false, ↓reduceIte, reduceCtorEq] at *
    have hOb1 := obD_of_memoPinned (tbExt := tbExt) hMemoPin ‹o1Bv.toNat < nM›
      (expK := 6#64) (expC := 0#64)
      (expS := (mem (mem ((mem (bundlePtr + 3#64)).1 + p0Bv)).2).2) (expE := auxBv) (expD := conclBv)
      (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4])
    have hOb2 := obD_of_memoPinned (tbExt := tbExt) hMemoPin ‹o2Bv.toNat < nM›
      (expK := 10#64) (expC := 0#64)
      (expS := (mem (mem ((mem (bundlePtr + 3#64)).1 + p0Bv)).2).1) (expE := auxBv) (expD := hypsBv)
      (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4])
    dsimp only [normalizeMemoEnv, reduceCtorEq, true_or, or_true, ↓reduceIte] at hOb1 hOb2
    dsimp only [readHash4] at s0H s0C
    unfold ruleOk decodeHolStep; dsimp only; rw [hRN]
    dsimp only [reduceCtorEq, true_or, ↓reduceIte]
    change (decide (p0Bv.toNat < myIdx) && _) = true
    rw [s0C, s0H]
    simp [hp0Lt, hOb1, hOb2]
  | 9 =>
    have hR : ruleBv = 9#64 := BitVec.eq_of_toNat_eq hRN
    sop_fire; sop_prune_lets
    refine ⟨?_, fun h10 => by rw [hR] at h10; exact absurd h10 (by decide)⟩
    have hp0Lt : p0Bv.toNat < myIdx := ‹_›
    obtain ⟨s0H, s0C⟩ := stepAt_of_stepPinned (tbExt := tbExt) hStepPin (Nat.lt_trans hp0Lt hkLt)
    simp only [hR, decide_true, decide_false, Bool.true_or, Bool.or_true,
      Bool.false_or, Bool.or_false, Bool.not_false, ↓reduceIte, reduceCtorEq] at *
    have hOb1 := obD_of_memoPinned (tbExt := tbExt) hMemoPin ‹o1Bv.toNat < nM›
      (expK := 5#64) (expC := 0#64)
      (expS := (mem (mem ((mem (bundlePtr + 3#64)).1 + p0Bv)).2).2) (expE := auxBv) (expD := conclBv)
      (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4])
    have hOb2 := obD_of_memoPinned (tbExt := tbExt) hMemoPin ‹o2Bv.toNat < nM›
      (expK := 10#64) (expC := 1#64)
      (expS := (mem (mem ((mem (bundlePtr + 3#64)).1 + p0Bv)).2).1) (expE := auxBv) (expD := hypsBv)
      (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4])
    dsimp only [normalizeMemoEnv, reduceCtorEq, true_or, or_true, ↓reduceIte] at hOb1 hOb2
    dsimp only [readHash4] at s0H s0C
    unfold ruleOk decodeHolStep; dsimp only; rw [hRN]
    dsimp only [reduceCtorEq, or_true, ↓reduceIte]
    change (decide (p0Bv.toNat < myIdx) && _) = true
    rw [s0C, s0H]
    simp [hp0Lt, hOb1, hOb2]
  | 10 =>
    have hR : ruleBv = 10#64 := BitVec.eq_of_toNat_eq hRN
    sop_fire; sop_elim_hashes; sop_prune_lets
    simp only [hR, muxVal64, maskOf_getLsbD_zero, decide_true, decide_false,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, Bool.not_false,
      ↓reduceIte, reduceCtorEq] at *
    let o1Rec := (mem ((mem (bundlePtr + 2#64)).2 + o1Bv)).2
    let o1S   := (mem (o1Rec ^^^ 1#64)).1 &&& 0xFFFFFFFF#64
    have hO1SLtNA : o1S.toNat < nA := ‹_ < nA›
    have hOb1 := obN_of_memoPinned (tbExt := tbExt) hMemoPin ‹o1Bv.toNat < nM›
      (expK := 8#64) (expC := 0#64) (expS := o1S) (expE := hypsBv)
      (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4]) (by simpa [readHash4])
    dsimp only [normalizeMemoEnv, reduceCtorEq, or_self, ↓reduceIte] at hOb1
    -- 1. Prove `ruleOk = true` via `filtRange_getElem?_at`:
    have hIsAxK : isHolAxiomStepAt mem bundlePtr myIdx = true := by
      unfold isHolAxiomStepAt
      dsimp only
      rw [← hItemEq]
      dsimp only [readHash4]
      exact beq_iff_eq.mpr hR
    have hAxsGet : D.axs[(holAxiomStepIndices mem bundlePtr myIdx).length]? =
        some (o1S.toNat, conclBv.toNat) := by
      unfold D extractHolDag holAxiomStepIndices
      dsimp only
      rw [List.getElem?_map, filtRange_getElem?_at (isHolAxiomStepAt mem bundlePtr) hkLt hIsAxK]
      dsimp only [Option.map_some, Option.some.injEq]
      unfold holAxiomPairAt
      dsimp only
      rw [← hItemEq]
      rfl
    refine ⟨?_, ?_⟩
    · unfold ruleOk decodeHolStep; dsimp only; rw [hRN]
      dsimp only [↓reduceIte]
      change (match D.axs[(holAxiomStepIndices mem bundlePtr myIdx).length]? with
        | some (ah, ac) => ac == conclBv.toNat && obN D o1Bv.toNat 8 ah hypsBv.toNat 0
        | none => false) = true
      rw [hAxsGet]
      simp [hOb1]
    · -- 2. Prove `R_AXIOM` Merkle opening against `readHash4 mem bundlePtr`:
      intro _
      have hArLen : D.w.ar.length = nA := by
        simpa [D, extractHolDag, extractHolWitness] using extractHolArena_length mem bundlePtr
      have hAhAr : (holAxiomPairAt mem bundlePtr myIdx).1 < D.w.ar.length := by
        unfold holAxiomPairAt; dsimp only; rw [← hItemEq, hArLen]; exact hO1SLtNA
      have hAcAr : (holAxiomPairAt mem bundlePtr myIdx).2 < D.w.ar.length := by
        unfold holAxiomPairAt; dsimp only; rw [← hItemEq, hArLen]; exact hConclLtNA
      have hOpen := ‹ContractCallOk (zkHolContracts H QRun QRun) mem ⟨2#64, _, _, _, _, _, 0#64, []⟩› rfl
      dsimp only [zkHolContracts] at hOpen
      obtain ⟨path, hPLen, hPIdx, hPBlocks, hPClimb⟩ := hOpen
      let thDBv := (mem (bundlePtr + 13#64)).1 &&& 0xFF#64
      have hThDLt16 : thDBv.toNat < 65536 := by
        rw [BitVec.toNat_and, show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide,
            Nat.and_two_pow_sub_one_eq_mod]; omega
      have hAuxLt48 : auxBv.toNat < 2 ^ 48 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := rule_aux.isLt; omega
      obtain ⟨uD, uI⟩ := pack_depth_idx_16 hThDLt16 hAuxLt48
      obtain ⟨hReq0, hReq1⟩ := ‹mem _ = (thDBv ||| (auxBv <<< 16), _) ∧ mem (_ ^^^ 1#64) = (bundlePtr, 0#64)›
      rw [hReq0, hReq1, uD, uI] at hPLen hPIdx hPClimb
      dsimp only at hPClimb
      rw [hPLen] at hPIdx
      refine ⟨hAhAr, hAcAr, hPIdx, path, hPLen, ?_⟩
      unfold holAxiomPairAt; dsimp only; rw [← hItemEq]; dsimp only [readHash4]
      unfold semAt extractHolSemAt; dsimp only
      rw [bv64_ofNat_toNat o1S, bv64_ofNat_toNat conclBv, bv64_ofNat_toNat auxBv]
      obtain ⟨hLeaf0, hLeaf1⟩ := ‹mem _ = _ ∧ mem (_ ^^^ 1#64) = _›
      rw [readHash4_of_alloc hLeaf0 hLeaf1] at hPClimb hPBlocks
      simp_all only [readHash4, hashPair, hashPairBlock, and_self]
  | _ + 11 => omega


end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zhStepSrc_satisfies
