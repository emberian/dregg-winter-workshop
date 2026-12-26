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

/-! ### R6 word reductions

Equalities on the complete masks consumed by the region, for arbitrary headers,
tags and lookup flags. No premise assumes the row was produced by the builder.
The memory identity concerns the values used by the checker on the same heap.
The shorter read deliberately uses one fewer arena port. -/

theorem memo_use_bit_exact (shifted : BitVec 64) :
    maskOf (shifted.getLsbD 0) = neZeroMask64 (shifted &&& 1#64) := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases shifted.getLsbD 0 <;> decide

theorem memo_env_masks_exact (kind tag flag : BitVec 64) :
    let k0 := isZeroMask64 kind
    let k1 := isZeroMask64 (kind ^^^ 1#64)
    let k2 := isZeroMask64 (kind ^^^ 2#64)
    let ty := isZeroMask64 (kind ^^^ 4#64) &&& isZeroMask64 tag
    let fv := isZeroMask64 (kind ^^^ 6#64) &&& isZeroMask64 (tag ^^^ 5#64)
    let need := ty ^^^ fv
    (k0 ^^^ k1 ^^^ k2) = (k0 ||| (k1 ||| k2)) ∧
    need = (ty ||| fv) ∧
    (need &&& ~~~(isZeroMask64 flag)) = ((ty ||| fv) &&& neZeroMask64 flag) := by
  have inv : ~~~(isZeroMask64 flag) = neZeroMask64 flag := by
    by_cases hz : flag = 0#64 <;> simp [isZeroMask64, neZeroMask64, maskOf, hz]
  dsimp only
  constructor
  · by_cases h0 : kind = 0#64
    · subst kind; decide
    by_cases h1 : kind = 1#64
    · subst kind; decide
    simp [isZeroMask64, BitVec.xor_eq_zero_iff, maskOf, h0, h1]
  · suffices h :
        (isZeroMask64 (kind ^^^ 4#64) &&& isZeroMask64 tag) ^^^
          (isZeroMask64 (kind ^^^ 6#64) &&& isZeroMask64 (tag ^^^ 5#64)) =
        (isZeroMask64 (kind ^^^ 4#64) &&& isZeroMask64 tag) |||
          (isZeroMask64 (kind ^^^ 6#64) &&& isZeroMask64 (tag ^^^ 5#64)) by
      exact ⟨h, by rw [h, inv]⟩
    by_cases h4 : kind = 4#64
    · subst kind; simp [isZeroMask64, maskOf]
    simp [isZeroMask64, BitVec.xor_eq_zero_iff, maskOf, h4]

theorem memo_read_pair_exact (mem : Heap) (p : BitVec 64) (enabled : Bool) :
    (if enabled then mem p else (0#64, 0#64)) =
      (if enabled then ((readHash4 mem p).1, (readHash4 mem p).2.1) else (0#64, 0#64)) := by
  cases enabled <;> rfl

/-- Both an active citation with higher header bits set and an inactive one. -/
theorem memo_use_bit_examples :
    maskOf ((7#64).getLsbD 0) = BitVec.allOnes 64 ∧
    maskOf ((6#64).getLsbD 0) = 0#64 ∧ neZeroMask64 6#64 ≠ 0#64 := by decide

section MemoFoldElab
open Lean Meta Elab Tactic

/-- Heap words in the form elaborated proof text has: pair projections as `Prod.fst`/`Prod.snd`
applications, `readHash4 mem p` unfolded, and each projection of a literal pair reduced. -/
private def memoWords (e : Lean.Expr) : MetaM Lean.Expr :=
  Meta.transform e (post := fun e => do
    match e with
    | .proj ``Prod 0 s => return .visit (← mkAppM ``Prod.fst #[s])
    | .proj ``Prod 1 s => return .visit (← mkAppM ``Prod.snd #[s])
    | _ =>
      if e.isAppOfArity ``readHash4 2 then
        if let some e' ← unfoldDefinition? e then return .visit e'.headBeta
      if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
        let p := e.appArg!
        if p.isAppOfArity ``Prod.mk 4 then
          return .visit (if e.isAppOfArity ``Prod.fst 3 then p.getArg! 2 else p.appArg!)
      return .continue)

/-- Replaces, in the order they were introduced, each occurrence of a `let` abbreviation's value by
the abbreviation. -/
private def memoFoldExpr (abbrevs : Array LocalDecl) (e : Lean.Expr) : MetaM Lean.Expr := do
  let mut t ← memoWords (← instantiateMVars e)
  for d in abbrevs do
    let v ← memoWords (← instantiateMVars d.value)
    let a ← withTransparency .instances <| kabstract t v
    if a.hasLooseBVars then t := a.instantiate1 d.toExpr
  return t

/-- The specification side of a memo row: the goal (`memoOk` unfolded) and every hypothesis about
the arena or the witness (`viewAt`, `dstAt`, `ptrOk`, ...) are stated over the proof's `let`
abbreviations (`cutBv`, `sA`, `W`, ...) instead of the heap words they name, so a fact stated over
the abbreviations rewrites them. The region's own facts (`sop_bvcgen`'s) are left as they are. -/
elab "memo_fold" : tactic => withMainContext do
  let specConsts := [``extractHolWitness, ``extractHolArena, ``viewAt, ``rngAt, ``dstAt, ``ptrOk,
    ``lookTy, ``lookFv]
  let lctx ← getLCtx
  let abbrevs := lctx.foldl (init := #[]) fun acc d =>
    if d.isLet && !d.isImplementationDetail then acc.push d else acc
  let mut goal ← getMainGoal
  for d in lctx do
    if d.isImplementationDetail || d.isLet then continue
    let ty ← instantiateMVars d.type
    unless (ty.find? fun e => e.isConst && specConsts.contains e.constName!).isSome do continue
    let ty' ← memoFoldExpr (abbrevs.filter (·.index < d.index)) ty
    if ty' != ty then goal ← goal.replaceLocalDeclDefEq d.fvarId ty'
  let tgt ← instantiateMVars (← goal.getType)
  let tgt' ← memoFoldExpr abbrevs tgt
  if tgt' != tgt then goal ← goal.replaceTargetDefEq tgt'
  replaceMainGoal [goal]

/-- `memo_fold at h₁ …`: the named hypotheses (region facts among them) stated over the proof's
`let` abbreviations. -/
elab "memo_fold" " at " hs:(ppSpace colGt ident)+ : tactic => withMainContext do
  let lctx ← getLCtx
  let abbrevs := lctx.foldl (init := #[]) fun acc d =>
    if d.isLet && !d.isImplementationDetail then acc.push d else acc
  let mut goal ← getMainGoal
  for h in hs do
    let d ← getLocalDeclFromUserName h.getId
    let ty ← instantiateMVars d.type
    let ty' ← memoFoldExpr (abbrevs.filter (·.index < d.index)) ty
    if ty' != ty then goal ← goal.replaceLocalDeclDefEq d.fvarId ty'
  replaceMainGoal [goal]

end MemoFoldElab

/-- `R_6 (HOL): zhMemoSrc` satisfies its `MemoEntryCert` contract (`PanZk.ZkHol.memoOk` across all 11 kinds `0..10`). -/
theorem zhMemoSrc_satisfies (H : Sponge64) (QRun : Block64 → Prop) :
    RegionSatisfiesContract zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun) zhMemoSrc := by
  refine regionSatisfiesContract_of_opsBWP0 zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun)
    zhMemoSrc (by decide +kernel) (by decide +kernel) ?_
  intro mem itemPtr bundlePtr fuelIn
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_prune_wires
  simp only [zkHolContracts, show zhMemoSrc.regionId = 6 by decide +kernel]
  obtain ⟨hRet0, hRet1⟩ := ‹mem _ = _ ∧ mem (_ ^^^ 1#64) = _›
  refine ⟨readHash4_of_alloc hRet0 hRet1, ?_⟩
  intro hTab hItemEq hIdxLt
  rw [← hItemEq]
  refine ⟨hTab, fun hMemoPin hEnvSort tbExt hTablesOk => ?_⟩
  let ar := extractHolArena mem bundlePtr
  let W  := extractHolWitness mem bundlePtr tbExt
  have hWar : (extractHolWitness mem bundlePtr tbExt).ar = extractHolArena mem bundlePtr := rfl
  let nA := ((mem (bundlePtr + 13#64)).2 &&& 0xFFFFF#64).toNat
  let nM := (((mem (bundlePtr + 13#64)).2 >>> 20) &&& 0xFFFFFF#64).toNat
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
  have hKindLt11 : kindBv.toNat < 11 := ‹kindBv.toNat < 11›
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
    have hKk : (mem itemPtr).2 &&& 0xFFFFFFFF#64 = 0#64 := hK
    sop_fire_zeta
    simp (config := { decide := true }) only [hKk, ↓reduceIte, decide_true, decide_false,
      Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false] at *
    have hEnvLtNA : envBv.toNat < nA := ‹envBv.toNat < nA›
    have hSTmB : 4 ≤ sTag.toNat ∧ sTag.toNat < 9 := by
      have h := ‹(decide (4 ≤ sTag.toNat) && decide (sTag.toNat < 9)) = true›
      simpa using h
    have hETmB : 4 ≤ ((mem (mem ((mem (bundlePtr + 2#64)).1 + envBv)).2).1 &&& 0xFF#64).toNat ∧
        ((mem (mem ((mem (bundlePtr + 2#64)).1 + envBv)).2).1 &&& 0xFF#64).toNat < 9 := by
      have h := ‹(decide (4 ≤ ((mem (mem ((mem (bundlePtr + 2#64)).1 + envBv)).2).1 &&& 0xFF#64).toNat) && _) = true›
      simpa [hK] using h
    have hSTm : (viewAt ar srcBv.toNat).isTm = true := by
      rw [(viewAt_extractHolArena hSrcLtNA).1, decodeHolNode_view_isTm]; exact hSTmB
    have hETm : (viewAt ar envBv.toNat).isTm = true := by
      rw [(viewAt_extractHolArena hEnvLtNA).1, decodeHolNode_view_isTm]; exact hETmB
    unfold memoOk decodeHolMRow; rw [hWar]
    dsimp only [normalizeMemoEnv]
    rw [hKN]
    memo_fold
    change ( (viewAt ar srcBv.toNat).isTm && (viewAt ar envBv.toNat).isTm && _ ) = true
    rw [hSTm, hETm]; simp only [Bool.true_and]
    rw [hRngS]
    by_cases hRngLe : sRng.toNat ≤ cutBv.toNat
    · sop_fire_zeta
      simp [hRngLe, congrArg BitVec.toNat ‹dstBv = srcBv›]
    · sop_fire_zeta
      simp only [hRngLe, ↓reduceIte]
      match hST : sTag.toNat with
      | 4 =>
        have hSTBv : sTag = 4#64 := BitVec.eq_of_toNat_eq hST
        sop_fire_zeta
        rw [vS.2.2.2.2.1 hSTBv]; simp [congrArg BitVec.toNat ‹dstBv = srcBv›]
      | 5 =>
        have hSTBv : sTag = 5#64 := BitVec.eq_of_toNat_eq hST
        sop_fire_zeta
        rw [vS.2.2.2.2.2.1 hSTBv]; simp [congrArg BitVec.toNat ‹dstBv = srcBv›]
      | 6 =>
        have hSTBv : sTag = 6#64 := BitVec.eq_of_toNat_eq hST
        sop_fire_zeta
        rw [vS.2.2.2.2.2.2.1 hSTBv]
        by_cases hEqC : sA.toNat = cutBv.toNat
        · have hEqBv : sA = cutBv := BitVec.eq_of_toNat_eq hEqC
          have hNotGt : ¬ cutBv.toNat < sA.toNat := by omega
          sop_fire_zeta
          simp [hEqC, congrArg BitVec.toNat ‹dstBv = envBv›]
        · have hNeBv : sA ≠ cutBv := fun e => hEqC (congrArg BitVec.toNat e)
          by_cases hGtC : cutBv.toNat < sA.toNat
          · sop_fire_zeta
            have hSub1 : dA.toNat = sA.toNat - 1 := by
              have hN := congrArg BitVec.toNat (show dA = sA - 1#64 from ‹_›)
              rw [hN, BitVec.toNat_sub, show (1#64 : BitVec 64).toNat = 1 by decide]
              have := sA.isLt; omega
            rw [vD.2.2.2.2.2.2.1 (‹dTag = sTag›.trans hSTBv), hSub1, congrArg BitVec.toNat ‹dB = sB›]
            simp [hEqC, hGtC]
          · have hLtC : sA.toNat < cutBv.toNat := by omega
            sop_fire_zeta
            simp [hEqC, hGtC, congrArg BitVec.toNat ‹dstBv = srcBv›]
      | 7 =>
        have hSTBv : sTag = 7#64 := BitVec.eq_of_toNat_eq hST
        sop_fire_zeta; sop_mux_facts; sop_fire_zeta
        rw [vS.2.2.2.2.2.2.2.1 hSTBv, vD.2.2.2.2.2.2.2.1 (‹dTag = sTag›.trans hSTBv)]
        obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
          (expK := 0#64) (expC := cutBv) (expS := sA) (expE := envBv)
          (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
          (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        obtain ⟨hp2, hd2⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
          (expK := 0#64) (expC := cutBv) (expS := sB) (expE := envBv)
          (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
          (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        memo_fold
        simp [normalizeMemoEnv] at hp1 hp2
        have hDA : dA.toNat = dstAt W m1Bv.toNat := by
          rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dA = _›
        have hDB : dB.toNat = dstAt W m2Bv.toNat := by
          rw [hd2]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
        simp [hp1, hp2, hDA, hDB, congrArg BitVec.toNat ‹dC = sC›]
      | 8 =>
        have hSTBv : sTag = 8#64 := BitVec.eq_of_toNat_eq hST
        sop_fire_zeta; sop_mux_facts; sop_fire_zeta
        rw [vS.2.2.2.2.2.2.2.2.1 hSTBv, vD.2.2.2.2.2.2.2.2.1 (‹dTag = sTag›.trans hSTBv)]
        obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
          (expK := 0#64) (expC := cutBv + 1#64) (expS := sB) (expE := envBv)
          (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
          (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        memo_fold
        rw [hCutIncNat] at hp1
        simp [normalizeMemoEnv] at hp1
        have hDB : dB.toNat = dstAt W m1Bv.toNat := by
          rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
        simp [hp1, hDB, congrArg BitVec.toNat ‹dA = sA›, congrArg BitVec.toNat ‹dC = sC›]
      | 0 | 1 | 2 | 3 | _ + 9 => omega
  | 1 =>
    have hK : kindBv = 1#64 := BitVec.eq_of_toNat_eq hKN
    have hKk : (mem itemPtr).2 &&& 0xFFFFFFFF#64 = 1#64 := hK
    sop_fire_zeta
    simp (config := { decide := true }) only [hKk, ↓reduceIte, decide_true, decide_false,
      Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false] at *
    have hEnvLtNA : envBv.toNat < nA := ‹envBv.toNat < nA›
    let rE := (mem ((mem (bundlePtr + 2#64)).1 + envBv)).2
    have vE := viewAt_of_tag hEnvLtNA
    have hETag5 : ((mem rE).1 &&& 0xFF#64) = 5#64 := by assumption
    have hSTmB : 4 ≤ sTag.toNat ∧ sTag.toNat < 9 := by
      have h := ‹(decide (4 ≤ sTag.toNat) && decide (sTag.toNat < 9)) = true›
      simpa using h
    unfold memoOk decodeHolMRow; rw [hWar]
    dsimp only [normalizeMemoEnv]
    rw [hKN]
    memo_fold
    change (match viewAt ar envBv.toNat with | .fvar vn vty => _ | _ => false) = true
    rw [vE.2.2.2.2.2.1 hETag5]; dsimp only
    match hST : sTag.toNat with
    | 4 =>
      have hSTBv : sTag = 4#64 := BitVec.eq_of_toNat_eq hST
      sop_fire_zeta
      rw [vS.2.2.2.2.1 hSTBv]; simp [congrArg BitVec.toNat ‹dstBv = srcBv›]
    | 5 =>
      have hSTBv : sTag = 5#64 := BitVec.eq_of_toNat_eq hST
      sop_fire_zeta
      rw [vS.2.2.2.2.2.1 hSTBv]; dsimp only
      by_cases hFvEq : sA.toNat = ((mem rE).1 >>> 32).toNat ∧ sB.toNat = ((mem rE).2 &&& 0xFFFFFFFF#64).toNat
      · have hAEq : sA = ((mem rE).1 >>> 32) := by
          simpa [hK] using BitVec.eq_of_toNat_eq hFvEq.1
        have hBEq : sB = ((mem rE).2 &&& 0xFFFFFFFF#64) := by
          simpa [hK] using BitVec.eq_of_toNat_eq hFvEq.2
        sop_fire_zeta
        rw [vD.2.2.2.2.2.2.1 ‹dTag = 6#64›]
        rw [if_pos hFvEq]
        simp [congrArg BitVec.toNat ‹dA = cutBv›, congrArg BitVec.toNat ‹dB = ((mem rE).2 &&& 0xFFFFFFFF#64)›]
      · have hNotBoth : ¬ (sA = ((mem rE).1 >>> 32) ∧
            sB = ((mem rE).2 &&& 0xFFFFFFFF#64)) := by
          rintro ⟨h1, h2⟩
          exact hFvEq ⟨by simpa [hK] using congrArg BitVec.toNat h1, by simpa [hK] using congrArg BitVec.toNat h2⟩
        by_cases h1 : sA = ((mem rE).1 >>> 32)
        · have h2 : sB ≠ ((mem rE).2 &&& 0xFFFFFFFF#64) :=
            fun h => hNotBoth ⟨h1, h⟩
          sop_fire_zeta
          rw [if_neg hFvEq]; simp [congrArg BitVec.toNat ‹dstBv = srcBv›]
        · sop_fire_zeta
          rw [if_neg hFvEq]; simp [congrArg BitVec.toNat ‹dstBv = srcBv›]
    | 6 =>
      have hSTBv : sTag = 6#64 := BitVec.eq_of_toNat_eq hST
      sop_fire_zeta
      rw [vS.2.2.2.2.2.2.1 hSTBv]; simp [congrArg BitVec.toNat ‹dstBv = srcBv›]
    | 7 =>
      have hSTBv : sTag = 7#64 := BitVec.eq_of_toNat_eq hST
      sop_fire_zeta; sop_mux_facts; sop_fire_zeta
      rw [vS.2.2.2.2.2.2.2.1 hSTBv, vD.2.2.2.2.2.2.2.1 (‹dTag = sTag›.trans hSTBv)]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (expK := 1#64) (expC := cutBv) (expS := sA) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      obtain ⟨hp2, hd2⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
        (expK := 1#64) (expC := cutBv) (expS := sB) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      memo_fold
      simp [normalizeMemoEnv] at hp1 hp2
      have hDA : dA.toNat = dstAt W m1Bv.toNat := by rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dA = _›
      have hDB : dB.toNat = dstAt W m2Bv.toNat := by rw [hd2]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
      simp [hp1, hp2, hDA, hDB, congrArg BitVec.toNat ‹dC = sC›]
    | 8 =>
      have hSTBv : sTag = 8#64 := BitVec.eq_of_toNat_eq hST
      sop_fire_zeta; sop_mux_facts; sop_fire_zeta
      rw [vS.2.2.2.2.2.2.2.2.1 hSTBv, vD.2.2.2.2.2.2.2.2.1 (‹dTag = sTag›.trans hSTBv)]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (expK := 1#64) (expC := cutBv + 1#64) (expS := sB) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      memo_fold
      rw [hCutIncNat] at hp1
      simp [normalizeMemoEnv] at hp1
      have hDB : dB.toNat = dstAt W m1Bv.toNat := by rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
      simp [hp1, hDB, congrArg BitVec.toNat ‹dA = sA›, congrArg BitVec.toNat ‹dC = sC›]
    | 0 | 1 | 2 | 3 | _ + 9 => omega
  | 2 =>
    have hK : kindBv = 2#64 := BitVec.eq_of_toNat_eq hKN
    have hKk : (mem itemPtr).2 &&& 0xFFFFFFFF#64 = 2#64 := hK
    sop_fire_zeta
    simp (config := { decide := true }) only [hKk, ↓reduceIte, decide_true, decide_false,
      Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false] at *
    have hEnvLtNA : envBv.toNat < nA := ‹envBv.toNat < nA›
    let rE := (mem ((mem (bundlePtr + 2#64)).1 + envBv)).2
    have vE := viewAt_of_tag hEnvLtNA
    have hETag5 : ((mem rE).1 &&& 0xFF#64) = 5#64 := by assumption
    have hSTmB : 4 ≤ sTag.toNat ∧ sTag.toNat < 9 := by
      have h := ‹(decide (4 ≤ sTag.toNat) && decide (sTag.toNat < 9)) = true›
      simpa using h
    unfold memoOk decodeHolMRow; rw [hWar]
    dsimp only [normalizeMemoEnv]
    rw [hKN]
    memo_fold
    change (match viewAt ar envBv.toNat with | .fvar vn vty => _ | _ => false) = true
    rw [vE.2.2.2.2.2.1 hETag5]; dsimp only
    match hST : sTag.toNat with
    | 4 =>
      have hSTBv : sTag = 4#64 := BitVec.eq_of_toNat_eq hST
      rw [vS.2.2.2.2.1 hSTBv]
    | 5 =>
      have hSTBv : sTag = 5#64 := BitVec.eq_of_toNat_eq hST
      sop_fire_zeta
      rw [vS.2.2.2.2.2.1 hSTBv]
      have hNotEq : (!(decide (sA = ((mem rE).1 >>> 32)) && decide (sB = ((mem rE).2 &&& 0xFFFFFFFF#64)))) = true := by
        simpa [hK] using ‹(!(decide (sA = _) && decide (sB = _))) = true›
      rw [Bool.not_eq_true'] at hNotEq
      have hNePair : ¬ (sA.toNat = ((mem rE).1 >>> 32).toNat ∧ sB.toNat = ((mem rE).2 &&& 0xFFFFFFFF#64).toNat) := by
        rintro ⟨e1, e2⟩
        have b1 : decide (sA = ((mem rE).1 >>> 32)) = true := decide_eq_true (BitVec.eq_of_toNat_eq e1)
        have b2 : decide (sB = ((mem rE).2 &&& 0xFFFFFFFF#64)) = true := decide_eq_true (BitVec.eq_of_toNat_eq e2)
        rw [b1, b2] at hNotEq; simp at hNotEq
      simp only [hNePair, decide_false, Bool.not_false]
    | 6 =>
      have hSTBv : sTag = 6#64 := BitVec.eq_of_toNat_eq hST
      rw [vS.2.2.2.2.2.2.1 hSTBv]
    | 7 =>
      have hSTBv : sTag = 7#64 := BitVec.eq_of_toNat_eq hST
      sop_fire_zeta; sop_mux_facts; sop_fire_zeta
      rw [vS.2.2.2.2.2.2.2.1 hSTBv]
      obtain ⟨hp1, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (expK := 2#64) (expC := 0#64) (expS := sA) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      obtain ⟨hp2, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
        (expK := 2#64) (expC := 0#64) (expS := sB) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      memo_fold
      simp [normalizeMemoEnv] at hp1 hp2
      simp [hp1, hp2]
    | 8 =>
      have hSTBv : sTag = 8#64 := BitVec.eq_of_toNat_eq hST
      sop_fire_zeta; sop_mux_facts; sop_fire_zeta
      rw [vS.2.2.2.2.2.2.2.2.1 hSTBv]
      obtain ⟨hp1, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (expK := 2#64) (expC := 0#64) (expS := sB) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      memo_fold
      simpa [normalizeMemoEnv] using hp1
    | 0 | 1 | 2 | 3 | _ + 9 => omega
  | 3 =>
    have hK : kindBv = 3#64 := BitVec.eq_of_toNat_eq hKN
    have hKk : (mem itemPtr).2 &&& 0xFFFFFFFF#64 = 3#64 := hK
    sop_fire_zeta
    simp (config := { decide := true }) only [hKk, ↓reduceIte, decide_true, decide_false,
      Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false] at *
    have hSTmB : 4 ≤ sTag.toNat ∧ sTag.toNat < 9 := by
      have h := ‹(decide (4 ≤ sTag.toNat) && decide (sTag.toNat < 9)) = true›
      simpa using h
    have hSTm : (viewAt ar srcBv.toNat).isTm = true := by
      rw [(viewAt_extractHolArena hSrcLtNA).1, decodeHolNode_view_isTm]; exact hSTmB
    unfold memoOk decodeHolMRow; rw [hWar]
    dsimp only [normalizeMemoEnv]
    rw [hKN]
    memo_fold
    change ((viewAt ar srcBv.toNat).isTm && _) = true
    rw [hSTm]; simp only [Bool.true_and]
    rw [hRngS]
    by_cases hRngLe : sRng.toNat ≤ cutBv.toNat
    · simp [hRngLe]
    · sop_fire_zeta
      simp only [hRngLe, ↓reduceIte]
      match hST : sTag.toNat with
      | 4 => rw [vS.2.2.2.2.1 (BitVec.eq_of_toNat_eq hST)]
      | 5 => rw [vS.2.2.2.2.2.1 (BitVec.eq_of_toNat_eq hST)]
      | 6 =>
        have hSTBv : sTag = 6#64 := BitVec.eq_of_toNat_eq hST
        sop_fire_zeta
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
        sop_fire_zeta; sop_mux_facts; sop_fire_zeta
        rw [vS.2.2.2.2.2.2.2.1 hSTBv]
        obtain ⟨hp1, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
          (expK := 3#64) (expC := cutBv) (expS := sA) (expE := envBv)
          (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
          (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        obtain ⟨hp2, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
          (expK := 3#64) (expC := cutBv) (expS := sB) (expE := envBv)
          (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
          (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        memo_fold
        simp [normalizeMemoEnv] at hp1 hp2
        simp [hp1, hp2]
      | 8 =>
        have hSTBv : sTag = 8#64 := BitVec.eq_of_toNat_eq hST
        sop_fire_zeta; sop_mux_facts; sop_fire_zeta
        rw [vS.2.2.2.2.2.2.2.2.1 hSTBv]
        obtain ⟨hp1, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
          (expK := 3#64) (expC := cutBv + 1#64) (expS := sB) (expE := envBv)
          (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
          (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        memo_fold
        rw [hCutIncNat] at hp1
        simpa [normalizeMemoEnv] using hp1
      | 0 | 1 | 2 | 3 | _ + 9 => omega
  | 4 =>
    have hK : kindBv = 4#64 := BitVec.eq_of_toNat_eq hKN
    have hKk : (mem itemPtr).2 &&& 0xFFFFFFFF#64 = 4#64 := hK
    sop_fire_zeta
    simp (config := { decide := true }) only [hKk, ↓reduceIte, decide_true, decide_false,
      Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false] at *
    have hSTLt4 : sTag.toNat < 4 := ‹sTag.toNat < (4#64).toNat›
    unfold memoOk decodeHolMRow; rw [hWar]
    dsimp only [normalizeMemoEnv]
    rw [hKN]
    memo_fold
    match hST : sTag.toNat with
    | 0 =>
      have hSTBv : sTag = 0#64 := BitVec.eq_of_toNat_eq hST
      sop_fire_zeta
      rw [vS.1 hSTBv]; dsimp only
      let eid := (envBv &&& 0x3FFFFFFF#64).toNat
      have hEid30 : eid < 2 ^ 30 := by
        dsimp only [eid]; rw [BitVec.toNat_and, show (0x3FFFFFFF#64 : BitVec 64).toNat = 2 ^ 30 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod]; omega
      have hSA32 : sA.toNat < 2 ^ 32 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := (mem rS).1.isLt; omega
      have hQKeyEq : ((muxVal64 (isZeroMask64 (4#64 ^^^ 6#64) &&& isZeroMask64 (sTag ^^^ 5#64)) srcBv sA &&&
          0xFFFFFFFF#64) ||| (((envBv &&& 0x3FFFFFFF#64) ||| (0x40000000#64 |||
          muxVal64 (isZeroMask64 (4#64 ^^^ 6#64) &&& isZeroMask64 (sTag ^^^ 5#64)) 0x80000000#64 0#64)) <<< 32)) =
          encodeHolEnvKey64 false eid sA.toNat := by
        rw [show isZeroMask64 (4#64 ^^^ 6#64) = 0#64 by decide, BitVec.zero_and]
        unfold encodeHolEnvKey64 muxVal64
        dsimp only [eid]
        rw [bv64_ofNat_toNat, bv64_ofNat_toNat]
        simp [BitVec.and_assoc]
      let eIdxBv := envLookWord &&& 0xFFFFFFFF#64
      have hEIdxBv : BitVec.ofNat 64 eIdxBv.toNat = eIdxBv := bv64_ofNat_toNat _
      by_cases hHit : (envLookWord >>> 32) = 0#64
      · -- Miss:
        sop_fire_zeta
        have hLo := ‹(if _ then (mem _).1 else 0#64).toNat < _›
        have hHi := ‹_ < (if _ then (mem _).1 else 0#64).toNat›
        memo_fold at hLo hHi
        have hE1Lt : (eIdxBv + 1#64).toNat < ((mem (bundlePtr + 13#64)).1 >>> 40).toNat := ‹_›
        have hNEnv24 : ((mem (bundlePtr + 13#64)).1 >>> 40).toNat < 2 ^ 24 := by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := (mem (bundlePtr + 13#64)).1.isLt; omega
        have hEIdxLt24 : eIdxBv.toNat < 2 ^ 24 := by
          have : eIdxBv.toNat < 2 ^ 32 := by
            rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
                Nat.and_two_pow_sub_one_eq_mod]; omega
          have hAdd : (eIdxBv + 1#64).toNat = eIdxBv.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide]; exact Nat.mod_eq_of_lt (by omega)
          omega
        have hE1Nat : (eIdxBv + 1#64).toNat = eIdxBv.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide]; exact Nat.mod_eq_of_lt (by omega)
        have hE1Bv : BitVec.ofNat 64 (eIdxBv.toNat + 1) = eIdxBv + 1#64 := by rw [← hE1Nat, bv64_ofNat_toNat]
        have hMiss := envTableSorted_lookTy_miss (tbExt := tbExt) hEnvSort
          (eIdx := eIdxBv.toNat) (by rwa [← hE1Nat])
          (by rw [hEIdxBv, ← hQKeyEq]; simpa [hSTBv, hHit, isZeroMask64, neZeroMask64, maskOf] using hLo)
          (by rw [hE1Bv, ← hQKeyEq]; simpa [hSTBv, hHit, isZeroMask64, neZeroMask64, maskOf] using hHi)
        change (match lookTy W eid sA.toNat with | some p => dstBv.toNat == p.2 | none => dstBv.toNat == srcBv.toNat) = true
        rw [hMiss]; simp [congrArg BitVec.toNat ‹dstBv = srcBv›]
      · -- Hit:
        have hHitNe : envLookWord >>> 32 ≠ 0#64 := hHit
        sop_fire_zeta
        have hKeyF := ‹(if _ then (mem _).1 else 0#64) = _›
        have hDstF := ‹dstBv = (if _ then (mem _).2 else 0#64)›
        memo_fold at hKeyF hDstF
        have hELt : eIdxBv.toNat < ((mem (bundlePtr + 13#64)).1 >>> 40).toNat := ‹_›
        have hHitEq := envTableSorted_lookTy_hit (tbExt := tbExt) hEnvSort hEid30 hSA32 hELt
          (vLo := (mem (mem ((mem (bundlePtr + 3#64)).2 + eIdxBv)).2).2)
          (by rw [hEIdxBv, ← hQKeyEq]; simpa [hSTBv, hHit, isZeroMask64, neZeroMask64, maskOf] using hKeyF)
          (by rw [hEIdxBv])
        change (match lookTy W eid sA.toNat with | some p => dstBv.toNat == p.2 | none => dstBv.toNat == srcBv.toNat) = true
        rw [hHitEq]; dsimp only
        have hDstV : dstBv = (mem (mem ((mem (bundlePtr + 3#64)).2 + eIdxBv)).2).2 := by
          simpa [hSTBv, hHit, isZeroMask64, neZeroMask64, maskOf] using hDstF
        simp [congrArg BitVec.toNat hDstV]
    | 1 =>
      have hSTBv : sTag = 1#64 := BitVec.eq_of_toNat_eq hST
      sop_fire_zeta
      rw [vS.2.1 hSTBv]; simp [congrArg BitVec.toNat ‹dstBv = srcBv›]
    | 2 =>
      have hSTBv : sTag = 2#64 := BitVec.eq_of_toNat_eq hST
      sop_fire_zeta; sop_mux_facts; sop_fire_zeta
      rw [vS.2.2.1 hSTBv, vD.2.2.1 (‹dTag = sTag›.trans hSTBv)]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (expK := 4#64) (expC := 0#64) (expS := sB) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      memo_fold
      simp [normalizeMemoEnv] at hp1
      have hDB : dB.toNat = dstAt W m1Bv.toNat := by rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
      simp [hp1, hDB, congrArg BitVec.toNat ‹dA = sA›]
    | 3 =>
      have hSTBv : sTag = 3#64 := BitVec.eq_of_toNat_eq hST
      sop_fire_zeta; sop_mux_facts; sop_fire_zeta
      rw [vS.2.2.2.1 hSTBv, vD.2.2.2.1 (‹dTag = sTag›.trans hSTBv)]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (expK := 4#64) (expC := 0#64) (expS := sB) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      obtain ⟨hp2, hd2⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
        (expK := 4#64) (expC := 0#64) (expS := sC) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      memo_fold
      simp [normalizeMemoEnv] at hp1 hp2
      have hDB : dB.toNat = dstAt W m1Bv.toNat := by rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
      have hDC : dC.toNat = dstAt W m2Bv.toNat := by rw [hd2]; simpa [readHash4] using congrArg BitVec.toNat ‹dC = _›
      simp [hp1, hp2, hDB, hDC, congrArg BitVec.toNat ‹dA = sA›]
    | _ + 4 => omega
  | 5 =>
    have hK : kindBv = 5#64 := BitVec.eq_of_toNat_eq hKN
    have hKk : (mem itemPtr).2 &&& 0xFFFFFFFF#64 = 5#64 := hK
    sop_fire_zeta
    simp (config := { decide := true }) only [hKk, ↓reduceIte, decide_true, decide_false,
      Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false] at *
    have hSTmB : 4 ≤ sTag.toNat ∧ sTag.toNat < 9 := by
      have h := ‹(decide (4 ≤ sTag.toNat) && decide (sTag.toNat < 9)) = true›
      simpa using h
    unfold memoOk decodeHolMRow; rw [hWar]
    dsimp only [normalizeMemoEnv]
    rw [hKN]
    memo_fold
    match hST : sTag.toNat with
    | 4 =>
      have hSTBv : sTag = 4#64 := BitVec.eq_of_toNat_eq hST
      sop_fire_zeta; sop_mux_facts; sop_fire_zeta
      rw [vS.2.2.2.2.1 hSTBv, vD.2.2.2.2.1 (‹dTag = sTag›.trans hSTBv)]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (expK := 4#64) (expC := 0#64) (expS := sB) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      memo_fold
      simp [normalizeMemoEnv] at hp1
      have hDB : dB.toNat = dstAt W m1Bv.toNat := by rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
      simp [hp1, hDB, congrArg BitVec.toNat ‹dA = sA›]
    | 5 =>
      have hSTBv : sTag = 5#64 := BitVec.eq_of_toNat_eq hST
      sop_fire_zeta; sop_mux_facts; sop_fire_zeta
      rw [vS.2.2.2.2.2.1 hSTBv, vD.2.2.2.2.2.1 (‹dTag = sTag›.trans hSTBv)]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (expK := 4#64) (expC := 0#64) (expS := sB) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      memo_fold
      simp [normalizeMemoEnv] at hp1
      have hDB : dB.toNat = dstAt W m1Bv.toNat := by rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
      simp [hp1, hDB, congrArg BitVec.toNat ‹dA = sA›]
    | 6 =>
      have hSTBv : sTag = 6#64 := BitVec.eq_of_toNat_eq hST
      sop_fire_zeta; sop_mux_facts; sop_fire_zeta
      rw [vS.2.2.2.2.2.2.1 hSTBv, vD.2.2.2.2.2.2.1 (‹dTag = sTag›.trans hSTBv)]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (expK := 4#64) (expC := 0#64) (expS := sB) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      memo_fold
      simp [normalizeMemoEnv] at hp1
      have hDB : dB.toNat = dstAt W m1Bv.toNat := by rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
      simp [hp1, hDB, congrArg BitVec.toNat ‹dA = sA›]
    | 7 =>
      have hSTBv : sTag = 7#64 := BitVec.eq_of_toNat_eq hST
      sop_fire_zeta; sop_mux_facts; sop_fire_zeta
      rw [vS.2.2.2.2.2.2.2.1 hSTBv, vD.2.2.2.2.2.2.2.1 (‹dTag = sTag›.trans hSTBv)]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (expK := 5#64) (expC := 0#64) (expS := sA) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      obtain ⟨hp2, hd2⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
        (expK := 5#64) (expC := 0#64) (expS := sB) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      obtain ⟨hp3, hd3⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m3Bv.toNat < myIdx›
        (expK := 4#64) (expC := 0#64) (expS := sC) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      memo_fold
      simp [normalizeMemoEnv] at hp1 hp2 hp3
      have hDA : dA.toNat = dstAt W m1Bv.toNat := by rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dA = _›
      have hDB : dB.toNat = dstAt W m2Bv.toNat := by rw [hd2]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
      have hDC : dC.toNat = dstAt W m3Bv.toNat := by rw [hd3]; simpa [readHash4] using congrArg BitVec.toNat ‹dC = _›
      simp [hp1, hp2, hp3, hDA, hDB, hDC]
    | 8 =>
      have hSTBv : sTag = 8#64 := BitVec.eq_of_toNat_eq hST
      sop_fire_zeta; sop_mux_facts; sop_fire_zeta
      rw [vS.2.2.2.2.2.2.2.2.1 hSTBv, vD.2.2.2.2.2.2.2.2.1 (‹dTag = sTag›.trans hSTBv)]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (expK := 4#64) (expC := 0#64) (expS := sA) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      obtain ⟨hp2, hd2⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
        (expK := 5#64) (expC := 0#64) (expS := sB) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      obtain ⟨hp3, hd3⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m3Bv.toNat < myIdx›
        (expK := 4#64) (expC := 0#64) (expS := sC) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      memo_fold
      simp [normalizeMemoEnv] at hp1 hp2 hp3
      have hDA : dA.toNat = dstAt W m1Bv.toNat := by rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dA = _›
      have hDB : dB.toNat = dstAt W m2Bv.toNat := by rw [hd2]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
      have hDC : dC.toNat = dstAt W m3Bv.toNat := by rw [hd3]; simpa [readHash4] using congrArg BitVec.toNat ‹dC = _›
      simp [hp1, hp2, hp3, hDA, hDB, hDC]
    | 0 | 1 | 2 | 3 | _ + 9 => omega
  | 6 =>
    have hK : kindBv = 6#64 := BitVec.eq_of_toNat_eq hKN
    have hKk : (mem itemPtr).2 &&& 0xFFFFFFFF#64 = 6#64 := hK
    sop_fire_zeta
    simp (config := { decide := true }) only [hKk, ↓reduceIte, decide_true, decide_false,
      Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false] at *
    have hSTmB : 4 ≤ sTag.toNat ∧ sTag.toNat < 9 := by
      have h := ‹(decide (4 ≤ sTag.toNat) && decide (sTag.toNat < 9)) = true›
      simpa using h
    unfold memoOk decodeHolMRow; rw [hWar]
    dsimp only [normalizeMemoEnv]
    rw [hKN]
    memo_fold
    match hST : sTag.toNat with
    | 4 =>
      have hSTBv : sTag = 4#64 := BitVec.eq_of_toNat_eq hST
      sop_fire_zeta
      rw [vS.2.2.2.2.1 hSTBv]; simp [congrArg BitVec.toNat ‹dstBv = srcBv›]
    | 5 =>
      have hSTBv : sTag = 5#64 := BitVec.eq_of_toNat_eq hST
      sop_fire_zeta
      have hViewFv := vS.2.2.2.2.2.1 hSTBv
      rw [hViewFv]; dsimp only
      let eid := (envBv &&& 0x3FFFFFFF#64).toNat
      have hEid30 : eid < 2 ^ 30 := by
        dsimp only [eid]; rw [BitVec.toNat_and, show (0x3FFFFFFF#64 : BitVec 64).toNat = 2 ^ 30 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod]; omega
      have hSrcAr : srcBv.toNat < ar.length := by rwa [extractHolArena_length]
      have hQKeyEq : ((muxVal64 (isZeroMask64 (6#64 ^^^ 6#64) &&& isZeroMask64 (sTag ^^^ 5#64)) srcBv sA &&&
          0xFFFFFFFF#64) ||| (((envBv &&& 0x3FFFFFFF#64) ||| (0x40000000#64 |||
          muxVal64 (isZeroMask64 (6#64 ^^^ 6#64) &&& isZeroMask64 (sTag ^^^ 5#64)) 0x80000000#64 0#64)) <<< 32)) =
          encodeHolEnvKey64 true eid srcBv.toNat := by
        rw [show isZeroMask64 (6#64 ^^^ 6#64) &&& isZeroMask64 (sTag ^^^ 5#64) = BitVec.allOnes 64 by
          rw [hSTBv]; decide]
        unfold encodeHolEnvKey64 muxVal64
        dsimp only [eid]
        rw [bv64_ofNat_toNat, bv64_ofNat_toNat]
        simp [BitVec.and_assoc]
      let eIdxBv := envLookWord &&& 0xFFFFFFFF#64
      have hEIdxBv : BitVec.ofNat 64 eIdxBv.toNat = eIdxBv := bv64_ofNat_toNat _
      by_cases hHit : (envLookWord >>> 32) = 0#64
      · sop_fire_zeta
        have hLo := ‹(if _ then (mem _).1 else 0#64).toNat < _›
        have hHi := ‹_ < (if _ then (mem _).1 else 0#64).toNat›
        memo_fold at hLo hHi
        have hE1Lt : (eIdxBv + 1#64).toNat < ((mem (bundlePtr + 13#64)).1 >>> 40).toNat := ‹_›
        have hNEnv24 : ((mem (bundlePtr + 13#64)).1 >>> 40).toNat < 2 ^ 24 := by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := (mem (bundlePtr + 13#64)).1.isLt; omega
        have hEIdxLt32 : eIdxBv.toNat < 2 ^ 32 := by
          rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
              Nat.and_two_pow_sub_one_eq_mod]; omega
        have hE1Nat : (eIdxBv + 1#64).toNat = eIdxBv.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide]; exact Nat.mod_eq_of_lt (by omega)
        have hE1Bv : BitVec.ofNat 64 (eIdxBv.toNat + 1) = eIdxBv + 1#64 := by rw [← hE1Nat, bv64_ofNat_toNat]
        have hMiss := envTableSorted_lookFv_miss (tbExt := tbExt) hEnvSort hTablesOk hViewFv
          (eIdx := eIdxBv.toNat) (by rwa [← hE1Nat])
          (by rw [hEIdxBv, ← hQKeyEq]; simpa [hSTBv, hHit, isZeroMask64, neZeroMask64, maskOf] using hLo)
          (by rw [hE1Bv, ← hQKeyEq]; simpa [hSTBv, hHit, isZeroMask64, neZeroMask64, maskOf] using hHi)
        change (match lookFv W eid sA.toNat sB.toNat with | some p => dstBv.toNat == p.2 | none => dstBv.toNat == srcBv.toNat) = true
        rw [hMiss]; simp [congrArg BitVec.toNat ‹dstBv = srcBv›]
      · have hHitNe : envLookWord >>> 32 ≠ 0#64 := hHit
        sop_fire_zeta
        have hKeyF := ‹(if _ then (mem _).1 else 0#64) = _›
        have hDstF := ‹dstBv = (if _ then (mem _).2 else 0#64)›
        memo_fold at hKeyF hDstF
        have hELt : eIdxBv.toNat < ((mem (bundlePtr + 13#64)).1 >>> 40).toNat := ‹_›
        have hHitEq := envTableSorted_lookFv_hit (tbExt := tbExt) hEnvSort hTablesOk hEid30 hSrcAr hViewFv hELt
          (vLo := (mem (mem ((mem (bundlePtr + 3#64)).2 + eIdxBv)).2).2)
          (by rw [hEIdxBv, ← hQKeyEq]; simpa [hSTBv, hHit, isZeroMask64, neZeroMask64, maskOf] using hKeyF)
          (by rw [hEIdxBv])
        change (match lookFv W eid sA.toNat sB.toNat with | some p => dstBv.toNat == p.2 | none => dstBv.toNat == srcBv.toNat) = true
        rw [hHitEq]; dsimp only
        have hDstV : dstBv = (mem (mem ((mem (bundlePtr + 3#64)).2 + eIdxBv)).2).2 := by
          simpa [hSTBv, hHit, isZeroMask64, neZeroMask64, maskOf] using hDstF
        simp [congrArg BitVec.toNat hDstV]
    | 6 =>
      have hSTBv : sTag = 6#64 := BitVec.eq_of_toNat_eq hST
      sop_fire_zeta
      rw [vS.2.2.2.2.2.2.1 hSTBv]; simp [congrArg BitVec.toNat ‹dstBv = srcBv›]
    | 7 =>
      have hSTBv : sTag = 7#64 := BitVec.eq_of_toNat_eq hST
      sop_fire_zeta; sop_mux_facts; sop_fire_zeta
      rw [vS.2.2.2.2.2.2.2.1 hSTBv, vD.2.2.2.2.2.2.2.1 (‹dTag = sTag›.trans hSTBv)]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (expK := 6#64) (expC := 0#64) (expS := sA) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      obtain ⟨hp2, hd2⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
        (expK := 6#64) (expC := 0#64) (expS := sB) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      memo_fold
      simp [normalizeMemoEnv] at hp1 hp2
      have hDA : dA.toNat = dstAt W m1Bv.toNat := by rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dA = _›
      have hDB : dB.toNat = dstAt W m2Bv.toNat := by rw [hd2]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
      simp [hp1, hp2, hDA, hDB, congrArg BitVec.toNat ‹dC = sC›]
    | 8 =>
      have hSTBv : sTag = 8#64 := BitVec.eq_of_toNat_eq hST
      sop_fire_zeta; sop_mux_facts; sop_fire_zeta
      rw [vS.2.2.2.2.2.2.2.2.1 hSTBv, vD.2.2.2.2.2.2.2.2.1 (‹dTag = sTag›.trans hSTBv)]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (expK := 6#64) (expC := 0#64) (expS := sB) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      memo_fold
      simp [normalizeMemoEnv] at hp1
      have hDB : dB.toNat = dstAt W m1Bv.toNat := by rw [hd1]; simpa [readHash4] using congrArg BitVec.toNat ‹dB = _›
      simp [hp1, hDB, congrArg BitVec.toNat ‹dA = sA›, congrArg BitVec.toNat ‹dC = sC›]
    | 0 | 1 | 2 | 3 | _ + 9 => omega
  | 7 =>
    have hK : kindBv = 7#64 := BitVec.eq_of_toNat_eq hKN
    have hKk : (mem itemPtr).2 &&& 0xFFFFFFFF#64 = 7#64 := hK
    sop_fire_zeta
    simp (config := { decide := true }) only [hKk, ↓reduceIte, decide_true, decide_false,
      Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false] at *
    have hSTBv : sTag = 10#64 := by simpa using ‹decide (sTag = 10#64) = true›
    unfold memoOk decodeHolMRow; rw [hWar]
    dsimp only [normalizeMemoEnv]
    rw [hKN]
    memo_fold
    change (match viewAt ar srcBv.toNat with | .hcons hd tl => _ | _ => false) = true
    rw [vS.2.2.2.2.2.2.2.2.2.2 hSTBv]; dsimp only
    by_cases hEqSA : envBv = sA
    · simp [congrArg BitVec.toNat hEqSA]
    · sop_fire_zeta; sop_mux_facts; sop_fire_zeta
      obtain ⟨hp1, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (expK := 7#64) (expC := 0#64) (expS := sB) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      memo_fold
      simp [normalizeMemoEnv] at hp1
      simp [hp1]
  | 8 =>
    have hK : kindBv = 8#64 := BitVec.eq_of_toNat_eq hKN
    have hKk : (mem itemPtr).2 &&& 0xFFFFFFFF#64 = 8#64 := hK
    sop_fire_zeta
    simp (config := { decide := true }) only [hKk, ↓reduceIte, decide_true, decide_false,
      Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false] at *
    have hListTag : sTag = 9#64 ∨ sTag = 10#64 := by
      have h := ‹(decide (sTag = 9#64) || decide (sTag = 10#64)) = true›
      simpa [Bool.or_eq_true, decide_eq_true_eq] using h
    unfold memoOk decodeHolMRow; rw [hWar]
    dsimp only [normalizeMemoEnv]
    rw [hKN]
    memo_fold
    change (match viewAt ar srcBv.toNat with | .hnil => true | .hcons hd tl => _ | _ => false) = true
    rcases hListTag with h9 | h10
    · rw [vS.2.2.2.2.2.2.2.2.2.1 h9]
    · rw [vS.2.2.2.2.2.2.2.2.2.2 h10]; dsimp only
      sop_fire_zeta; sop_mux_facts; sop_fire_zeta
      have hSA32 : sA.toNat < 2 ^ 32 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := (mem rS).1.isLt; omega
      have hSA1Nat : (sA + 1#64).toNat = sA.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide]; exact Nat.mod_eq_of_lt (by omega)
      by_cases hSkip : cutBv ≠ 0#64 ∧ sA + 1#64 = cutBv
      · sop_fire_zeta
        obtain ⟨hp2, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
          (expK := 8#64) (expC := cutBv) (expS := sB) (expE := envBv)
          (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
          (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        memo_fold
        simp [normalizeMemoEnv] at hp2
        have hCutNe0 : cutBv.toNat ≠ 0 := fun hz => hSkip.1 (BitVec.eq_of_toNat_eq hz)
        have hSAEq : sA.toNat = cutBv.toNat - 1 := by
          have := congrArg BitVec.toNat hSkip.2; rw [hSA1Nat] at this; omega
        simp [hCutNe0, hSAEq, hp2]
      · by_cases hC0 : cutBv = 0#64
        · sop_fire_zeta; sop_mux_facts; sop_fire_zeta
          obtain ⟨hp1, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
            (expK := 7#64) (expC := 0#64) (expS := envBv) (expE := sA)
            (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
            (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
          obtain ⟨hp2, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
            (expK := 8#64) (expC := 0#64) (expS := sB) (expE := envBv)
            (by simp only [readHash4]; assumption) (by simp only [readHash4]; rw [← hC0]; assumption)
            (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
          memo_fold
          simp [normalizeMemoEnv] at hp1 hp2
          simp [hC0, hp1, hp2]
        · have hNe1 : sA + 1#64 ≠ cutBv := fun h => hSkip ⟨hC0, h⟩
          sop_fire_zeta; sop_mux_facts; sop_fire_zeta
          obtain ⟨hp1, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
            (expK := 7#64) (expC := 0#64) (expS := envBv) (expE := sA)
            (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
            (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
          obtain ⟨hp2, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
            (expK := 8#64) (expC := cutBv) (expS := sB) (expE := envBv)
            (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
            (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
          memo_fold
          simp [normalizeMemoEnv] at hp1 hp2
          simp [hp1, hp2]
  | 9 =>
    have hK : kindBv = 9#64 := BitVec.eq_of_toNat_eq hKN
    have hKk : (mem itemPtr).2 &&& 0xFFFFFFFF#64 = 9#64 := hK
    sop_fire_zeta
    simp (config := { decide := true }) only [hKk, ↓reduceIte, decide_true, decide_false,
      Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false] at *
    have hListTag : sTag = 9#64 ∨ sTag = 10#64 := by
      have h := ‹(decide (sTag = 9#64) || decide (sTag = 10#64)) = true›
      simpa [Bool.or_eq_true, decide_eq_true_eq] using h
    unfold memoOk decodeHolMRow; rw [hWar]
    dsimp only [normalizeMemoEnv]
    rw [hKN]
    memo_fold
    change (match viewAt ar srcBv.toNat with | .hnil => true | .hcons hd tl => _ | _ => false) = true
    rcases hListTag with h9 | h10
    · rw [vS.2.2.2.2.2.2.2.2.2.1 h9]
    · rw [vS.2.2.2.2.2.2.2.2.2.2 h10]
      sop_fire_zeta; sop_mux_facts; sop_fire_zeta
      obtain ⟨hp1, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (expK := 2#64) (expC := 0#64) (expS := sA) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      obtain ⟨hp2, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
        (expK := 9#64) (expC := 0#64) (expS := sB) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      memo_fold
      simp [normalizeMemoEnv] at hp1 hp2
      simp [hp1, hp2]
  | 10 =>
    have hK : kindBv = 10#64 := BitVec.eq_of_toNat_eq hKN
    have hKk : (mem itemPtr).2 &&& 0xFFFFFFFF#64 = 10#64 := hK
    sop_fire_zeta
    simp (config := { decide := true }) only [hKk, ↓reduceIte, decide_true, decide_false,
      Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false] at *
    have hListTag : sTag = 9#64 ∨ sTag = 10#64 := by
      have h := ‹(decide (sTag = 9#64) || decide (sTag = 10#64)) = true›
      simpa [Bool.or_eq_true, decide_eq_true_eq] using h
    unfold memoOk decodeHolMRow; rw [hWar]
    dsimp only [normalizeMemoEnv]
    rw [hKN]
    memo_fold
    change (match viewAt ar srcBv.toNat with | .hnil => true | .hcons hd tl => _ | _ => false) = true
    rcases hListTag with h9 | h10
    · rw [vS.2.2.2.2.2.2.2.2.2.1 h9]
    · rw [vS.2.2.2.2.2.2.2.2.2.2 h10]
      sop_fire_zeta; sop_mux_facts; sop_fire_zeta
      let subKBv : BitVec 64 := if cutBv = 0#64 then 6#64 else 5#64
      have hMuxSubK : muxVal64 (isZeroMask64 cutBv) 6#64 5#64 = subKBv := by
        unfold muxVal64 isZeroMask64; rw [maskOf_getLsbD_zero]; by_cases hc : cutBv = 0#64 <;> simp [subKBv, hc]
      obtain ⟨hp1, hd1⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m1Bv.toNat < myIdx›
        (expK := subKBv) (expC := 0#64) (expS := sA) (expE := envBv)
        (by simp only [readHash4]
            exact ‹((mem (mem ((mem (bundlePtr + 2#64)).2 + m1Bv)).2).1 &&& 0xFFFFFFFF#64) = _›.trans hMuxSubK)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption)
      obtain ⟨hp2, _⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m2Bv.toNat < myIdx›
        (expK := 7#64) (expC := 0#64) (expS := dstBv)
        (expE := (mem ((mem ((mem (bundlePtr + 2#64)).2 + m1Bv)).2 ^^^ 1#64)).1)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      obtain ⟨hp3, hd3⟩ := ptrOk_of_memoPinned (tbExt := tbExt) hMemoPin hMyLtNM ‹m3Bv.toNat < myIdx›
        (expK := 10#64) (expC := cutBv) (expS := sB) (expE := envBv)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
        (by simp only [readHash4]; assumption) (by simp only [readHash4]; assumption)
      have hSubKNat : subKBv.toNat = (if cutBv.toNat = 0 then 6 else 5) := by
        by_cases hc : cutBv = 0#64
        · simp [subKBv, hc]
        · have hcN : cutBv.toNat ≠ 0 := fun hz => hc (BitVec.eq_of_toNat_eq hz)
          simp [subKBv, hc, hcN]
      have hSubKEnv : normalizeMemoEnv subKBv.toNat envBv = (envBv &&& 0x3FFFFFFF#64).toNat := by
        by_cases hc : cutBv = 0#64 <;> simp [subKBv, hc, normalizeMemoEnv]
      memo_fold
      rw [hSubKEnv, hSubKNat] at hp1
      simp [normalizeMemoEnv] at hp1 hp2 hp3
      have hd1' : dstAt W m1Bv.toNat =
          (mem ((mem ((mem (bundlePtr + 2#64)).2 + m1Bv)).2 ^^^ 1#64)).1.toNat := hd1
      rw [← hd1'] at hp2
      have hD3Eq : dstAt W m3Bv.toNat = dstBv.toNat := by
        rw [hd3]; simpa [readHash4] using congrArg BitVec.toNat ‹_ = dstBv›
      simp [hp1, hp2, hp3, hD3Eq]
  | _ + 11 => omega





end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.memo_use_bit_exact
  PanZk.ZkLean.SemVmBookSound.memo_env_masks_exact
  PanZk.ZkLean.SemVmBookSound.memo_read_pair_exact
  PanZk.ZkLean.SemVmBookSound.memo_use_bit_examples
  PanZk.ZkLean.SemVmBookSound.zhMemoSrc_satisfies
