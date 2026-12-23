import PanZk.ZkLean.ZkHolBookSoundContracts

/-!
# `PanZk.ZkLean.ZkHolRegionsCore`: `zkHolSemBook` Core & Tree/Root Region Proofs (`R_0..R_3, R_5, R_8..R_11`)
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


/-- `sop_prune_lets`, then each literal shift `if UInt8.toNat k ≥ 64 then 0#64 else x >>> UInt8.toNat k`
that `shiftOp_srl`/`shiftOp_sll` leave is reduced to `x >>> k` / `x <<< k`, the form the region
proofs below state their facts in. -/
macro "sop_prune_lets_lit" : tactic =>
  `(tactic| (sop_prune_lets; try simp (config := { decide := true }) only [UInt8.reduceToNat, ↓reduceIte] at *))

section PruneWiresElab
open Lean Meta Elab Tactic

/-- A `sop_bvcgen` SSA wire: a `let` named `v` followed by digits. -/
private def isSopWireName : Name → Bool
  | .str .anonymous s =>
    match s.toList with
    | 'v' :: ds => !ds.isEmpty && ds.all Char.isDigit
    | _ => false
  | _ => false

/-- Pair projections written as `Expr.proj` (as `sop_bvcgen` builds its wires) become `Prod.fst`
/ `Prod.snd` applications, the form elaborated proof text has, so `omega`, `simp` and `rw` see one
term for each heap word. -/
private def prodProjToApp (e : Lean.Expr) : MetaM Lean.Expr :=
  Meta.transform e (post := fun e => do
    match e with
    | .proj ``Prod 0 s => return .done (← mkAppM ``Prod.fst #[s])
    | .proj ``Prod 1 s => return .done (← mkAppM ``Prod.snd #[s])
    | _ => return .continue)

/-- `sop_prune_lets_lit` for the region wires only: unfolds the `v<n>` let wires of `sop_bvcgen` in
every hypothesis and the goal and clears them, keeping the `let` abbreviations a region proof
introduces (`w0`, `ar`, ...) in scope and folded; pair projections come out as `Prod.fst` /
`Prod.snd` applications; then literal shifts are reduced as `sop_prune_lets_lit` does.

Once no declaration mentions a wire, the wires leave the context together (one new goal over the
context without them), not one `tryClear` each: each of those scans every later declaration, which
over a region's thousand wires is quadratic. -/
elab "sop_prune_wires" : tactic => withMainContext do
  let lctx ← getLCtx
  let wires := lctx.foldl (init := #[]) fun acc decl =>
    if decl.isLet && isSopWireName decl.userName then acc.push decl.fvarId else acc
  let mut goal ← getMainGoal
  for decl in lctx do
    if !decl.isImplementationDetail && !decl.isLet then
      let ty ← instantiateMVars decl.type
      let ty' ← prodProjToApp (← zetaDeltaFVars ty wires)
      if ty' != ty then goal ← goal.replaceLocalDeclDefEq decl.fvarId ty'
  let tgt ← instantiateMVars (← goal.getType)
  goal ← goal.replaceTargetDefEq (← prodProjToApp (← zetaDeltaFVars tgt wires))
  let wireSet : FVarIdSet := wires.foldl (·.insert ·) {}
  goal ← goal.withContext do
    let lctx' := wires.foldl (fun l f => l.erase f) (← getLCtx)
    let tgt ← instantiateMVars (← goal.getType)
    let mut free := !tgt.hasAnyFVar wireSet.contains
    for d in lctx' do
      if free then
        let ty ← instantiateMVars d.type
        let val ← d.value?.mapM instantiateMVars
        free := !ty.hasAnyFVar wireSet.contains &&
          !((val.map (·.hasAnyFVar wireSet.contains)).getD false)
    if free then
      let g ← mkFreshExprMVarAt lctx' (← getLocalInstances) tgt .syntheticOpaque (← goal.getTag)
      goal.assign g
      pure g.mvarId!
    else
      wires.foldrM (fun fid g => g.tryClear fid) goal
  replaceMainGoal [goal]
  evalTactic (← `(tactic| try dsimp only [shiftOp_srl, shiftOp_sll] at *))
  evalTactic (← `(tactic|
    try simp (config := { decide := true }) only [UInt8.reduceToNat, ↓reduceIte] at *))

/-- `sop_fire` for guard facts stated over a proof's `let` abbreviations: each hypothesis that
mentions a non-wire `let` gets a copy with those abbreviations unfolded (pair projections as
applications), so `sop_fire` can match it against guards that `sop_prune_wires` unfolded; the
copies are cleared afterwards. Only hypotheses of the shapes `sop_fire` reads are copied:
equations, disequalities, negations, orders and implications. -/
elab "sop_fire_zeta" : tactic => withMainContext do
  let lctx ← getLCtx
  let abbrevs := lctx.foldl (init := #[]) fun acc decl =>
    if decl.isLet && !isSopWireName decl.userName && !decl.isImplementationDetail then
      acc.push decl.fvarId else acc
  let mut goal ← getMainGoal
  let mut copies : Array FVarId := #[]
  for decl in lctx do
    if !decl.isImplementationDetail && !decl.isLet then
      let ty ← instantiateMVars decl.type
      let read := ty.isAppOfArity ``Eq 3 || ty.isAppOfArity ``Ne 3 || ty.isAppOfArity ``Not 1 ||
        ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``LE.le 4 ||
        (ty.isForall && !ty.bindingBody!.hasLooseBVars)
      if read && ty.hasAnyFVar (fun f => abbrevs.contains f) && (← isProp ty) then
        let ty' ← prodProjToApp (← zetaDeltaFVars ty abbrevs)
        if ty' != ty then
          let g ← goal.assert `hzeta ty' (mkFVar decl.fvarId)
          let (f, g') ← g.intro1P
          goal := g'
          copies := copies.push f
  replaceMainGoal [goal]
  evalTactic (← `(tactic| sop_fire))
  let mut g ← getMainGoal
  for f in copies.reverse do
    g ← g.tryClear f
  replaceMainGoal [g]

/-- Unfolds every `let` abbreviation of the proof in the hypotheses and the goal (pair projections
as applications), then for every hypothesis `a = b` between 64-bit words adds `a.toNat = b.toNat`
with `BitVec.toNat_ofNat` applied, so `omega` sees one atom per heap word when it combines a
region's word equations with the `Nat` indices of the specification. -/
elab "sop_toNat_eqs" : tactic => withMainContext do
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let toNat := mkApp (mkConst ``BitVec.toNat) (mkNatLit 64)
  let lctx ← getLCtx
  let lets := lctx.foldl (init := #[]) fun acc decl =>
    if decl.isLet && !decl.isImplementationDetail then acc.push decl.fvarId else acc
  let mut goal ← getMainGoal
  for decl in lctx do
    if !decl.isImplementationDetail && !decl.isLet then
      let ty ← instantiateMVars decl.type
      let ty' ← prodProjToApp (← zetaDeltaFVars ty lets)
      if ty' != ty then goal ← goal.replaceLocalDeclDefEq decl.fvarId ty'
  let tgt ← instantiateMVars (← goal.getType)
  goal ← goal.replaceTargetDefEq (← prodProjToApp (← zetaDeltaFVars tgt lets))
  let (goal', added) ← goal.withContext do
    let mut g := goal
    let mut added : Array Name := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail || decl.isLet then continue
      let ty ← instantiateMVars decl.type
      if ty.isAppOfArity ``Eq 3 then
        if ← withReducible (isDefEq ty.getAppArgs[0]! bv64) then
          let pf ← mkAppM ``congrArg #[toNat, mkFVar decl.fvarId]
          let nm := Name.mkSimple s!"htn{added.size}"
          let g1 ← g.assert nm (← inferType pf) pf
          let (_, g2) ← g1.intro1P
          g := g2
          added := added.push nm
    return (g, added)
  replaceMainGoal [goal']
  for nm in added do
    evalTactic (← `(tactic| try simp only [BitVec.toNat_ofNat] at $(mkIdent nm):ident))

/-- Propagates the decided guard bits of a region: every hypothesis `decide p = true` (or
`= false`) rewrites the other hypotheses, after `neZeroMask64` / `isZeroMask64` masks are read
as `decide`, so reads muxed on such a bit become the read itself and guards on it fire or drop.
The goal is left as it is. -/
elab "sop_mux_facts" : tactic => withMainContext do
  let goal ← getMainGoal
  let mut thms : SimpTheorems := {}
  for n in [``maskOf_getLsbD_zero, ``Bool.true_and, ``Bool.and_true, ``Bool.false_and,
      ``Bool.and_false, ``Bool.true_or, ``Bool.or_true, ``Bool.false_or, ``Bool.or_false,
      ``Bool.not_true, ``Bool.not_false, ``decide_true, ``decide_false, ``true_implies,
      ``false_implies, ``Bool.false_eq_true, ``eq_self_iff_true, ``implies_true] do
    thms ← thms.addConst n
  thms ← thms.addDeclToUnfold ``neZeroMask64
  thms ← thms.addDeclToUnfold ``isZeroMask64
  let mut targets : Array FVarId := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail || decl.isLet then continue
    let ty ← instantiateMVars decl.type
    unless ← isProp ty do continue
    targets := targets.push decl.fvarId
    if ty.isAppOfArity ``Eq 3 && (ty.getArg! 1).isAppOfArity ``decide 2 then
      let rhs := ty.getArg! 2
      if rhs.isConstOf ``Bool.true || rhs.isConstOf ``Bool.false then
        thms ← thms.add (.fvar decl.fvarId) #[] (mkFVar decl.fvarId)
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simpGoal goal ctx #[← Simp.getSimprocs] (simplifyTarget := false)
    (fvarIdsToSimp := targets)
  match r with
  | none => replaceMainGoal []
  | some (_, g) => replaceMainGoal [g]

end PruneWiresElab

theorem pack_kind_depth_base (kind depth baseIdx : Nat)
    (hk : kind < 4) (hd : depth < 30) (hb : baseIdx < 2 ^ 31) :
    let a0 := (BitVec.ofNat 64 kind ||| ((BitVec.ofNat 64 depth) <<< 8)) ||| ((BitVec.ofNat 64 baseIdx) <<< 16)
    (a0 &&& 0xFF#64) = BitVec.ofNat 64 kind ∧
    ((a0 >>> 8) &&& 0xFF#64) = BitVec.ofNat 64 depth ∧
    ((a0 >>> 16) &&& 0xFFFFFFFF#64) = BitVec.ofNat 64 baseIdx := by
  dsimp only
  have hm8 : (0xFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) := by decide
  have hm32 : (0xFFFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hm8]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      getLsbD_mask_pow2 8 i (by decide) hi, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · have h16 : i < 16 := by omega
      simp [h8, h16]
    · have hpow : 4 < 2 ^ i :=
        Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [getLsbD_ofNat_false_of_lt hi (Nat.lt_trans hk hpow)]
      simp [h8]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hm8]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, getLsbD_mask_pow2 8 i (by decide) hi]
    by_cases h8 : i < 8
    · have h8i : 8 + i < 64 := by omega
      have hge8 : ¬ (8 + i < 8) := by omega
      have hlt16 : 8 + i < 16 := by omega
      have hpow8 : 4 < 2 ^ (8 + i) :=
        Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [getLsbD_ofNat_false_of_lt h8i (Nat.lt_trans hk hpow8)]
      simp [h8, h8i, hge8, hlt16]
    · have hpow : 30 < 2 ^ i :=
        Nat.lt_of_lt_of_le (by decide : 30 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [getLsbD_ofNat_false_of_lt hi (Nat.lt_trans hd hpow)]
      simp [h8]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hm32]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, getLsbD_mask_pow2 32 i (by decide) hi]
    by_cases h32 : i < 32
    · have h16i : 16 + i < 64 := by omega
      have hge8 : ¬ (16 + i < 8) := by omega
      have hge16 : ¬ (16 + i < 16) := by omega
      have hpow16 : 4 < 2 ^ (16 + i) :=
        Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 16) (Nat.pow_le_pow_right (by decide) (by omega))
      have hpowD : 30 < 2 ^ (8 + i) :=
        Nat.lt_of_lt_of_le (by decide : 30 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
      have hSub8 : 16 + i - 8 = 8 + i := by omega
      rw [getLsbD_ofNat_false_of_lt h16i (Nat.lt_trans hk hpow16), hSub8,
          getLsbD_ofNat_false_of_lt (by omega) (Nat.lt_trans hd hpowD)]
      simp [h32, h16i, hge8, hge16]
    · have hpow : 2 ^ 31 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [getLsbD_ofNat_false_of_lt hi (Nat.lt_of_lt_of_le hb hpow)]
      simp [h32]


/-- `R_11 (HOL): zhFoldBusSrc` satisfies its contract (`True`). -/
theorem zhFoldBusSrc_satisfies (H : Sponge64) (QRun : Block64 → Prop) :
    RegionSatisfiesContract zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun) zhFoldBusSrc :=
  fun _ _ _ _ _ _ _ _ _ => trivial

/-- `R_1 (HOL): zlMerkleClimbSrc` satisfies its trace-scoped recursive `merkleClimb` contract. -/
theorem zlMerkleClimbSrc_satisfies (H : Sponge64) (QRun : Block64 → Prop) :
    RegionSatisfiesContract zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun) zlMerkleClimbSrc := by
  apply regionSatisfiesContract_of_opsBWP0 zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun)
    zlMerkleClimbSrc rfl (by decide +kernel)
  intro mem curPtr stPtr fuelIn
  sop_bvcgen (kernel)
  sop_norm_traps
  dsimp only [zkHolContracts]
  by_cases hDepth0 : ((mem stPtr).1 &&& 0xFFFF#64) = 0#64
  · have hD7 : v7 = 0#64 := hDepth0
    sop_fire
    sop_prune_lets_lit
    have hIdx0 : ((mem stPtr).1 >>> 16) = 0#64 := ‹_›
    refine ⟨[], ?_, ?_, ?_, ?_⟩
    · simp [hDepth0]
    · simp [hIdx0]
    · intro _ hb; simp [merkleClimbBlocks] at hb
    · simp [muxVal64, maskOf_getLsbD_zero, neZeroMask64, maskOf_getElem_zero, hDepth0, merkleClimb]
  · have hD7 : v7 ≠ 0#64 := hDepth0
    sop_fire
    sop_prune_lets_lit
    have hCall := ‹ContractCallOk (zkHolContracts H QRun) mem _› rfl
    simp only [zkHolContracts, BitVec.reduceToNat] at hCall
    have hStEq : mem _ = _ := ‹mem _ = (_ ||| _, _)›
    rw [hStEq] at hCall
    dsimp only at hCall
    have hDPos : 0 < ((mem stPtr).1 &&& 0xFFFF#64).toNat := by
      by_cases h0 : ((mem stPtr).1 &&& 0xFFFF#64).toNat = 0
      · exfalso; exact hDepth0 (BitVec.eq_of_toNat_eq h0)
      · omega
    have hDLt : ((mem stPtr).1 &&& 0xFFFF#64).toNat < 65536 := by
      rw [BitVec.toNat_and, show (0xFFFF#64 : BitVec 64).toNat = 2 ^ 16 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod]; omega
    have hDSub : (((mem stPtr).1 &&& 0xFFFF#64) - 1#64).toNat =
        ((mem stPtr).1 &&& 0xFFFF#64).toNat - 1 := by
      rw [BitVec.toNat_sub]; change (2 ^ 64 - 1 + ((mem stPtr).1 &&& 0xFFFF#64).toNat) % 2 ^ 64 = _
      omega
    have hILt : (((mem stPtr).1 >>> 16) >>> 1).toNat < 2 ^ 48 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
          Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have := (mem stPtr).1.isLt; omega
    obtain ⟨hUnpackD, hUnpackI⟩ := pack_depth_idx_16
      (d := ((mem stPtr).1 &&& 0xFFFF#64) - 1#64)
      (i := ((mem stPtr).1 >>> 16) >>> 1)
      (by rw [hDSub]; omega) hILt
    rw [hUnpackD, hUnpackI, hDSub] at hCall
    have hIDiv : (((mem stPtr).1 >>> 16) >>> 1).toNat = ((mem stPtr).1 >>> 16).toNat / 2 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [hIDiv] at hCall
    obtain ⟨path', hLen', hIdx', hBlocks', hRoot'⟩ := hCall
    obtain ⟨hqBlk, hHash⟩ := scopedSemSponge_hash8 ‹ScopedSemSponge H QRun (_ ++ [_, _, _, _])›
    obtain ⟨hP0, hP1⟩ := ‹mem _ = _ ∧ mem (_ ^^^ 1#64) = _›
    have hPPtr : readHash4 mem _ = _ := readHash4_of_alloc hP0 hP1
    rw [hPPtr, hHash] at hRoot' hBlocks'
    let sibHash := readHash4 mem (mem (mem stPtr).2).1
    refine ⟨sibHash :: path', ?_, ?_, ?_, ?_⟩
    · rw [List.length_cons, hLen']; omega
    · simp only [List.length_cons, Nat.pow_succ]
      generalize 2 ^ path'.length = P at hIdx' ⊢
      omega
    · intro b hb
      unfold merkleClimbBlocks at hb
      cases hb0 : ((mem stPtr).1 >>> 16).getLsbD 0
      · have hb16 : (mem stPtr).1[16] = false := by simpa using hb0
        have hEven : ((mem stPtr).1 >>> 16).toNat % 2 = 0 := by
          by_cases hm : ((mem stPtr).1 >>> 16).toNat % 2 = 0
          · exact hm
          · have ht := (bit0_iff_mod2_ne_zero ((mem stPtr).1 >>> 16)).mpr hm
            rw [hb0] at ht; simp at ht
        simp only [hEven, ↓reduceIte, List.mem_cons] at hb
        rcases hb with rfl | hrest
        · simpa [hb0, hb16, hDepth0, neZeroMask64, maskOf_getElem_zero, muxVal64, maskOf_getLsbD_zero, hashPairBlock, readHash4, sibHash] using hqBlk
        · exact hBlocks' b (by simpa [hb0, hb16, hDepth0, neZeroMask64, maskOf_getElem_zero, muxVal64, maskOf_getLsbD_zero, hashPair, readHash4, sibHash] using hrest)
      · have hb16 : (mem stPtr).1[16] = true := by simpa using hb0
        have hOdd : ¬ (((mem stPtr).1 >>> 16).toNat % 2 = 0) :=
          (bit0_iff_mod2_ne_zero ((mem stPtr).1 >>> 16)).mp hb0
        simp only [hOdd, ↓reduceIte, List.mem_cons] at hb
        rcases hb with rfl | hrest
        · simpa [hb0, hb16, hDepth0, neZeroMask64, maskOf_getElem_zero, muxVal64, maskOf_getLsbD_zero, hashPairBlock, readHash4, sibHash] using hqBlk
        · exact hBlocks' b (by simpa [hb0, hb16, hDepth0, neZeroMask64, maskOf_getElem_zero, muxVal64, maskOf_getLsbD_zero, hashPair, readHash4, sibHash] using hrest)
    · simp only [muxVal64, maskOf_getLsbD_zero, ne_eq, hDepth0, not_false_eq_true, decide_true, ↓reduceIte]
      rw [hRoot']
      simp only [merkleClimb]
      cases hb0 : ((mem stPtr).1 >>> 16).getLsbD 0
      · have hb16 : (mem stPtr).1[16] = false := by simpa using hb0
        have hEven : ((mem stPtr).1 >>> 16).toNat % 2 = 0 := by
          by_cases hm : ((mem stPtr).1 >>> 16).toNat % 2 = 0
          · exact hm
          · have ht := (bit0_iff_mod2_ne_zero ((mem stPtr).1 >>> 16)).mpr hm
            rw [hb0] at ht; simp at ht
        rw [if_pos hEven]
        simp [hb0, hb16, hDepth0, neZeroMask64, maskOf_getElem_zero, muxVal64, maskOf_getLsbD_zero, hashPair, readHash4, sibHash]
      · have hb16 : (mem stPtr).1[16] = true := by simpa using hb0
        have hOdd : ¬ (((mem stPtr).1 >>> 16).toNat % 2 = 0) :=
          (bit0_iff_mod2_ne_zero ((mem stPtr).1 >>> 16)).mp hb0
        rw [if_neg hOdd]
        simp [hb0, hb16, hDepth0, neZeroMask64, maskOf_getElem_zero, muxVal64, maskOf_getLsbD_zero, hashPair, readHash4, sibHash]

/-- `R_2 (HOL): zlMerkleOpenSrc` satisfies its trace-scoped Merkle leaf-opening contract. -/
theorem zlMerkleOpenSrc_satisfies (H : Sponge64) (QRun : Block64 → Prop) :
    RegionSatisfiesContract zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun) zlMerkleOpenSrc := by
  apply regionSatisfiesContract_of_opsBWP0 zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun)
    zlMerkleOpenSrc rfl (by decide +kernel)
  intro mem leafPtr reqPtr fuelIn
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_prune_lets_lit
  have hClimb := ‹ContractCallOk (zkHolContracts H QRun) mem _› rfl
  dsimp only [zkHolContracts] at hClimb ⊢
  obtain ⟨path, hLen, hIdx, hBlocks, hRoot⟩ := hClimb
  obtain ⟨e0, e1, e2, e3⟩ := ‹_ ∧ _ ∧ _ ∧ _›
  have hGotEq : readHash4 mem _ = readHash4 mem (mem (reqPtr ^^^ 1#64)).1 :=
    hash256_of_words e0 e1 e2 e3
  exact ⟨path, hLen, hIdx, hBlocks, hRoot.symm.trans hGotEq⟩

theorem pack32_unpack (lo hi : BitVec 64) :
    (((lo &&& 0xFFFFFFFF#64) ||| (hi <<< 32)) &&& 0xFFFFFFFF#64) = (lo &&& 0xFFFFFFFF#64) ∧
    (((lo &&& 0xFFFFFFFF#64) ||| (hi <<< 32)) >>> 32) = (hi &&& 0xFFFFFFFF#64) := by
  have hm32 : (0xFFFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hiLt
    rw [hm32]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      getLsbD_mask_pow2 32 i (by decide) hiLt, hiLt, decide_true, Bool.true_and]
    by_cases h32 : i < 32 <;> simp [h32]
  · apply BitVec.eq_of_getLsbD_eq; intro i hiLt
    rw [hm32]
    simp only [getLsbD_ushiftRight_add, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, getLsbD_mask_pow2 32 i (by decide) hiLt]
    by_cases h32 : i < 32
    · have hi32 : i + 32 < 64 := by omega
      have hge32 : ¬ (i + 32 < 32) := by omega
      rw [getLsbD_mask_pow2 32 (i + 32) (by decide) hi32]
      simp [h32, hi32, hge32, Nat.add_sub_cancel]
    · have hge64 : ¬ (i + 32 < 64) := by omega
      simp [h32, hge64, BitVec.getLsbD_of_ge lo (i + 32) (by omega)]

/-- `R_5 (HOL): zhSortSrc` satisfies its strict 128-bit sortedness contract. -/
theorem zhSortSrc_satisfies (H : Sponge64) (QRun : Block64 → Prop) :
    RegionSatisfiesContract zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun) zhSortSrc := by
  apply regionSatisfiesContract_of_opsBWP0 zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun)
    zhSortSrc rfl (by decide +kernel)
  intro mem idxCnt stPtr fuelIn
  sop_bvcgen (kernel)
  sop_norm_traps
  dsimp only [zkHolContracts]
  intro hLe
  by_cases hCont : (idxCnt &&& 0xFFFFFFFF#64).toNat < (idxCnt >>> 32).toNat
  · have hContDec : decide ((idxCnt &&& 0xFFFFFFFF#64).toNat < (idxCnt >>> 32).toNat) = true :=
      decide_eq_true hCont
    sop_fire
    sop_prune_lets_lit
    have hCall := ‹ContractCallOk (zkHolContracts H QRun) mem _› rfl
    simp only [zkHolContracts, BitVec.reduceToNat] at hCall
    have hLtM : (ltuMask64 (idxCnt &&& 0xFFFFFFFF#64) (idxCnt >>> 32)).getLsbD 0 = true := by
      simp only [ltuMask64, maskOf_getLsbD_zero]; exact decide_eq_true hCont
    simp only [hLtM, ↓reduceIte] at *
    have hNextSt : mem v48 = ((mem stPtr).1, v47) := ‹_›
    have hNextPB : mem v47 = (v46, (mem (mem stPtr).2).2) := ‹_›
    have hNextPrev : mem v46 = _ := ‹_›
    rw [hNextSt, hNextPB, hNextPrev] at hCall
    dsimp only at hCall
    obtain ⟨uLo, uHi⟩ := pack32_unpack ((idxCnt &&& 0xFFFFFFFF#64) + 1#64) (idxCnt >>> 32)
    have hHiMask : ((idxCnt >>> 32) &&& 0xFFFFFFFF#64) = (idxCnt >>> 32) := by
      have hm32 : (0xFFFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [hm32]
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, getLsbD_mask_pow2 32 i (by decide) hi]
      by_cases h32 : i < 32
      · simp [h32]
      · have hge64 : ¬ (i + 32 < 64) := by omega
        simp [h32, hge64, BitVec.getLsbD_of_ge idxCnt (32 + i) (by omega)]
    have hNALt32 : (idxCnt >>> 32).toNat < 2 ^ 32 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have := idxCnt.isLt; omega
    have hIdx1Mask : ((((idxCnt &&& 0xFFFFFFFF#64) + 1#64) &&& 0xFFFFFFFF#64)).toNat =
        (idxCnt &&& 0xFFFFFFFF#64).toNat + 1 := by
      rw [BitVec.toNat_and, BitVec.toNat_add,
          show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod, show (1#64 : BitVec 64).toNat = 1 by decide]
      have h1 : ((idxCnt &&& 0xFFFFFFFF#64).toNat + 1) < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
    rw [uLo, uHi, hHiMask, hIdx1Mask] at hCall
    obtain ⟨tailIdxs, hTailLen, hTailIn, hTailSort, hTailHead⟩ := hCall (by omega)
    let origBv := (mem ((mem stPtr).1 + (idxCnt &&& 0xFFFFFFFF#64))).2
    have hOrigLt : origBv.toNat < (idxCnt >>> 32).toNat := by
      simpa +zetaDelta [hContDec] using ‹_ < (idxCnt >>> 32).toNat›
    have hOrigEqBv : BitVec.ofNat 64 origBv.toNat = origBv := bv64_ofNat_toNat origBv
    refine ⟨origBv.toNat :: tailIdxs, ?_, ?_, ?_, ?_⟩
    · rw [List.length_cons, hTailLen]; omega
    · intro o ho
      rcases List.mem_cons.mp ho with rfl | hmem
      · exact hOrigLt
      · exact hTailIn o hmem
    · cases hTail : tailIdxs with
      | nil => trivial
      | cons hd tl =>
        have hHeadLt := hTailHead (Nat.succ_pos _) hd (by simp [hTail])
        rw [hTail] at hTailSort
        refine ⟨?_, hTailSort⟩
        simpa +zetaDelta [hContDec, hOrigEqBv] using hHeadLt
    · intro hIdxPos o ho
      simp only [List.head?_cons, Option.some.injEq] at ho
      subst ho
      have hIdxNe0 : (idxCnt &&& 0xFFFFFFFF#64) ≠ 0#64 := by
        intro hz; rw [hz] at hIdxPos; simp at hIdxPos
      sop_fire
      have hGate : (ltuMask64 (idxCnt &&& 0xFFFFFFFF#64) (idxCnt >>> 32) &&&
          neZeroMask64 (idxCnt &&& 0xFFFFFFFF#64)).getLsbD 0 = true := by
        rw [BitVec.getLsbD_and]
        simp only [ltuMask64, neZeroMask64, maskOf_getLsbD_zero, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hCont, hIdxNe0⟩
      have hLex := ‹(decide (_ < _) || (decide (_ = _) && decide (_ < _))) = true›
      simp +zetaDelta only [hGate, hContDec, decide_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hLex
      rw [hOrigEqBv]
      unfold lexLt128
      rcases hLex with h1 | ⟨h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨congrArg BitVec.toNat h2, h3⟩
  · have hEqNA : (idxCnt &&& 0xFFFFFFFF#64).toNat = (idxCnt >>> 32).toNat := by omega
    refine ⟨[], ?_, ?_, ?_, ?_⟩
    · simp [hEqNA]
    · intro _ h; simp at h
    · trivial
    · intro _ _ h; simp at h

/-- `R_10 (HOL): zhEnvSortSrc` satisfies its strict 64-bit sentinel-bracketed key sortedness contract. -/
theorem zhEnvSortSrc_satisfies (H : Sponge64) (QRun : Block64 → Prop) :
    RegionSatisfiesContract zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun) zhEnvSortSrc := by
  apply regionSatisfiesContract_of_opsBWP0 zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun)
    zhEnvSortSrc rfl (by decide +kernel)
  intro mem idxCnt stPtr fuelIn
  sop_bvcgen (kernel)
  sop_norm_traps
  dsimp only [zkHolContracts]
  by_cases hCont : (idxCnt &&& 0xFFFFFFFF#64).toNat < (idxCnt >>> 32).toNat
  · have hContDec : decide ((idxCnt &&& 0xFFFFFFFF#64).toNat < (idxCnt >>> 32).toNat) = true :=
      decide_eq_true hCont
    sop_fire
    sop_prune_lets_lit
    have hCall := ‹ContractCallOk (zkHolContracts H QRun) mem _› rfl
    simp only [zkHolContracts, BitVec.reduceToNat] at hCall
    have hLtM : (ltuMask64 (idxCnt &&& 0xFFFFFFFF#64) (idxCnt >>> 32)).getLsbD 0 = true := by
      simp only [ltuMask64, maskOf_getLsbD_zero]; exact decide_eq_true hCont
    simp only [hLtM, ↓reduceIte] at *
    have hNextSt : mem _ = (_, (mem stPtr).2) := ‹_›
    rw [hNextSt] at hCall
    dsimp only at hCall
    obtain ⟨uLo, uHi⟩ := pack32_unpack ((idxCnt &&& 0xFFFFFFFF#64) + 1#64) (idxCnt >>> 32)
    have hHiMask : ((idxCnt >>> 32) &&& 0xFFFFFFFF#64) = (idxCnt >>> 32) := by
      have hm32 : (0xFFFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [hm32]
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, getLsbD_mask_pow2 32 i (by decide) hi]
      by_cases h32 : i < 32
      · simp [h32]
      · have hge64 : ¬ (i + 32 < 64) := by omega
        simp [h32, hge64, BitVec.getLsbD_of_ge idxCnt (32 + i) (by omega)]
    have hNALt32 : (idxCnt >>> 32).toNat < 2 ^ 32 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have := idxCnt.isLt; omega
    have hIdx1Mask : ((((idxCnt &&& 0xFFFFFFFF#64) + 1#64) &&& 0xFFFFFFFF#64)).toNat =
        (idxCnt &&& 0xFFFFFFFF#64).toNat + 1 := by
      rw [BitVec.toNat_and, BitVec.toNat_add,
          show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod, show (1#64 : BitVec 64).toNat = 1 by decide]
      have h1 : ((idxCnt &&& 0xFFFFFFFF#64).toNat + 1) < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
    rw [uLo, uHi, hHiMask, hIdx1Mask] at hCall
    obtain ⟨_, hRecLast, hRecPrev, hRecAdj⟩ := hCall
    have hIdxBv : BitVec.ofNat 64 (idxCnt &&& 0xFFFFFFFF#64).toNat = (idxCnt &&& 0xFFFFFFFF#64) :=
      bv64_ofNat_toNat _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨hIdx0, _⟩
      have hIdx0Bv : (idxCnt &&& 0xFFFFFFFF#64) = 0#64 := BitVec.eq_of_toNat_eq hIdx0
      sop_fire
      simpa +zetaDelta [hContDec, hIdx0Bv] using hf1
    · intro _
      by_cases hIsLast : (idxCnt &&& 0xFFFFFFFF#64).toNat + 1 = (idxCnt >>> 32).toNat
      · have hLastBv : ((idxCnt &&& 0xFFFFFFFF#64) + 1#64) = (idxCnt >>> 32) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide,
              Nat.mod_eq_of_lt (by omega), hIsLast]
        have hSub1 : (idxCnt >>> 32).toNat - 1 = (idxCnt &&& 0xFFFFFFFF#64).toNat := by omega
        sop_fire
        rw [hSub1, hIdxBv]
        simpa +zetaDelta [hContDec] using hf1
      · exact hRecLast (by omega)
    · rintro ⟨hPos, _⟩
      have hNe0 : (idxCnt &&& 0xFFFFFFFF#64) ≠ 0#64 := by
        intro hz; rw [hz] at hPos; simp at hPos
      sop_fire
      rw [hIdxBv]
      simpa +zetaDelta [hContDec] using hf1
    · intro j hGe hLt1
      by_cases hjEq : j = (idxCnt &&& 0xFFFFFFFF#64).toNat
      · subst hjEq
        have hStep := hRecPrev ⟨Nat.succ_pos _, hLt1⟩
        rw [hIdxBv]
        simpa +zetaDelta [hContDec] using hStep
      · exact hRecAdj j (by omega) hLt1
  · refine ⟨?_, fun h => absurd h hCont, fun h => absurd h.2 hCont, fun _ h1 h2 => by omega⟩
    rintro ⟨h0, hPos⟩; exfalso; omega

/-- `R_8 (HOL): zhEqPartsSrc` satisfies its `PanZk.ZkHol.eqParts` verification contract. -/
theorem zhEqPartsSrc_satisfies (H : Sponge64) (QRun : Block64 → Prop) :
    RegionSatisfiesContract zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun) zhEqPartsSrc := by
  apply regionSatisfiesContract_of_opsBWP0 zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun)
    zhEqPartsSrc rfl (by decide +kernel)
  intro mem cIdx bundlePtr fuelIn
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_prune_lets_lit
  dsimp only [zkHolContracts]
  let nodeCertArr := (mem (bundlePtr + 2#64)).1
  let nA := ((mem (bundlePtr + 13#64)).2 &&& 0xFFFFF#64).toNat
  let rC  := (mem (nodeCertArr + cIdx)).2
  let c1  := (mem rC).1 >>> 32
  let r   := (mem rC).2 &&& 0xFFFFFFFF#64
  let tb  := (mem rC).2 >>> 32
  let rC1 := (mem (nodeCertArr + c1)).2
  let e   := (mem rC1).1 >>> 32
  let l   := (mem rC1).2 &&& 0xFFFFFFFF#64
  let a1  := (mem rC1).2 >>> 32
  let rE  := (mem (nodeCertArr + e)).2
  let eqT := (mem rE).2 &&& 0xFFFFFFFF#64
  let rA1 := (mem (nodeCertArr + a1)).2
  let al  := (mem rA1).2 &&& 0xFFFFFFFF#64
  let b   := (mem rA1).2 >>> 32
  let rET := (mem (nodeCertArr + eqT)).2
  let rB  := (mem (nodeCertArr + b)).2
  let rTB := (mem (nodeCertArr + tb)).2
  have hl32 : l.toNat < 2 ^ 32 := by
    rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]; omega
  have hr32 : r.toNat < 2 ^ 32 := by
    rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]; omega
  have hal32 : al.toNat < 2 ^ 32 := by
    rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]; omega
  obtain ⟨hRet0, hRet1⟩ := ‹mem _ = _ ∧ mem (_ ^^^ 1#64) = _›
  refine ⟨l.toNat, r.toNat, al.toNat, hl32, hr32, hal32, ?_, ?_⟩
  · have vc := (viewAt_extractHolArena ‹cIdx.toNat < nA›).1
    have vc1 := (viewAt_extractHolArena ‹c1.toNat < nA›).1
    have ve := (viewAt_extractHolArena ‹e.toNat < nA›).1
    have va1 := (viewAt_extractHolArena ‹a1.toNat < nA›).1
    have vet := (viewAt_extractHolArena ‹eqT.toNat < nA›).1
    have vb := (viewAt_extractHolArena ‹b.toNat < nA›).1
    have vtb := (viewAt_extractHolArena ‹tb.toNat < nA›).1
    have dc := decodeHolNode_fields (mem rC).1 (mem rC).2
    have dc1 := decodeHolNode_fields (mem rC1).1 (mem rC1).2
    have de := decodeHolNode_fields (mem rE).1 (mem rE).2
    have da1 := decodeHolNode_fields (mem rA1).1 (mem rA1).2
    have det := decodeHolNode_fields (mem rET).1 (mem rET).2
    have db := decodeHolNode_fields (mem rB).1 (mem rB).2
    have dtb := decodeHolNode_fields (mem rTB).1 (mem rTB).2
    unfold eqParts
    rw [vc]; unfold Node.view; rw [dc.1, ‹((mem rC).1 &&& 0xFF#64) = 7#64›, dc.2.2.1, dc.2.2.2.1, dc.2.2.2.2]
    simp only [BitVec.reduceToNat]
    rw [vc1]; unfold Node.view; rw [dc1.1, ‹((mem rC1).1 &&& 0xFF#64) = 7#64›, dc1.2.2.1, dc1.2.2.2.1, dc1.2.2.2.2]
    simp only [BitVec.reduceToNat]
    rw [ve]; unfold Node.view; rw [de.1, ‹((mem rE).1 &&& 0xFF#64) = 4#64›, de.2.2.1, ‹((mem rE).1 >>> 32) = 0#64›, de.2.2.2.1]
    simp only [BitVec.reduceToNat]
    rw [va1]; unfold Node.view; rw [da1.1, ‹((mem rA1).1 &&& 0xFF#64) = 3#64›, da1.2.2.1, ‹((mem rA1).1 >>> 32) = 1#64›, da1.2.2.2.1, da1.2.2.2.2]
    rw [vet]; unfold Node.view; rw [det.1, ‹((mem rET).1 &&& 0xFF#64) = 3#64›, det.2.2.1, ‹((mem rET).1 >>> 32) = 1#64›, det.2.2.2.1, det.2.2.2.2,
      ‹((mem rET).2 &&& 0xFFFFFFFF#64) = al›, ‹((mem rET).2 >>> 32) = a1›]
    simp only [BitVec.reduceToNat]
    rw [vb]; unfold Node.view; rw [db.1, ‹((mem rB).1 &&& 0xFF#64) = 1#64›, db.2.2.1, ‹((mem rB).1 >>> 32) = 2#64›]
    rw [vtb]; unfold Node.view; rw [dtb.1, ‹((mem rTB).1 &&& 0xFF#64) = 1#64›, dtb.2.2.1, ‹((mem rTB).1 >>> 32) = 2#64›]
    simp [NAME_EQ, NAME_ARROW, NAME_BOOL]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp [al, a1, l, r]
  · rw [readHash4_of_alloc hRet0 hRet1, bv64_ofNat_toNat, bv64_ofNat_toNat, bv64_ofNat_toNat]

/-- `R_9 (HOL): zhEnvEntrySrc` satisfies its `EnvEntryCert` contract. -/
theorem zhEnvEntrySrc_satisfies (H : Sponge64) (QRun : Block64 → Prop) :
    RegionSatisfiesContract zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun) zhEnvEntrySrc := by
  apply regionSatisfiesContract_of_opsBWP0 zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun)
    zhEnvEntrySrc rfl (by decide +kernel)
  intro mem itemPtr bundlePtr fuelIn
  sop_bvcgen (kernel)
  sop_norm_traps
  dsimp only [zkHolContracts]
  obtain ⟨hRet0, hRet1⟩ := ‹mem _ = _ ∧ mem (_ ^^^ 1#64) = _›
  refine ⟨readHash4_of_alloc hRet0 hRet1, ?_⟩
  intro hTab hPos hLtLast
  dsimp only [EnvEntryCert, readHash4] at hTab hPos hLtLast ⊢
  simp only [Prod.mk.injEq] at hTab
  obtain ⟨hT0, hT1, -, -⟩ := hTab
  rw [hT0, hT1]
  have hNotLo : ((mem itemPtr).1 &&& 0xFFFFFFFF#64) ≠ 0#64 := by
    intro hz; rw [hz] at hPos; simp at hPos
  have hNotHi : (((mem itemPtr).1 &&& 0xFFFFFFFF#64) + 1#64) ≠
      ((mem (bundlePtr + 13#64)).1 >>> 40) := by
    intro heq
    have hNEnv : ((mem (bundlePtr + 13#64)).1 >>> 40).toNat < 2 ^ 24 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have := (mem (bundlePtr + 13#64)).1.isLt; omega
    have hAdd : (((mem itemPtr).1 &&& 0xFFFFFFFF#64) + 1#64).toNat =
        ((mem itemPtr).1 &&& 0xFFFFFFFF#64).toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide]
      exact Nat.mod_eq_of_lt (by omega)
    have := congrArg BitVec.toNat heq
    omega
  have hN11 : v11 ≠ 0#64 := hNotLo
  have hN37 : v38 ≠ v35 := hNotHi
  sop_fire
  let key64 := (mem itemPtr).2
  let vw   := (mem (itemPtr ^^^ 1#64)).1
  have hTag1 : (((key64 >>> 32) >>> 30) &&& 1#64) = 1#64 := ‹_›
  obtain ⟨_, hk32, hKeyEnc⟩ := decodeRawEnvEntry_key_eq (val := vw) hTag1
  dsimp only [decodeRawEnvEntry] at hKeyEnc hk32
  have hValLt : vw.toNat < (extractHolArena mem bundlePtr).length := by
    rw [extractHolArena_length]; exact ‹vw.toNat < _›
  refine ⟨hKeyEnc, hValLt, ?_, ?_⟩
  · intro hIsFvF
    have hHi31Zero : ((key64 >>> 32) >>> 31) = 0#64 := by
      by_cases hz : ((key64 >>> 32) >>> 31) = 0#64
      · exact hz
      · exfalso
        have hToN : ((key64 >>> 32) >>> 31).toNat ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq h0)
        rw [BitVec.toNat_ushiftRight] at hToN
        exact hToN (Decidable.of_not_not (of_decide_eq_false hIsFvF))
    sop_fire
    sop_prune_lets_lit
    have hReal : (~~~isZeroMask64 ((mem itemPtr).1 &&& 0xFFFFFFFF#64) &&&
        ~~~isZeroMask64 ((((mem itemPtr).1 &&& 0xFFFFFFFF#64) + 1#64) ^^^
          ((mem (bundlePtr + 13#64)).1 >>> 40))).getLsbD 0 = true := by
      simp [isZeroMask64, BitVec.getLsbD_and, maskOf_getLsbD_zero, maskOf_getElem_zero, BitVec.xor_eq_zero_iff, hNotLo, hNotHi]
    simp only [hReal, BitVec.reduceToNat, ↓reduceIte] at *
    let key64 := (mem itemPtr).2
    let vw := (mem (itemPtr ^^^ 1#64)).1
    have hValLtNA : vw.toNat < ((mem (bundlePtr + 13#64)).2 &&& 0xFFFFF#64).toNat := by
      rwa [extractHolArena_length] at hValLt
    have hViewVal := (viewAt_extractHolArena hValLtNA).1
    have hIsTy : (viewAt (extractHolArena mem bundlePtr) vw.toNat).isTy = true := by
      rw [hViewVal, decodeHolNode_view_isTy]
      simpa [hNotLo, hNotHi] using ‹_ < 4›
    exact ⟨by simpa [hNotLo, hNotHi, hHi31Zero] using ‹(key64 &&& 0xFFFFFFFF#64).toNat < (mem (bundlePtr + 12#64)).2.toNat›,
           hk32, hIsTy⟩
  · intro hIsFvT
    have hHi31Ne : ((key64 >>> 32) >>> 31) ≠ 0#64 := by
      intro hz
      have hToN : (key64 >>> 32).toNat >>> 31 = 0 := by
        rw [← BitVec.toNat_ushiftRight, hz]; rfl
      exact (of_decide_eq_true hIsFvT) hToN
    sop_fire
    sop_prune_lets_lit
    have hReal : (~~~isZeroMask64 ((mem itemPtr).1 &&& 0xFFFFFFFF#64) &&&
        ~~~isZeroMask64 ((((mem itemPtr).1 &&& 0xFFFFFFFF#64) + 1#64) ^^^
          ((mem (bundlePtr + 13#64)).1 >>> 40))).getLsbD 0 = true := by
      simp [isZeroMask64, BitVec.getLsbD_and, maskOf_getLsbD_zero, maskOf_getElem_zero, BitVec.xor_eq_zero_iff, hNotLo, hNotHi]
    have hFv : (~~~isZeroMask64 ((mem itemPtr).1 &&& 0xFFFFFFFF#64) &&&
        ~~~isZeroMask64 ((((mem itemPtr).1 &&& 0xFFFFFFFF#64) + 1#64) ^^^
          ((mem (bundlePtr + 13#64)).1 >>> 40)) &&&
        neZeroMask64 ((mem itemPtr).2 >>> 32 >>> 31)).getLsbD 0 = true := by
      rw [BitVec.getLsbD_and, hReal]
      simp only [neZeroMask64, maskOf_getLsbD_zero, Bool.true_and]
      exact decide_eq_true hHi31Ne
    simp only [hFv, ↓reduceIte] at *
    simp only [hReal, BitVec.reduceToNat, ↓reduceIte] at *
    let key64 := (mem itemPtr).2
    let vw := (mem (itemPtr ^^^ 1#64)).1
    have hValLtNA : vw.toNat < ((mem (bundlePtr + 13#64)).2 &&& 0xFFFFF#64).toNat := by
      rwa [extractHolArena_length] at hValLt
    have hKeyLtNA : (key64 &&& 0xFFFFFFFF#64).toNat < ((mem (bundlePtr + 13#64)).2 &&& 0xFFFFF#64).toNat := by
      simpa [hNotLo, hNotHi, hHi31Ne] using ‹(key64 &&& 0xFFFFFFFF#64).toNat < ((mem (bundlePtr + 13#64)).2 &&& 0xFFFFF#64).toNat›
    have hKeyLtAr : (key64 &&& 0xFFFFFFFF#64).toNat < (extractHolArena mem bundlePtr).length := by
      rwa [extractHolArena_length]
    obtain ⟨hViewVal, hRngVal⟩ := viewAt_extractHolArena hValLtNA
    have hViewKey := (viewAt_extractHolArena hKeyLtNA).1
    let rVal := (mem ((mem (bundlePtr + 2#64)).1 + vw)).2
    let rKey := (mem ((mem (bundlePtr + 2#64)).1 + (key64 &&& 0xFFFFFFFF#64))).2
    have hValGe4Lt9 : 4 ≤ ((mem rVal).1 &&& 0xFF#64).toNat ∧ ((mem rVal).1 &&& 0xFF#64).toNat < 9 := by
      have h := ‹(decide (4 ≤ _) && decide (_ < 9)) = true›
      simp only [hNotLo, hNotHi, decide_false, Bool.not_false, Bool.and_self, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq] at h
      exact h
    have hValIsTm : (viewAt (extractHolArena mem bundlePtr) vw.toNat).isTm = true := by
      rw [hViewVal, decodeHolNode_view_isTm]; exact hValGe4Lt9
    have hKeyTag5 : ((mem rKey).1 &&& 0xFF#64) = 5#64 := by
      simpa [hNotLo, hNotHi, hHi31Ne] using ‹(_ &&& 0xFF#64) = 5#64›
    have dKey := decodeHolNode_fields (mem rKey).1 (mem rKey).2
    have hKeyFvar : viewAt (extractHolArena mem bundlePtr) (key64 &&& 0xFFFFFFFF#64).toNat =
        .fvar ((mem rKey).1 >>> 32).toNat ((mem rKey).2 &&& 0xFFFFFFFF#64).toNat := by
      rw [hViewKey]; unfold Node.view; rw [dKey.1, hKeyTag5, dKey.2.2.1, dKey.2.2.2.1]; rfl
    have hValRng0 : rngAt (extractHolArena mem bundlePtr) vw.toNat = 0 := by
      have hr0 : (((mem rVal).1 >>> 8) &&& 0xFFFF#64) = 0#64 := by
        simpa [hNotLo, hNotHi] using ‹(((_ : BitVec 64) >>> 8) &&& 0xFFFF#64) = 0#64›
      rw [hRngVal, hr0]; rfl
    have hTyEq : tyAt (extractHolArena mem bundlePtr) vw.toNat = ((mem rKey).2 &&& 0xFFFFFFFF#64).toNat := by
      unfold tyAt
      rw [hViewVal, decodeHolNode_view_ty hValGe4Lt9]
      have hMuxEq : muxVal64 (~~~ltuMask64 ((mem rVal).1 &&& 0xFF#64) 7#64)
          ((mem rVal).2 >>> 32) ((mem rVal).2 &&& 0xFFFFFFFF#64) =
          ((mem rKey).2 &&& 0xFFFFFFFF#64) := by
        simpa [hNotLo, hNotHi, hHi31Ne] using ‹muxVal64 _ _ _ = _›
      rw [← hMuxEq]
      unfold muxVal64
      rw [leMask_bit0]
      by_cases h7 : 7 ≤ ((mem rVal).1 &&& 0xFF#64).toNat <;> simp [h7, rVal]
    exact ⟨hKeyLtAr, _, _, hKeyFvar, hValIsTm, hTyEq, hValRng0⟩





open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkHol

/-- `R_3 (HOL): zhBuildTreeSrc` satisfies its divide-and-conquer table-pinning contract. -/
theorem zhBuildTreeSrc_satisfies (H : Sponge64) (QRun : Block64 → Prop) :
    RegionSatisfiesContract zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun) zhBuildTreeSrc := by
  apply regionSatisfiesContract_of_opsBWP0 zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun)
    zhBuildTreeSrc rfl (by decide +kernel)
  intro mem a0 bundlePtr fuelIn
  sop_bvcgen (kernel)
  sop_norm_traps
  have hkValid : (a0 &&& 0xFF#64) = 0#64 ∨ (a0 &&& 0xFF#64) = 1#64 ∨
      (a0 &&& 0xFF#64) = 2#64 ∨ (a0 &&& 0xFF#64) = 3#64 := by
    have h := ‹((decide (_ = 0#64) || decide (_ = 1#64)) || (decide (_ = 2#64) || decide (_ = 3#64))) = true›
    simp +zetaDelta only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  simp only [zkHolContracts, show zhBuildTreeSrc.regionId = 3 from rfl]
  have hDepthLt30 : ((a0 >>> 8) &&& 0xFF#64).toNat < 30 := ‹_ < 30›
  -- The full depth and count words are mux chains over the kind (`v52`, `v55`); `v78` is
  -- `pow2Shift5Val v52`.
  have hfd : v52.toNat < 30 := ‹v52.toNat < _›
  have hdLe : v10.toNat ≤ v52.toNat := of_decide_eq_true ‹decide (v10.toNat ≤ v52.toNat) = true›
  have hcnt : v55.toNat ≤ 2 ^ v52.toNat := by
    have h := of_decide_eq_true ‹decide (v55.toNat ≤ v78.toNat) = true›
    rwa [show v78.toNat = 2 ^ v52.toNat from pow2Shift5Val_toNat hfd] at h
  rcases hkValid with hk | hk | hk | hk
  all_goals
    have hkNat : (a0 &&& 0xFF#64).toNat = _ := congrArg BitVec.toNat hk
    simp (config := { decide := true }) only [hkNat, BitVec.reduceToNat, ↓reduceIte]
    refine ⟨by decide, hDepthLt30, ?_, ?_, ?_, ?_⟩
    · simpa +zetaDelta [muxVal64, isZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero, hk,
        shiftOp_srl, UInt8.reduceToNat] using hfd
    · simpa +zetaDelta [muxVal64, isZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero, hk,
        shiftOp_srl, UInt8.reduceToNat] using hdLe
    · simpa +zetaDelta [muxVal64, isZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero, hk,
        shiftOp_srl, UInt8.reduceToNat] using hcnt
    intro i hBaseLe hIMin
    have hILtCnt : i < _ := Nat.lt_of_lt_of_le hIMin (Nat.min_le_left _ _)
    have hILtSpan : i < ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat + 2 ^ ((a0 >>> 8) &&& 0xFF#64).toNat :=
      Nat.lt_of_lt_of_le hIMin (Nat.min_le_right _ _)
    have hCnt24 : i < 2 ^ 24 := by
      have h := hILtCnt
      first
        | (rw [BitVec.toNat_and, show (0xFFFFF#64 : BitVec 64).toNat = 2 ^ 20 - 1 by decide,
               Nat.and_two_pow_sub_one_eq_mod] at h; omega)
        | (rw [BitVec.toNat_and, show (0xFFFFFF#64 : BitVec 64).toNat = 2 ^ 24 - 1 by decide,
               Nat.and_two_pow_sub_one_eq_mod] at h; omega)
        | (rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h;
           have := (mem (bundlePtr + 13#64)).2.isLt; have := (mem (bundlePtr + 13#64)).1.isLt; omega)
    by_cases hd0 : ((a0 >>> 8) &&& 0xFF#64) = 0#64
    · -- Leaf case (`depth = 0`):
      have hdZero : ((a0 >>> 8) &&& 0xFF#64).toNat = 0 := by rw [hd0]; rfl
      rw [hdZero, Nat.pow_zero] at hILtSpan
      have hIEqBase : i = ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat := by omega
      subst hIEqBase
      have hInB : ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat < _ := hILtCnt
      have hbBv : BitVec.ofNat 64 ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat =
          ((a0 >>> 16) &&& 0xFFFFFFFF#64) := bv64_ofNat_toNat _
      -- Unlock active leaf checks for this `kind`:
      have hD10 : v10 = 0#64 := hd0
      have hK8 : v8 = _ := hk
      have hIn54 : v12.toNat < v55.toNat := by
        simpa +zetaDelta [muxVal64, isZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero, hk,
          shiftOp_srl, UInt8.reduceToNat] using hInB
      sop_fire
      sop_prune_lets_lit
      simp (config := { decide := true }) only [muxVal64, isZeroMask64, ltuMask64, BitVec.getLsbD_and, maskOf_getLsbD_zero,
        maskOf_getElem_zero, hk, hd0, hInB, decide_true, decide_false, Bool.true_and, Bool.and_true,
        ↓reduceIte, reduceCtorEq] at *
      have hCallLeaf := ‹ContractCallOk (zkHolContracts H QRun) mem _› rfl
      refine ⟨fun hk0 => ?_, fun hk1 => ?_, fun hk2 => ?_, fun hk3 => ?_⟩
      · first
        | (exfalso; omega)
        | (have hReg := (‹_ = 4#64› : _ = (4#64 : BitVec 64))
           rw [hReg] at hCallLeaf
           simp only [zkHolContracts, BitVec.reduceToNat] at hCallLeaf
           obtain ⟨hdrOut, semOut, hPair, hHdr, hBuildNode⟩ := hCallLeaf
           have hMyIdx : ((readHash4 mem _).1 &&& 0xFFFFFFFF#64).toNat = ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat :=
             congrArg BitVec.toNat ‹(_ &&& 0xFFFFFFFF#64) = ((a0 >>> 16) &&& 0xFFFFFFFF#64)›
           rw [hMyIdx, hbBv] at hBuildNode
           obtain ⟨h0, h1, h2, h3⟩ := ‹(mem (mem _).1).1 = _ ∧ _›
           obtain ⟨s0, s1, s2, s3⟩ := ‹(mem (mem _).2).1 = _ ∧ _›
           have hEqH : readHash4 mem _ = readHash4 mem _ := hash256_of_words h0 h1 h2 h3
           have hEqS : readHash4 mem _ = readHash4 mem _ := hash256_of_words s0 s1 s2 s3
           rw [hPair] at hEqH hEqS
           exact hBuildNode (hEqH.symm.trans hHdr) hEqS.symm)
      · first
        | (exfalso; omega)
        | (have hReg := (‹_ = 6#64› : _ = (6#64 : BitVec 64))
           rw [hReg] at hCallLeaf
           simp only [zkHolContracts, BitVec.reduceToNat] at hCallLeaf
           obtain ⟨hCertH, hBuildMemo⟩ := hCallLeaf
           have hMyIdx : ((readHash4 mem _).1 &&& 0xFFFFFFFF#64).toNat = ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat :=
             congrArg BitVec.toNat ‹(_ &&& 0xFFFFFFFF#64) = ((a0 >>> 16) &&& 0xFFFFFFFF#64)›
           rw [hMyIdx, hbBv] at hBuildMemo
           obtain ⟨e0, e1, e2, e3⟩ := ‹_ ∧ _ ∧ _ ∧ _›
           have hEqT : readHash4 mem _ = readHash4 mem _ := hash256_of_words e0 e1 e2 e3
           exact hBuildMemo (hEqT.symm.trans hCertH) rfl)
      · first
        | (exfalso; omega)
        | (have hReg := (‹_ = 7#64› : _ = (7#64 : BitVec 64))
           rw [hReg] at hCallLeaf
           simp only [zkHolContracts, BitVec.reduceToNat] at hCallLeaf
           obtain ⟨hCertH, hBuildStep⟩ := hCallLeaf
           have hMyIdx : ((readHash4 mem _).1 &&& 0xFFFFFFFF#64).toNat = ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat :=
             congrArg BitVec.toNat ‹(_ &&& 0xFFFFFFFF#64) = ((a0 >>> 16) &&& 0xFFFFFFFF#64)›
           rw [hMyIdx, hbBv] at hBuildStep
           obtain ⟨e0, e1, e2, e3⟩ := ‹_ ∧ _ ∧ _ ∧ _›
           have hEqT : readHash4 mem _ = readHash4 mem _ := hash256_of_words e0 e1 e2 e3
           exact hBuildStep (hEqT.symm.trans hCertH) rfl)
      · first
        | (exfalso; omega)
        | (have hReg := (‹_ = 9#64› : _ = (9#64 : BitVec 64))
           rw [hReg] at hCallLeaf
           simp only [zkHolContracts, BitVec.reduceToNat] at hCallLeaf
           obtain ⟨hCertH, hBuildEnv⟩ := hCallLeaf
           have hMyIdx : ((readHash4 mem _).1 &&& 0xFFFFFFFF#64).toNat = ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat :=
             congrArg BitVec.toNat ‹(_ &&& 0xFFFFFFFF#64) = ((a0 >>> 16) &&& 0xFFFFFFFF#64)›
           rw [hMyIdx, hbBv] at hBuildEnv
           obtain ⟨e0, e1, e2, e3⟩ := ‹_ ∧ _ ∧ _ ∧ _›
           have hEqT : readHash4 mem _ = readHash4 mem _ := hash256_of_words e0 e1 e2 e3
           exact hBuildEnv (hEqT.symm.trans hCertH))
    · -- Branch case (`0 < depth < 30`):
      have hdPos : 0 < ((a0 >>> 8) &&& 0xFF#64).toNat := by
        by_cases hz : ((a0 >>> 8) &&& 0xFF#64).toNat = 0
        · exact absurd (BitVec.eq_of_toNat_eq hz) hd0
        · omega
      have hd1Eq : ((a0 >>> 8) &&& 0xFF#64) - 1#64 =
          BitVec.ofNat 64 (((a0 >>> 8) &&& 0xFF#64).toNat - 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      have hd1Lt30 : (((a0 >>> 8) &&& 0xFF#64) - 1#64).toNat < 30 := by
        rw [hd1Eq, BitVec.toNat_ofNat]; omega
      have hHalfNat : (pow2Shift5Val (((a0 >>> 8) &&& 0xFF#64) - 1#64)).toNat =
          2 ^ (((a0 >>> 8) &&& 0xFF#64).toNat - 1) := by
        rw [pow2Shift5Val_toNat hd1Lt30, hd1Eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hBaseLt24 : ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat < 2 ^ 24 := by omega
      have hPow29 : 2 ^ (((a0 >>> 8) &&& 0xFF#64).toNat - 1) ≤ 2 ^ 28 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hPowSplit : 2 ^ ((a0 >>> 8) &&& 0xFF#64).toNat =
          2 ^ (((a0 >>> 8) &&& 0xFF#64).toNat - 1) + 2 ^ (((a0 >>> 8) &&& 0xFF#64).toNat - 1) := by
        have hSucc : (((a0 >>> 8) &&& 0xFF#64).toNat - 1) + 1 = ((a0 >>> 8) &&& 0xFF#64).toNat := by omega
        conv => lhs; rw [← hSucc, Nat.pow_succ]
        omega
      by_cases hLeft : i < ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat + 2 ^ (((a0 >>> 8) &&& 0xFF#64).toNat - 1)
      · -- Left half `[baseIdx, baseIdx + 2^(depth - 1))`:
        have hBrDec : decide (((ShiftOp.eval (.srl 8) a0) &&& 0xFF#64) ≠ 0#64) = true :=
          decide_eq_true hd0
        have hLCall := (‹(decide (((ShiftOp.eval (.srl 8) a0) &&& 0xFF#64) ≠ 0#64) = true) →
          ContractCallOk (zkHolContracts H QRun) mem _› hBrDec) rfl
        dsimp +zetaDelta only [zkHolContracts, shiftOp_srl, shiftOp_sll] at hLCall
        change zkHolContracts H QRun 3 mem
          (((a0 &&& 0xFF#64) ||| ((((a0 >>> 8) &&& 0xFF#64) - 1#64) <<< 8)) |||
            (((a0 >>> 16) &&& 0xFFFFFFFF#64) <<< 16))
          bundlePtr [] v114 at hLCall
        simp only [zkHolContracts] at hLCall
        have hLArgEq :
            (((a0 &&& 0xFF#64) ||| ((((a0 >>> 8) &&& 0xFF#64) - 1#64) <<< 8)) |||
              (((a0 >>> 16) &&& 0xFFFFFFFF#64) <<< 16)) =
            ((BitVec.ofNat 64 (a0 &&& 0xFF#64).toNat |||
              ((BitVec.ofNat 64 (((a0 >>> 8) &&& 0xFF#64).toNat - 1)) <<< 8)) |||
              ((BitVec.ofNat 64 ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat) <<< 16)) := by
          rw [bv64_ofNat_toNat, ← hd1Eq, bv64_ofNat_toNat]
        obtain ⟨pk, pd, pb⟩ := pack_kind_depth_base (a0 &&& 0xFF#64).toNat
          (((a0 >>> 8) &&& 0xFF#64).toNat - 1) ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat
          (by rw [hkNat]; decide) (by omega) (by omega)
        rw [hLArgEq, pk, pd, pb] at hLCall
        have hkN : (BitVec.ofNat 64 (a0 &&& 0xFF#64).toNat).toNat = (a0 &&& 0xFF#64).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hkNat]; decide)]
        have hdN : (BitVec.ofNat 64 (((a0 >>> 8) &&& 0xFF#64).toNat - 1)).toNat =
            ((a0 >>> 8) &&& 0xFF#64).toNat - 1 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hbN : (BitVec.ofNat 64 ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat).toNat =
            ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hkN, hdN, hbN, hkNat] at hLCall
        simpa using hLCall.2.2.2.2.2 i hBaseLe (Nat.lt_min.mpr ⟨hILtCnt, hLeft⟩)
      · -- Right half `[baseIdx + 2^(depth - 1), min cnt (baseIdx + 2^depth))`:
        let rBaseNat := ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat + 2 ^ (((a0 >>> 8) &&& 0xFF#64).toNat - 1)
        have hrBaseLtCnt := Nat.lt_of_le_of_lt (show rBaseNat ≤ i by omega) hILtCnt
        have hrBaseEq : (((a0 >>> 16) &&& 0xFFFFFFFF#64) +
            pow2Shift5Val (((a0 >>> 8) &&& 0xFF#64) - 1#64)).toNat = rBaseNat := by
          rw [BitVec.toNat_add, hHalfNat]
          exact Nat.mod_eq_of_lt (by omega)
        have hCallRTrue : (decide (v10 ≠ 0#64) && decide (v109.toNat < v55.toNat)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hd0, ?_⟩
          rw [show v109.toNat = rBaseNat from hrBaseEq]
          simpa +zetaDelta [muxVal64, isZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero, hk,
            shiftOp_srl, UInt8.reduceToNat] using hrBaseLtCnt
        have hRCall := (‹(_ && _) = true → ContractCallOk (zkHolContracts H QRun) mem _› hCallRTrue) rfl
        dsimp +zetaDelta only [zkHolContracts, shiftOp_srl, shiftOp_sll] at hRCall
        change zkHolContracts H QRun 3 mem
          (((a0 &&& 0xFF#64) ||| ((((a0 >>> 8) &&& 0xFF#64) - 1#64) <<< 8)) |||
            ((((a0 >>> 16) &&& 0xFFFFFFFF#64) + pow2Shift5Val (((a0 >>> 8) &&& 0xFF#64) - 1#64)) <<< 16))
          bundlePtr [] v117 at hRCall
        simp only [zkHolContracts] at hRCall
        have hrBv : ((a0 >>> 16) &&& 0xFFFFFFFF#64) + pow2Shift5Val (((a0 >>> 8) &&& 0xFF#64) - 1#64) =
            BitVec.ofNat 64 rBaseNat := by
          rw [← hrBaseEq, bv64_ofNat_toNat]
        have hRArgEq :
            (((a0 &&& 0xFF#64) ||| ((((a0 >>> 8) &&& 0xFF#64) - 1#64) <<< 8)) |||
              ((((a0 >>> 16) &&& 0xFFFFFFFF#64) + pow2Shift5Val (((a0 >>> 8) &&& 0xFF#64) - 1#64)) <<< 16)) =
            ((BitVec.ofNat 64 (a0 &&& 0xFF#64).toNat |||
              ((BitVec.ofNat 64 (((a0 >>> 8) &&& 0xFF#64).toNat - 1)) <<< 8)) |||
              ((BitVec.ofNat 64 rBaseNat) <<< 16)) := by
          rw [bv64_ofNat_toNat, ← hd1Eq, hrBv]
        obtain ⟨pk, pd, pb⟩ := pack_kind_depth_base (a0 &&& 0xFF#64).toNat
          (((a0 >>> 8) &&& 0xFF#64).toNat - 1) rBaseNat
          (by rw [hkNat]; decide) (by omega) (by omega)
        rw [hRArgEq, pk, pd, pb] at hRCall
        have hkN : (BitVec.ofNat 64 (a0 &&& 0xFF#64).toNat).toNat = (a0 &&& 0xFF#64).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hkNat]; decide)]
        have hdN : (BitVec.ofNat 64 (((a0 >>> 8) &&& 0xFF#64).toNat - 1)).toNat =
            ((a0 >>> 8) &&& 0xFF#64).toNat - 1 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hbN : (BitVec.ofNat 64 rBaseNat).toNat = rBaseNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hkN, hdN, hbN, hkNat] at hRCall
        simpa using hRCall.2.2.2.2.2 i (by omega) (Nat.lt_min.mpr ⟨hILtCnt, by omega⟩)


section HashElimElab
open Lean Meta Elab Tactic

/-- Replaces every unconditional `ScopedSemSponge H QRun (ins ++ outs)` hypothesis in `LocalContext`
with its 4 exact output-word equations `o_k = (H (...)).k`. -/
elab "sop_elim_hashes" : tactic => withMainContext do
  let mut goal ← getMainGoal
  let lctx ← getLCtx
  let mut toAdd : Array (Name × Lean.Expr × Lean.Expr) := #[]
  let mut toClr : Array FVarId := #[]
  let mut idx : Nat := 0
  for decl in lctx do
    if decl.value?.isNone && decl.type.isAppOf ``ScopedSemSponge then
      try
        let pf ← mkAppM ``scopedSemSponge_hash8_words #[mkFVar decl.fvarId]
        let ty ← inferType pf
        idx := idx + 1
        toAdd := toAdd.push (Name.mkSimple s!"hhw{idx}", ty, pf)
        toClr := toClr.push decl.fvarId
      catch _ => pure ()
  for (nm, ty, pf) in toAdd do
    let g1 ← goal.assert nm ty pf
    let (_, g2) ← g1.intro1P
    goal := g2
  for fid in toClr.reverse do
    goal ← goal.tryClear fid
  replaceMainGoal [goal]

end HashElimElab

/-- `R_0 (HOL): zhRootSrc` satisfies `ZkHolRootContract H`. -/
theorem zhRootSrc_satisfies (H : Sponge64) (QRun : Block64 → Prop) :
    RegionSatisfiesContract zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun) zhRootSrc := by
  apply regionSatisfiesContract_of_opsBWP0 zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun)
    zhRootSrc rfl (by decide +kernel)
  intro mem hdrPtr modeFlag fuelIn
  sop_bvcgen (kernel)
  sop_norm_traps
  simp only [zkHolContracts, show zhRootSrc.regionId = 0 from rfl]
  dsimp only [ZkHolRootContract]
  let bundlePtr := (readHash4 mem (hdrPtr + 2#64)).2.2.2
  let depthsWord := (mem (bundlePtr + 13#64)).1
  let countsWord := (mem (bundlePtr + 13#64)).2
  let thDepthBv   := depthsWord &&& 0xFF#64
  let nodeDepthBv := (depthsWord >>> 8) &&& 0xFF#64
  let memoDepthBv := (depthsWord >>> 16) &&& 0xFF#64
  let stepDepthBv := (depthsWord >>> 24) &&& 0xFF#64
  let envDepthBv  := (depthsWord >>> 32) &&& 0xFF#64
  let nABv        := countsWord &&& 0xFFFFF#64
  let nMBv        := (countsWord >>> 20) &&& 0xFFFFFF#64
  let nSBv        := countsWord >>> 44
  let nEnvAllBv   := depthsWord >>> 40
  have hCountsOk : nABv ≠ 0#64 ∧ nSBv ≠ 0#64 ∧ 2 ≤ nEnvAllBv.toNat := by
    have h := ‹((decide (_ ≠ 0#64) && decide (_ ≠ 0#64)) && decide (2 ≤ _)) = true›
    simp +zetaDelta only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hNAPos : 0 < nABv.toNat := by
    by_cases hz : nABv.toNat = 0
    · exact absurd (BitVec.eq_of_toNat_eq hz) hCountsOk.1
    · omega
  have hNSPos : 0 < nSBv.toNat := by
    by_cases hz : nSBv.toNat = 0
    · exact absurd (BitVec.eq_of_toNat_eq hz) hCountsOk.2.1
    · omega
  have hThDLt30 : thDepthBv.toNat < 30 := ‹thDepthBv.toNat < 30›
  have hNodeDLt30 : nodeDepthBv.toNat < 30 := ‹nodeDepthBv.toNat < 30›
  have hMemoDLt30 : memoDepthBv.toNat < 30 := ‹memoDepthBv.toNat < 30›
  have hStepDLt30 : stepDepthBv.toNat < 30 := ‹stepDepthBv.toNat < 30›
  have hEnvDLt30  : envDepthBv.toNat < 30 := ‹envDepthBv.toNat < 30›

  -- Extract `R_3` tree certifications for `node`, `memo`, `step`, `env`:
  have hBNode := ‹ContractCallOk (zkHolContracts H QRun) mem ⟨3#64, ShiftOp.eval (.sll 8) _, bundlePtr, _, _, _, 0#64, []⟩› rfl
  have hBStep := ‹ContractCallOk (zkHolContracts H QRun) mem ⟨3#64, 2#64 ||| ShiftOp.eval (.sll 8) _, bundlePtr, _, _, _, 0#64, []⟩› rfl
  have hBEnv  := ‹ContractCallOk (zkHolContracts H QRun) mem ⟨3#64, 3#64 ||| ShiftOp.eval (.sll 8) _, bundlePtr, _, _, _, 0#64, []⟩› rfl
  change zkHolContracts H QRun 3 mem (nodeDepthBv <<< 8) bundlePtr [] v265 at hBNode
  change zkHolContracts H QRun 3 mem (2#64 ||| (stepDepthBv <<< 8)) bundlePtr [] v273 at hBStep
  change zkHolContracts H QRun 3 mem (3#64 ||| (envDepthBv <<< 8)) bundlePtr [] v277 at hBEnv
  simp only [zkHolContracts] at hBNode hBStep hBEnv

  -- Unpack `(kind ||| (d <<< 8))` at `baseIdx = 0`:
  have unpackRootArg : ∀ (k : Nat) (dBv : BitVec 64), k < 4 → dBv.toNat < 30 →
      let a := BitVec.ofNat 64 k ||| (dBv <<< 8)
      (a &&& 0xFF#64).toNat = k ∧
      ((a >>> 8) &&& 0xFF#64).toNat = dBv.toNat ∧
      ((a >>> 16) &&& 0xFFFFFFFF#64).toNat = 0 := by
    intro k dBv hk hd
    have haEq : (BitVec.ofNat 64 k ||| (dBv <<< 8)) =
        ((BitVec.ofNat 64 k ||| ((BitVec.ofNat 64 dBv.toNat) <<< 8)) ||| ((BitVec.ofNat 64 0) <<< 16)) := by
      rw [bv64_ofNat_toNat]; simp
    obtain ⟨pk, pd, pb⟩ := pack_kind_depth_base k dBv.toNat 0 hk hd (by decide)
    rw [← haEq] at pk pd pb
    refine ⟨?_, ?_, ?_⟩
    · rw [pk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · rw [pd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · rw [pb]; rfl

  have hNodeCerts : ∀ i < nABv.toNat, NodeEntryCert H QRun mem bundlePtr i := by
    have h0Eq : (nodeDepthBv <<< 8) = (BitVec.ofNat 64 0 ||| (nodeDepthBv <<< 8)) := by simp
    rw [h0Eq] at hBNode
    obtain ⟨uk, ud, ub⟩ := unpackRootArg 0 nodeDepthBv (by decide) hNodeDLt30
    rw [uk, ud, ub] at hBNode
    intro i hi
    exact (hBNode.2.2.2.2.2 i (Nat.zero_le i) (Nat.lt_min.mpr ⟨hi, by rw [Nat.zero_add]; exact Nat.lt_of_lt_of_le hi hBNode.2.2.2.2.1⟩)).1 rfl

  have hMemoCerts : ∀ j < nMBv.toNat, MemoEntryCert mem bundlePtr j := by
    intro j hj
    have hMNe0 : nMBv ≠ 0#64 := by
      intro hz; rw [hz] at hj; simp at hj
    have hMDec : decide (((ShiftOp.eval (.srl 20) (mem ((mem ((hdrPtr + 2#64) ^^^ 1#64)).2 + 13#64)).2) &&& 0xFFFFFF#64) ≠ 0#64) = true :=
      decide_eq_true hMNe0
    have hBMemo := (‹(decide (_ ≠ 0#64) = true) → ContractCallOk (zkHolContracts H QRun) mem ⟨3#64, 1#64 ||| _, _, _, _, _, 0#64, []⟩› hMDec) rfl
    change zkHolContracts H QRun 3 mem (1#64 ||| (memoDepthBv <<< 8)) bundlePtr [] v269 at hBMemo
    simp only [zkHolContracts] at hBMemo
    obtain ⟨uk, ud, ub⟩ := unpackRootArg 1 memoDepthBv (by decide) hMemoDLt30
    rw [uk, ud, ub] at hBMemo
    exact (hBMemo.2.2.2.2.2 j (Nat.zero_le j) (Nat.lt_min.mpr ⟨hj, by rw [Nat.zero_add]; exact Nat.lt_of_lt_of_le hj hBMemo.2.2.2.2.1⟩)).2.1 rfl

  have hStepCerts : ∀ k < nSBv.toNat, StepEntryCert H QRun mem bundlePtr k := by
    obtain ⟨uk, ud, ub⟩ := unpackRootArg 2 stepDepthBv (by decide) hStepDLt30
    rw [uk, ud, ub] at hBStep
    intro k hk
    exact (hBStep.2.2.2.2.2 k (Nat.zero_le k) (Nat.lt_min.mpr ⟨hk, by rw [Nat.zero_add]; exact Nat.lt_of_lt_of_le hk hBStep.2.2.2.2.1⟩)).2.2.1 rfl

  have hEnvCerts : ∀ idx < nEnvAllBv.toNat, EnvEntryCert mem bundlePtr idx := by
    obtain ⟨uk, ud, ub⟩ := unpackRootArg 3 envDepthBv (by decide) hEnvDLt30
    rw [uk, ud, ub] at hBEnv
    intro idx hidx
    exact (hBEnv.2.2.2.2.2 idx (Nat.zero_le idx) (Nat.lt_min.mpr ⟨hidx, by rw [Nat.zero_add]; exact Nat.lt_of_lt_of_le hidx hBEnv.2.2.2.2.1⟩)).2.2.2 rfl

  -- Extract `R_5` (`hol_sort`) and `R_10` (`hol_env_sort`):
  have hSortCall := ‹ContractCallOk (zkHolContracts H QRun) mem ⟨5#64, _, _, _, _, _, 0#64, []⟩› rfl
  have hEnvSortCall := ‹ContractCallOk (zkHolContracts H QRun) mem ⟨10#64, _, _, _, _, _, 0#64, []⟩› rfl
  change zkHolContracts H QRun 5 mem ((0#64 &&& 0xFFFFFFFF#64) ||| (nABv <<< 32)) v280 [] v285 at hSortCall
  change zkHolContracts H QRun 10 mem ((0#64 &&& 0xFFFFFFFF#64) ||| (nEnvAllBv <<< 32)) v286 [] v291
    at hEnvSortCall
  simp only [zkHolContracts] at hSortCall hEnvSortCall

  have unpackZeroPack32 : ∀ (hiBv : BitVec 64), hiBv.toNat < 2 ^ 32 →
      (((0#64 &&& 0xFFFFFFFF#64) ||| (hiBv <<< 32)) &&& 0xFFFFFFFF#64).toNat = 0 ∧
      (((0#64 &&& 0xFFFFFFFF#64) ||| (hiBv <<< 32)) >>> 32).toNat = hiBv.toNat := by
    intro hiBv h32
    obtain ⟨u0, u1⟩ := pack32_unpack 0#64 hiBv
    rw [u0, u1]
    have hMask : (hiBv &&& 0xFFFFFFFF#64).toNat = hiBv.toNat := by
      rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod]
      omega
    exact ⟨rfl, hMask⟩

  have hNA32 : nABv.toNat < 2 ^ 32 := by
    rw [BitVec.toNat_and, show (0xFFFFF#64 : BitVec 64).toNat = 2 ^ 20 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]; omega
  have hNEnv32 : nEnvAllBv.toNat < 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := depthsWord.isLt; omega

  have hSortWitness : ∃ sortIdxs : List Nat,
      sortIdxs.length = nABv.toNat ∧
      (∀ o ∈ sortIdxs, o < nABv.toNat) ∧
      StrictlySorted128 (sortIdxs.map fun o =>
        let r := (mem ((mem (bundlePtr + 2#64)).1 + BitVec.ofNat 64 o)).2
        ((mem r).1.toNat, (mem r).2.toNat)) := by
    obtain ⟨u0, u1⟩ := unpackZeroPack32 nABv hNA32
    have hSt1 : mem v280 = _ := ‹mem v280 = _›
    have hSt2 : mem v279 = _ := ‹mem v279 = _›
    rw [u0, u1, hSt1] at hSortCall
    dsimp only at hSortCall
    rw [hSt2] at hSortCall
    dsimp only [Nat.sub_zero] at hSortCall
    obtain ⟨idxs, hl, hi, hs, _⟩ := hSortCall (Nat.zero_le _)
    exact ⟨idxs, hl, hi, hs⟩

  have hEnvTableSorted : EnvTableSorted mem bundlePtr := by
    obtain ⟨u0, u1⟩ := unpackZeroPack32 nEnvAllBv hNEnv32
    have hESt : mem v286 = _ := ‹mem v286 = _›
    rw [u0, u1, hESt] at hEnvSortCall
    dsimp only at hEnvSortCall
    obtain ⟨hK0, hKLast, _, hAdj⟩ := hEnvSortCall
    exact ⟨hCountsOk.2.2, hK0 ⟨rfl, by omega⟩, hKLast (by omega), fun j hj => hAdj j (Nat.zero_le j) hj, hEnvCerts⟩

  -- Now prune local `ldecl`s and extract `HolTheoryRoot`, `goal_expr_hash`, and `settled_root` sponge equations:
  have hTargetLt : (readHash4 mem (hdrPtr + 6#64)).2.2.1.toNat < nSBv.toNat := ‹_ < nSBv.toNat›
  let tStepRec := (mem ((mem (bundlePtr + 3#64)).1 + (readHash4 mem (hdrPtr + 6#64)).2.2.1)).2
  have hTHypsLt : (readHash4 mem tStepRec).1.toNat < nABv.toNat := ‹_ < nABv.toNat›
  have hTConclLt : (readHash4 mem tStepRec).2.1.toNat < nABv.toNat := ‹_ < nABv.toNat›
  sop_elim_hashes
  -- The ten `hash8` sponge facts, in program order: `tf`, `calcTh`, `thi`, `calcGoal`, `ghi`,
  -- then the settle chain `p`, `bp`, `bph`, `bg`, `st`.
  obtain ⟨hqTf, tf0, tf1, tf2, tf3⟩ := hhw1
  obtain ⟨hqTh, th0, th1, th2, th3⟩ := hhw2
  obtain ⟨-, thi0, thi1, -, -⟩ := hhw3
  obtain ⟨hqG, cg0, cg1, cg2, cg3⟩ := hhw4
  obtain ⟨-, ghi0, ghi1, -, -⟩ := hhw5
  obtain ⟨-, p0, p1, p2, p3⟩ := hhw6
  obtain ⟨-, bp0, bp1, bp2, bp3⟩ := hhw7
  obtain ⟨-, bph0, bph1, bph2, bph3⟩ := hhw8
  obtain ⟨-, bg0, bg1, bg2, bg3⟩ := hhw9
  obtain ⟨-, st0, st1, st2, st3⟩ := hhw10
  refine ⟨hThDLt30, hNAPos, hNSPos, hCountsOk.2.2, hTargetLt, hTHypsLt, hTConclLt,
    ?_, hNodeCerts, hMemoCerts, hStepCerts, hEnvTableSorted, hSortWitness, ?_, ?_⟩
  · -- 1. `HolTheoryRoot` 48-byte equation:
    obtain ⟨e0, e1, e2, e3⟩ := ‹v239 = v10 ∧ v240 = v11 ∧ v241 = v12 ∧ v242 = v13›
    have h250 : v251 = v238 ^^^ v239 := rfl
    have h258 : v259 = (v253 &&& 0xFFFFFFFFFFFFFF00#64) ||| (v74 &&& 0xFF#64) := rfl
    have hTr4 := ‹v16 = v252›
    have hTr5 := ‹v17 = v259›
    rw [h250, tf1, tf2, tf3, th0, tf0] at thi0 thi1
    rw [tf0] at hqTh th0 th1 th2 th3
    rw [h258, thi1] at hTr5
    refine ⟨hqTh, hash256_of_words (th0.symm.trans e0) (th1.symm.trans e1) (th2.symm.trans e2)
      (th3.symm.trans e3), hTr4.trans thi0, hTr5⟩
  · -- 4. `goal_expr_hash` 48-byte equation:
    have hTHBv : BitVec.ofNat 64 (readHash4 mem tStepRec).1.toNat = (readHash4 mem tStepRec).1 :=
      bv64_ofNat_toNat _
    have hTCBv : BitVec.ofNat 64 (readHash4 mem tStepRec).2.1.toNat = (readHash4 mem tStepRec).2.1 :=
      bv64_ofNat_toNat _
    unfold extractHolSemAt
    dsimp only
    rw [hTHBv, hTCBv]
    obtain ⟨f0, f1, f2, f3⟩ := ‹v353 = v22 ∧ v354 = v23 ∧ v355 = v24 ∧ v356 = v25›
    have hGh4 := ‹v28 = v366›
    have hGh5 := ‹v29 = v367›
    rw [cg0, cg1, cg2, cg3] at ghi0 ghi1
    exact ⟨hqG, hash256_of_words (cg0.symm.trans f0) (cg1.symm.trans f1) (cg2.symm.trans f2)
      (cg3.symm.trans f3), hGh4.trans ghi0, hGh5.trans ghi1⟩
  · -- 5. Closed-mode (`nPorts = 0#64`) `settled_root` equation: the bus accumulator is the
    -- zero hash the region allocated before the (skipped) port fold.
    intro hNP0
    have h58 : v58 = 0#64 := hNP0
    have h299 : v300 = v294 := by
      show muxVal64 (neZeroMask64 v58) v299 v294 = v294
      simp [muxVal64, neZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero, h58]
    obtain ⟨hA0, hA1⟩ := ‹mem v294 = (v59, v293) ∧ mem (v294 ^^^ 1#64) = (v293, v21)›
    obtain ⟨hZ0, hZ1⟩ := ‹mem v293 = (v3, v3) ∧ mem (v293 ^^^ 1#64) = (v3, v3)›
    have h301 : v302 = v293 := (congrArg (fun p => (mem p).2) h299).trans (congrArg Prod.snd hA0)
    have h302 : v303 = v293 :=
      (congrArg (fun p => (mem (p ^^^ 1#64)).1) h299).trans (congrArg Prod.fst hA1)
    have h304 : v305 = v3 := (congrArg (fun p => (mem p).1) h301).trans (congrArg Prod.fst hZ0)
    have h305 : v306 = v3 := (congrArg (fun p => (mem p).2) h301).trans (congrArg Prod.snd hZ0)
    have h306 : v307 = v3 :=
      (congrArg (fun p => (mem (p ^^^ 1#64)).1) h301).trans (congrArg Prod.fst hZ1)
    have h307 : v308 = v3 :=
      (congrArg (fun p => (mem (p ^^^ 1#64)).2) h301).trans (congrArg Prod.snd hZ1)
    have h308 : v309 = v3 := (congrArg (fun p => (mem p).1) h302).trans (congrArg Prod.fst hZ0)
    have h309 : v310 = v3 := (congrArg (fun p => (mem p).2) h302).trans (congrArg Prod.snd hZ0)
    obtain ⟨hR0, hR1⟩ := ‹mem v396 = (v392, v393) ∧ mem (v396 ^^^ 1#64) = (v394, v395)›
    rw [bph0, bph1, bph2, bph3, bg0, bg1, bg2, bg3] at st0 st1 st2 st3
    rw [bp0, bp1, bp2, bp3, h308, h309] at st0 st1 st2 st3
    rw [p0, p1, p2, p3, h304, h305, h306, h307] at st0 st1 st2 st3
    exact hash256_of_words ((congrArg Prod.fst hR0).trans st0) ((congrArg Prod.snd hR0).trans st1)
      ((congrArg Prod.fst hR1).trans st2) ((congrArg Prod.snd hR1).trans st3)


end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zhFoldBusSrc_satisfies
  PanZk.ZkLean.SemVmBookSound.zlMerkleClimbSrc_satisfies
  PanZk.ZkLean.SemVmBookSound.zlMerkleOpenSrc_satisfies
  PanZk.ZkLean.SemVmBookSound.zhSortSrc_satisfies
  PanZk.ZkLean.SemVmBookSound.zhEnvSortSrc_satisfies
  PanZk.ZkLean.SemVmBookSound.zhEqPartsSrc_satisfies
  PanZk.ZkLean.SemVmBookSound.zhEnvEntrySrc_satisfies
  PanZk.ZkLean.SemVmBookSound.zhBuildTreeSrc_satisfies
  PanZk.ZkLean.SemVmBookSound.zhRootSrc_satisfies
