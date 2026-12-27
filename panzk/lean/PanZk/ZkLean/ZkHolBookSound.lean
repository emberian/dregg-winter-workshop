import PanZk.ZkLean.ZkHolRegionsCore
import PanZk.ZkLean.ZkHolRegionsNode
import PanZk.ZkLean.ZkHolRegionsMemo
import PanZk.ZkLean.ZkHolRegionsStep

/-!
# `PanZk.ZkLean.ZkHolBookSound`: an accepted run of `zkHolSemBook` gives a derivation

`zkHolSemBook_regions_sound` puts the contracts of the twelve regions together. The run hashes a finite list of
blocks (`traceBlocks`), and so does the statement (`holStatementBlocks`). Either two of these blocks collide, or
the run hashed a theory leaf to zero (the value of an empty Merkle slot), or the header's sequent is derivable from
the theory's axioms. `zkHolSemBook_built_theory_sound` is the form a receiver uses, with the theory's tree computed from
its axioms.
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

theorem memoTablePinned_of_certs {mem : Heap} {bundlePtr : BitVec 64}
    (hM : ∀ j < (((mem (bundlePtr + 13#64)).2 >>> 20) &&& 0xFFFFFF#64).toNat, MemoEntryCert mem bundlePtr j) :
    MemoTablePinned mem bundlePtr := by
  intro j hj
  have hc := hM j hj (by rw [extractHolMemo_length]; exact hj)
  exact hc.1

theorem stepTablePinned_of_certs {H : Sponge64} {QRun : Block64 → Prop} {mem : Heap} {bundlePtr : BitVec 64}
    (hS : ∀ k < ((mem (bundlePtr + 13#64)).2 >>> 44).toNat, StepEntryCert H QRun mem bundlePtr k) :
    StepTablePinned mem bundlePtr := by
  intro k hk
  exact (hS k hk hk).1

/-- At the root, `R_3` certified the counted slots and `R_10` checked the
environment order. Transport those bounds to the extracted DAG so its traversals
use the certificates and pins for the very same bundle. -/
theorem ZkHolRootContract.checkedTables {H : Sponge64} {QRun : Block64 → Prop} {mem : Heap}
    {hdrPtr modeFlag ret : BitVec 64} (root : ZkHolRootContract H QRun mem hdrPtr modeFlag ret)
    (tbExt : Tables) :
    let b := (readHash4 mem (hdrPtr + 2#64)).2.2.2
    let D := extractHolDag mem b tbExt
    EnvTableSorted mem b ∧ MemoTablePinned mem b ∧ StepTablePinned mem b ∧
    (∀ i < D.w.ar.length, NodeSemHashStep H QRun D.w.ar (extractHolSemAt mem b) i) ∧
    (∀ j < D.w.memo.length, MemoEntryCert mem b j) ∧
    (∀ k < D.steps.length, StepEntryCert H QRun mem b k) := by
  let b := (readHash4 mem (hdrPtr + 2#64)).2.2.2
  dsimp only [ZkHolRootContract] at root
  obtain ⟨_, _, _, _, _, _, _, _, nodes, memos, steps, sorted, _⟩ := root
  refine ⟨sorted, memoTablePinned_of_certs memos, stepTablePinned_of_certs steps, ?_, ?_, ?_⟩
  · intro i hi
    have h : i < (extractHolArena mem b).length := hi
    exact (nodes i (by rw [← extractHolArena_length]; exact h) h).2.2.1
  · intro j hj
    have h : j < (extractHolMemo mem b).length := hj
    rw [extractHolMemo_length] at h
    exact memos j h
  · intro k hk
    apply steps k
    simpa only [extractHolDag, List.length_map, List.length_range] using hk

/-- Canonical 256-bit closed-mode `settled_root` settled at `readHash4 mem rec.ret`. -/
def holClosedSettledRoot (H : Sponge64) (thRoot : Digest48) (thDepth : Nat)
    (goalHash : Digest48) (modeFlag : BitVec 64) : Hash256 :=
  let dBv := BitVec.ofNat 64 thDepth
  let p := H (domZoleanPre, thRoot.lo.1, thRoot.lo.2.1, thRoot.lo.2.2.1, thRoot.lo.2.2.2, thRoot.w4, thRoot.w5, dBv)
  let bp := H (p.1, p.2.1, p.2.2.1, p.2.2.2, 0#64, 0#64, 0#64, 0#64)
  let bph := H (bp.1, bp.2.1, bp.2.2.1, bp.2.2.2, 0#64, 0#64, dBv, 0#64)
  let bg := H (domZoleanGoal, goalHash.lo.1, goalHash.lo.2.1, goalHash.lo.2.2.1, goalHash.lo.2.2.2, goalHash.w4, goalHash.w5, modeFlag)
  hashPair H bph bg

/-- Trace-Scoped `ZkHolRootContract → Deriv` Assembly Theorem:
Either `CollisionAmong H Q` holds on the finite union `Q b := QRun b ∨ b ∈ holStatementBlocks ...`,
or `HolEmptyLeafPreimageAmong H QRun` holds on a block actually queried by the run (`QRun`),
or `extractHolDag` yields an accepted `D : PanZk.ZkHol.Dag` and `PanZk.HolMeta.Deriv theoryAxioms goalHyps goalConcl`. -/
theorem zkHolRootContract_implies_deriv
    (H : Sponge64) (QRun : Block64 → Prop) (mem : Heap) (hdrPtr modeFlag ret : BitVec 64)
    (hRoot : ZkHolRootContract H QRun mem hdrPtr modeFlag ret)
    (tb : Tables) (hTbWf : HolTablesWf tb)
    (tablesDigest : Digest48)
    (thDepth : Nat) (hthDepth : thDepth < 30) (thTree : MerkleTree H thDepth)
    (theoryAxioms : List (List Term × Term))
    (hTree : HolTheoryTreeCommits H tb thTree theoryAxioms)
    (goalHyps : List Term) (goalConcl : Term)
    (hClosed : (mem ((readHash4 mem (hdrPtr + 2#64)).2.2.2 + 10#64)).1 = 0#64)
    (hThRoot :
      let (tr0, tr1, tr2, tr3) := readHash4 mem hdrPtr
      let (tr4, tr5, _, _) := readHash4 mem (hdrPtr + 2#64)
      ({ lo := (tr0, tr1, tr2, tr3), w4 := tr4, w5 := tr5 } : Digest48) =
        holTheoryRootHash48 H tb tablesDigest thDepth thTree.root)
    (hGoalHash :
      let (gh0, gh1, gh2, gh3) := readHash4 mem (hdrPtr + 4#64)
      let (gh4, gh5, _, _) := readHash4 mem (hdrPtr + 6#64)
      holSequentHash48? H tb goalHyps goalConcl =
        some { lo := (gh0, gh1, gh2, gh3), w4 := gh4, w5 := gh5 }) :
    let stmtBlocks := holStatementBlocks H tb tablesDigest thTree theoryAxioms goalHyps goalConcl
    CollisionAmong H (fun b => QRun b ∨ b ∈ stmtBlocks) ∨
    HolEmptyLeafPreimageAmong H QRun ∨
      (let bundlePtr := (readHash4 mem (hdrPtr + 2#64)).2.2.2
       let nNames := (mem (bundlePtr + 12#64)).1
       let nStrs := (mem (bundlePtr + 12#64)).2
       let tbExt := extendHolTables tb nNames.toNat nStrs.toNat
       let D := extractHolDag mem bundlePtr tbExt
       ∃ tHyps tConcl : Nat,
         checkDag D = true ∧
         exports D tHyps tConcl = true ∧
         decL D.w.ar tb tHyps = goalHyps ∧
         decTm D.w.ar tb tConcl = goalConcl ∧
         Deriv theoryAxioms goalHyps goalConcl ∧
         readHash4 mem ret =
           holClosedSettledRoot H
             (holTheoryRootHash48 H tb tablesDigest thDepth thTree.root)
             thDepth
             { lo := readHash4 mem (hdrPtr + 4#64)
               w4 := (readHash4 mem (hdrPtr + 6#64)).1
               w5 := (readHash4 mem (hdrPtr + 6#64)).2.1 }
             modeFlag) := by
  let stmtBlocks := holStatementBlocks H tb tablesDigest thTree theoryAxioms goalHyps goalConcl
  let Q : Block64 → Prop := fun b => QRun b ∨ b ∈ stmtBlocks
  have hRunSub : ∀ b, QRun b → Q b := fun _ hb => Or.inl hb
  have hStmtSub : ∀ b ∈ stmtBlocks, Q b := fun _ hb => Or.inr hb
  rcases collisionAmong_or_injOn H Q with hColl | hInj
  · exact Or.inl hColl
  · by_cases hPre : HolEmptyLeafPreimageAmong H QRun
    · exact Or.inr (Or.inl hPre)
    · refine Or.inr (Or.inr ?_)
      let bundlePtr := (readHash4 mem (hdrPtr + 2#64)).2.2.2
      let nNames := (mem (bundlePtr + 12#64)).1
      let nStrs := (mem (bundlePtr + 12#64)).2
      let tbExt := extendHolTables tb nNames.toNat nStrs.toNat
      let D := extractHolDag mem bundlePtr tbExt
      obtain ⟨hEnvSort, hMemoPin, hStepPin, hSemAll, hMemoCerts, hStepCerts⟩ :=
        hRoot.checkedTables tbExt
      dsimp only [ZkHolRootContract] at hRoot
      obtain ⟨hThD30, hNAPos, hNSPos, hNEnvGe2, hTargetLt, hTHypsLt, hTConclLt,
        hThEqs, hNodeCerts, _, _, _,
        ⟨sortIdxs, hSortLen, hSortIn, hSortStrict⟩, hGoalEqs, hSettled⟩ := hRoot
      obtain ⟨pEq0, pAr1, pBo2, pNdN, pNdS, pLenN, pLenS, pAgN, pAgS⟩ :=
        extendHolTables_props hTbWf nNames.toNat nStrs.toNat
      have hArLen : (extractHolArena mem bundlePtr).length =
          ((mem (bundlePtr + 13#64)).2 &&& 0xFFFFF#64).toNat :=
        extractHolArena_length mem bundlePtr
      have hArenaOk : arenaOk D.w.ar D.w.tb = true := by
        unfold arenaOk
        rw [List.all_eq_true]
        intro idx hIdxR
        rw [List.mem_range] at hIdxR
        have hIdxNA : idx < ((mem (bundlePtr + 13#64)).2 &&& 0xFFFFF#64).toNat := by
          simpa [D, extractHolDag, extractHolWitness, hArLen] using hIdxR
        exact ((hNodeCerts idx hIdxNA (by rw [hArLen]; exact hIdxNA)).2.2.2 hMemoPin tbExt pLenN pLenS).1
      have hAbsCov : absCovered D.w = true := by
        unfold absCovered
        rw [List.all_eq_true]
        intro idx hIdxR
        rw [List.mem_range] at hIdxR
        have hIdxNA : idx < ((mem (bundlePtr + 13#64)).2 &&& 0xFFFFF#64).toNat := by
          simpa [D, extractHolDag, extractHolWitness, hArLen] using hIdxR
        have hAbs := ((hNodeCerts idx hIdxNA (by rw [hArLen]; exact hIdxNA)).2.2.2 hMemoPin tbExt pLenN pLenS).2
        change (match viewAt (extractHolArena mem bundlePtr) idx with
          | .abs bty body _ => ((extractHolWitness mem bundlePtr tbExt).memo.any fun q =>
              q.kind == 3 && q.src == body && q.env == bty && q.cut == 0)
          | _ => true) = true
        cases hv : viewAt (extractHolArena mem bundlePtr) idx <;>
          (have hv' : viewAt (extractHolArena mem (readHash4 mem (hdrPtr + 2#64)).2.2.2) idx = _ := hv
           simp only [hv'] at hAbs
           first | exact hAbs | simp_all)
      have hTablesOk : tablesOk D.w.ar D.w.tb = true := by
        refine tablesOk_of_holSort pEq0 pAr1 pBo2 pNdN pNdS hArenaOk ?_
          (by rw [hArLen]; exact hSortLen)
          (by intro o ho; rw [hArLen]; exact hSortIn o ho)
          hSortStrict
        intro i hi
        have hiNA : i < ((mem (bundlePtr + 13#64)).2 &&& 0xFFFFF#64).toNat := by rwa [← hArLen]
        obtain ⟨hp, hc, _⟩ := hNodeCerts i hiNA hi
        exact ⟨hp, hc⟩
      have hEnvsOk : envsOk D.w = true :=
        envsOk_of_envTableSorted hEnvSort pLenS
      have hMemoAllOk : memoAllOk D.w = true := by
        unfold memoAllOk
        rw [List.all_eq_true]
        intro j hjR
        rw [List.mem_range] at hjR
        have hjNM : j < (((mem (bundlePtr + 13#64)).2 >>> 20) &&& 0xFFFFFF#64).toNat := by
          simpa [D, extractHolDag, extractHolWitness, extractHolMemo_length] using hjR
        have hGetM : D.w.memo[j]? =
            some (let itemPtr := (mem ((mem (mem (bundlePtr + 14#64)).1).2 + BitVec.ofNat 64 j)).2
                  let (_, mw0, mw1, mw2) := readHash4 mem itemPtr
                  let (m2_m3, _, _, _) := readHash4 mem (itemPtr + 2#64)
                  decodeHolMRow mw0 mw1 mw2 m2_m3) := by
          unfold D extractHolDag extractHolWitness extractHolMemo
          dsimp only
          rw [List.getElem?_map, List.getElem?_range hjNM]
          rfl
        rw [hGetM]
        exact (hMemoCerts j hjR hjR).2 hMemoPin hEnvSort tbExt hTablesOk
      have hBaseOk : baseOk D.w = true := by
        unfold baseOk
        simp [hArenaOk, hTablesOk, hEnvsOk, hMemoAllOk, hAbsCov]
      have hStepsLen : D.steps.length = ((mem (bundlePtr + 13#64)).2 >>> 44).toNat := by
        simp [D, extractHolDag]
      have hStepsOk : ((List.range D.steps.length).all fun k =>
          match D.steps[k]? with | some s => stepOk D k s | none => false) = true := by
        rw [List.all_eq_true]
        intro k hkR
        rw [List.mem_range] at hkR
        have hkNS : k < ((mem (bundlePtr + 13#64)).2 >>> 44).toNat := by
          rwa [← hStepsLen]
        have hGetS : D.steps[k]? =
            some (let itemPtr := (mem ((mem ((mem (bundlePtr + 14#64)).1 + 1#64)).1 + BitVec.ofNat 64 k)).2
                  let (_, rule_aux, p0_p1, hyps_concl) := readHash4 mem itemPtr
                  let (o1_o2, o3_o4, _, _) := readHash4 mem (itemPtr + 2#64)
                  decodeHolStep mem bundlePtr k rule_aux p0_p1 hyps_concl o1_o2 o3_o4) := by
          unfold D extractHolDag
          dsimp only
          rw [List.getElem?_map, List.getElem?_range hkNS]
          rfl
        rw [hGetS]
        exact ((hStepCerts k hkR hkNS).2 hMemoPin hStepPin tbExt).1
      have hCheckDag : checkDag D = true := by
        unfold checkDag
        rw [Bool.and_eq_true]
        exact ⟨hBaseOk, hStepsOk⟩
      let targetStepIdx := (readHash4 mem (hdrPtr + 6#64)).2.2.1
      let tStepRec := (mem ((mem (bundlePtr + 3#64)).1 + targetStepIdx)).2
      let tHyps := (readHash4 mem tStepRec).1.toNat
      let tConcl := (readHash4 mem tStepRec).2.1.toNat
      have hExports : exports D tHyps tConcl = true := by
        unfold exports
        rw [Bool.and_eq_true]
        refine ⟨hCheckDag, List.any_eq_true.mpr ?_⟩
        obtain ⟨hSH, hSC⟩ := stepAt_of_stepPinned (tbExt := tbExt) hStepPin hTargetLt
        have hStepGet : D.steps[targetStepIdx.toNat]? = some (stepAt D targetStepIdx.toNat) := by
          unfold stepAt
          have hLt : targetStepIdx.toNat < D.steps.length := by rwa [hStepsLen]
          rw [List.getElem?_eq_getElem hLt]; rfl
        refine ⟨stepAt D targetStepIdx.toNat, List.mem_of_getElem? hStepGet, ?_⟩
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨hSH, hSC⟩
      have hTreeRootEq : readHash4 mem bundlePtr = thTree.root ∧
          ((mem (bundlePtr + 13#64)).1 &&& 0xFF#64) = BitVec.ofNat 64 thDepth ∧
          ((mem (bundlePtr + 13#64)).1 &&& 0xFF#64).toNat = thDepth := by
        dsimp only at hThRoot
        have hLoEq : (readHash4 mem hdrPtr) = (holTheoryRootHash48 H tb tablesDigest thDepth thTree.root).lo :=
          congrArg Digest48.lo hThRoot
        unfold holTheoryRootHash48 at hLoEq
        dsimp only at hLoEq
        have hCalcEq : H (domHolRoot, (mem (bundlePtr + 13#64)).1 &&& 0xFF#64, _, _,
            (readHash4 mem bundlePtr).1, (readHash4 mem bundlePtr).2.1,
            (readHash4 mem bundlePtr).2.2.1, (readHash4 mem bundlePtr).2.2.2) =
          H (domHolRoot, BitVec.ofNat 64 thDepth, _, _,
            thTree.root.1, thTree.root.2.1, thTree.root.2.2.1, thTree.root.2.2.2) :=
          hThEqs.2.1.trans hLoEq
        have hStmtThQ :=
          (fun (b : Block64) (_ : H _ = H b) (hb : b ∈ stmtBlocks) => hStmtSub b hb) _ hCalcEq
            (by simp [stmtBlocks, holStatementBlocks, holTheoryRootBlocks])
        obtain ⟨_, hDWord, _, _, hm0, hm1, hm2, hm3⟩ :=
          block64_eq (hInj _ _ (hRunSub _ hThEqs.1) hStmtThQ hCalcEq)
        have hThDLt64 : thDepth < 2 ^ 64 := by omega
        have hDWord : (mem (bundlePtr + 13#64)).1 &&& 0xFF#64 = BitVec.ofNat 64 thDepth := hDWord
        have hDEq : ((mem (bundlePtr + 13#64)).1 &&& 0xFF#64).toNat = thDepth := by
          rw [hDWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hThDLt64]
        exact ⟨hash256_of_words hm0 hm1 hm2 hm3, hDWord, hDEq⟩
      have hTreeBlocksQ : ∀ b ∈ merkleTreeBlocks thTree, Q b := by
        intro b hb
        apply hStmtSub
        simp [stmtBlocks, holStatementBlocks, hb]
      have hAxsSub : ∀ seq ∈ axsOf D, seq ∈ theoryAxioms := by
        intro seq hSeq
        unfold axsOf at hSeq
        obtain ⟨pair, hPairMem, rfl⟩ := List.mem_map.mp hSeq
        unfold D extractHolDag at hPairMem
        dsimp only at hPairMem
        obtain ⟨k, hkFilt, hPairEq⟩ := List.mem_map.mp hPairMem
        obtain ⟨hkRange, hkIsAx⟩ := List.mem_filter.mp hkFilt
        rw [List.mem_range] at hkRange
        unfold isHolAxiomStepAt at hkIsAx
        dsimp only at hkIsAx
        rw [beq_iff_eq] at hkIsAx
        obtain ⟨_, hAxOpen⟩ := (hStepCerts k (by rw [hStepsLen]; exact hkRange) hkRange).2 hMemoPin hStepPin tbExt
        obtain ⟨hAhLt, hAcLt, hRawLt, path, hPathLen, hqP, hqL, hqClimb, hClimb⟩ := hAxOpen hkIsAx
        rw [hTreeRootEq.1] at hClimb
        rw [hTreeRootEq.2.2] at hRawLt hPathLen
        let rawAux := ((readHash4 mem (mem ((mem ((mem (bundlePtr + 14#64)).1 + 1#64)).1 + BitVec.ofNat 64 k)).2).2.1 >>> 32).toNat
        have hClimbSubQ : ∀ b ∈ merkleClimbBlocks H _ rawAux path, Q b :=
          fun b hb => hRunSub b (hqClimb b hb)
        have hLeafEq := merkleClimb_sound_on hInj thTree _ rawAux path hTreeBlocksQ hClimbSubQ hPathLen hRawLt hClimb
        have hTreeAt := hTree.2 rawAux hRawLt
        cases hAxAt : theoryAxioms[rawAux]? with
        | none =>
          rw [hAxAt] at hTreeAt
          rw [hTreeAt] at hLeafEq
          exact False.elim (hPre ⟨_, hqL, rfl, hLeafEq⟩)
        | some axSeqPair =>
          rcases axSeqPair with ⟨axHyps, axConcl⟩
          rw [hAxAt] at hTreeAt
          have hAxSubStmt : ∀ b ∈ holAxiomLeafBlocks H tb rawAux axHyps axConcl, Q b := by
            intro b hb
            apply hStmtSub
            have hInAll := holAxiomLeafBlocks_sub_all H tb theoryAxioms 0 rawAux axHyps axConcl hAxAt b (by simpa using hb)
            simp [stmtBlocks, holStatementBlocks, hInAll]
          unfold holAxiomLeafHash? at hTreeAt
          simp only [Option.bind_eq_bind] at hTreeAt
          cases hLH : holListSemHash? H tb axHyps with
          | none => simp [hLH] at hTreeAt
          | some hh =>
            cases hCH : holTmSemHash? H tb axConcl with
            | none => simp [hLH, hCH] at hTreeAt
            | some ch =>
              simp only [hLH, hCH, Option.bind_some, Option.some.injEq] at hTreeAt
              have hLeafMatch := hLeafEq.trans hTreeAt.symm
              have hStmtLeafQ : Q (domHolLeaf, BitVec.ofNat 64 rawAux, (hashPair H hh ch).1,
                  (hashPair H hh ch).2.1, (hashPair H hh ch).2.2.1, (hashPair H hh ch).2.2.2, 0#64, 0#64) :=
                hAxSubStmt _ (by simp [holAxiomLeafBlocks, hLH, hCH])
              have hStmtPairQ : Q (hashPairBlock hh ch) :=
                hAxSubStmt _ (by simp [holAxiomLeafBlocks, hLH, hCH])
              have hAxHypsQ : ∀ b ∈ holListSemBlocks H tb axHyps, Q b :=
                fun b hb => hAxSubStmt b (by simp [holAxiomLeafBlocks, hLH, hCH, hb])
              have hAxConclQ : ∀ b ∈ holTmSemBlocks H tb axConcl, Q b :=
                fun b hb => hAxSubStmt b (by simp [holAxiomLeafBlocks, hLH, hCH, hb])
              obtain ⟨_, _, hw2, hw3, hw4, hw5, _, _⟩ :=
                block64_eq (hInj _ _ (hRunSub _ hqL) hStmtLeafQ hLeafMatch)
              obtain ⟨hSemAh, hSemAc⟩ :=
                hInj.hashPair_inj (hRunSub _ hqP) hStmtPairQ (hash256_of_words hw2 hw3 hw4 hw5)
              obtain ⟨hDecL1, _⟩ := semAt_decL_eq_on hInj hRunSub hTbWf pAgN pAgS hSemAll axHyps
                (by simpa [D, extractHolDag, extractHolWitness] using hAhLt) hLH hAxHypsQ hSemAh
              obtain ⟨hDecC1, _⟩ := semAt_decTm_eq_on hInj hRunSub hTbWf pAgN pAgS hSemAll axConcl
                (by simpa [D, extractHolDag, extractHolWitness] using hAcLt) hCH hAxConclQ hSemAc
              change (decL (extractHolArena mem bundlePtr) tbExt pair.1,
                      decTm (extractHolArena mem bundlePtr) tbExt pair.2) ∈ theoryAxioms
              rw [← hPairEq]
              have hL : decL (extractHolArena mem bundlePtr) tbExt (holAxiomPairAt mem bundlePtr k).1 = axHyps :=
                hDecL1
              have hC : decTm (extractHolArena mem bundlePtr) tbExt (holAxiomPairAt mem bundlePtr k).2 = axConcl :=
                hDecC1
              rw [hL, hC]
              exact List.mem_of_getElem? hAxAt
      dsimp only at hGoalHash
      have hGoalSubStmt : ∀ b ∈ holSequentBlocks H tb goalHyps goalConcl, Q b := by
        intro b hb
        apply hStmtSub
        simp [stmtBlocks, holStatementBlocks, hb]
      unfold holSequentHash48? at hGoalHash
      simp only [Option.bind_eq_bind] at hGoalHash
      cases hGL : holListSemHash? H tb goalHyps with
      | none => simp [hGL] at hGoalHash
      | some ghh =>
        cases hGC : holTmSemHash? H tb goalConcl with
        | none => simp [hGL, hGC] at hGoalHash
        | some gch =>
          simp only [hGL, hGC, Option.bind_some, Option.some.injEq, Digest48.mk.injEq] at hGoalHash
          have hGoalPairEq : hashPair H (extractHolSemAt mem bundlePtr tHyps)
              (extractHolSemAt mem bundlePtr tConcl) = hashPair H ghh gch :=
            hGoalEqs.2.1.trans hGoalHash.1.symm
          have hStmtGPairQ : Q (hashPairBlock ghh gch) :=
            hGoalSubStmt _ (by simp [holSequentBlocks, hGL, hGC])
          have hGHypsQ : ∀ b ∈ holListSemBlocks H tb goalHyps, Q b :=
            fun b hb => hGoalSubStmt b (by simp [holSequentBlocks, hGL, hGC, hb])
          have hGConclQ : ∀ b ∈ holTmSemBlocks H tb goalConcl, Q b :=
            fun b hb => hGoalSubStmt b (by simp [holSequentBlocks, hGL, hGC, hb])
          obtain ⟨hSemTH, hSemTC⟩ :=
            hInj.hashPair_inj (hRunSub _ hGoalEqs.1) hStmtGPairQ hGoalPairEq
          have hTHAr : tHyps < D.w.ar.length := by
            simpa [D, extractHolDag, extractHolWitness, hArLen] using hTHypsLt
          have hTCAr : tConcl < D.w.ar.length := by
            simpa [D, extractHolDag, extractHolWitness, hArLen] using hTConclLt
          obtain ⟨hDecGL_ext, hDecGL_tb⟩ := semAt_decL_eq_on hInj hRunSub hTbWf pAgN pAgS hSemAll goalHyps hTHAr hGL hGHypsQ hSemTH
          obtain ⟨hDecGC_ext, hDecGC_tb⟩ := semAt_decTm_eq_on hInj hRunSub hTbWf pAgN pAgS hSemAll goalConcl hTCAr hGC hGConclQ hSemTC
          have hDerivExt : Deriv (axsOf D) (decL D.w.ar D.w.tb tHyps) (decTm D.w.ar D.w.tb tConcl) :=
            zkHolDag_exports_sound hExports
          rw [show decL D.w.ar D.w.tb tHyps = goalHyps from hDecGL_ext,
            show decTm D.w.ar D.w.tb tConcl = goalConcl from hDecGC_ext] at hDerivExt
          have hDerivGoal : Deriv theoryAxioms goalHyps goalConcl :=
            deriv_mono_axs hAxsSub hDerivExt
          have hSettledGoal :
              readHash4 mem ret =
                holClosedSettledRoot H
                  (holTheoryRootHash48 H tb tablesDigest thDepth thTree.root)
                  thDepth
                  { lo := readHash4 mem (hdrPtr + 4#64)
                    w4 := (readHash4 mem (hdrPtr + 6#64)).1
                    w5 := (readHash4 mem (hdrPtr + 6#64)).2.1 }
                  modeFlag := by
            unfold holClosedSettledRoot
            dsimp only at hThRoot ⊢
            rw [← hThRoot, ← hTreeRootEq.2.1]
            dsimp only
            exact hSettled hClosed
          exact ⟨tHyps, tConcl, hCheckDag, hExports, hDecGL_tb, hDecGC_tb, hDerivGoal, hSettledGoal⟩

/-- All 12 regions (`R_0 .. R_11`) of `zkHolSemBook` satisfy `zkHolContracts H QRun` under `ScopedSemSponge H QRun`. -/
theorem zkHolSemBook_all_regions_satisfy (H : Sponge64) (QRun : Block64 → Prop) :
    ∀ src ∈ zkHolSemBook.srcs,
      RegionSatisfiesContract zkHolSemBook (ScopedSemSponge H QRun) (zkHolContracts H QRun) src := by
  intro src hsrc
  simp only [zkHolSemBook, List.mem_cons, List.not_mem_nil, or_false] at hsrc
  rcases hsrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact zhRootSrc_satisfies H QRun
  · exact zlMerkleClimbSrc_satisfies H QRun
  · exact zlMerkleOpenSrc_satisfies H QRun
  · exact zhCheckTableSrc_satisfies H QRun
  · exact zhNodeSrc_satisfies H QRun
  · exact zhSortSrc_satisfies H QRun
  · exact zhMemoSrc_satisfies H QRun
  · exact zhStepSrc_satisfies H QRun
  · exact zhEqPartsSrc_satisfies H QRun
  · exact zhEnvEntrySrc_satisfies H QRun
  · exact zhEnvSortSrc_satisfies H QRun
  · exact zhFoldBusSrc_satisfies H QRun

/-- An accepting entry of the scoped book supplies the root contract, including
the recursive table checks, before any statement or collision assumptions enter. -/
theorem ZkHolRootContract.of_run {H : Sponge64} {QRun : Block64 → Prop} {mem : Heap} {rec : SRec}
    (hsem : BookSem zkHolSemBook mem (ScopedSemSponge H QRun) rec)
    (hentry : rec.region = 0#64) (hcarry : rec.carry = []) (hok : rec.status = 0#64) :
    ZkHolRootContract H QRun mem rec.arg0 rec.arg1 rec.ret := by
  have h := prove_sembook_sound zkHolSemBook 0 zkHolSemBook_anchors_ok
    (ScopedSemSponge H QRun) (zkHolContracts H QRun)
    (zkHolSemBook_all_regions_satisfy H QRun) mem rec hsem hentry hok
  rw [hcarry] at h
  exact h

/-- Trace-Scoped Whole-Book Soundness of `zkHolSemBook`:
Any execution `BookSem zkHolSemBook mem (SemSponge H) rec` of the emitted 12-region
`PanZk.ZkLean.SemVmBook.zkHolSemBook` at entry region `0#64` (`zhRootSrc`) with `rec.carry = []`,
`rec.status = 0#64`, and closed mode `nPorts = 0#64` yields an explicit finite list
`traceBlocks : List Block64` of genuine `.hash` queries executed during the run
(`TraceQueriedSponge zkHolSemBook mem H b rec`) such that either:
1. `CollisionAmong H Q` holds on `Q b := b ∈ traceBlocks ∨ b ∈ holStatementBlocks ...`
   (a concrete `TurboShake12` collision among blocks actually queried by the trace or hashed by the statement),
2. `HolEmptyLeafPreimageAmong H (· ∈ traceBlocks)` holds (the trace actually queried a `domHolLeaf`
   block hashing to `0^256`), OR
3. `extractHolDag` yields an accepted `PanZk.ZkHol.Dag` (`checkDag D = true`, `exports D tHyps tConcl = true`),
   authenticates `(goalHyps, goalConcl)`, and establishes `PanZk.HolMeta.Deriv theoryAxioms goalHyps goalConcl`
   while settling `holClosedSettledRoot` at `readHash4 mem rec.ret`. -/
theorem zkHolSemBook_regions_sound
    (H : Sponge64) (mem : Heap) (rec : SRec)
    (hsem : BookSem zkHolSemBook mem (SemSponge H) rec)
    (hentry : rec.region = 0#64)
    (hcarry : rec.carry = [])
    (hok : rec.status = 0#64)
    (tb : Tables) (hTbWf : HolTablesWf tb)
    (tablesDigest : Digest48)
    (thDepth : Nat) (hthDepth : thDepth < 30)
    (thTree : MerkleTree H thDepth)
    (theoryAxioms : List (List Term × Term))
    (hTree : HolTheoryTreeCommits H tb thTree theoryAxioms)
    (goalHyps : List Term) (goalConcl : Term)
    (hClosed : (mem ((readHash4 mem (rec.arg0 + 2#64)).2.2.2 + 10#64)).1 = 0#64)
    (hThRoot :
      let (tr0, tr1, tr2, tr3) := readHash4 mem rec.arg0
      let (tr4, tr5, _, _) := readHash4 mem (rec.arg0 + 2#64)
      ({ lo := (tr0, tr1, tr2, tr3), w4 := tr4, w5 := tr5 } : Digest48) =
        holTheoryRootHash48 H tb tablesDigest thDepth thTree.root)
    (hGoalHash :
      let (gh0, gh1, gh2, gh3) := readHash4 mem (rec.arg0 + 4#64)
      let (gh4, gh5, _, _) := readHash4 mem (rec.arg0 + 6#64)
      holSequentHash48? H tb goalHyps goalConcl =
        some { lo := (gh0, gh1, gh2, gh3), w4 := gh4, w5 := gh5 }) :
    ∃ traceBlocks : List Block64,
      (∀ b ∈ traceBlocks, TraceQueriedSponge zkHolSemBook mem H b rec) ∧
      (CollisionAmong H (fun b => b ∈ traceBlocks ∨
          b ∈ holStatementBlocks H tb tablesDigest thTree theoryAxioms goalHyps goalConcl) ∨
       HolEmptyLeafPreimageAmong H (· ∈ traceBlocks) ∨
       (let bundlePtr := (readHash4 mem (rec.arg0 + 2#64)).2.2.2
        let nNames := (mem (bundlePtr + 12#64)).1
        let nStrs := (mem (bundlePtr + 12#64)).2
        let tbExt := extendHolTables tb nNames.toNat nStrs.toNat
        let D := extractHolDag mem bundlePtr tbExt
        ∃ tHyps tConcl : Nat,
          checkDag D = true ∧
          exports D tHyps tConcl = true ∧
          decL D.w.ar tb tHyps = goalHyps ∧
          decTm D.w.ar tb tConcl = goalConcl ∧
          Deriv theoryAxioms goalHyps goalConcl ∧
          readHash4 mem rec.ret =
            holClosedSettledRoot H
              (holTheoryRootHash48 H tb tablesDigest thDepth thTree.root)
              thDepth
              { lo := readHash4 mem (rec.arg0 + 4#64)
                w4 := (readHash4 mem (rec.arg0 + 6#64)).1
                w5 := (readHash4 mem (rec.arg0 + 6#64)).2.1 }
              rec.arg1)) := by
  obtain ⟨traceBlocks, hQueried, hScopedSem⟩ := bookSem_extract_spongeQueries hsem
  have hContract := ZkHolRootContract.of_run hScopedSem hentry hcarry hok
  exact ⟨traceBlocks, hQueried,
    zkHolRootContract_implies_deriv H (· ∈ traceBlocks) mem rec.arg0 rec.arg1 rec.ret hContract
      tb hTbWf tablesDigest thDepth hthDepth thTree theoryAxioms hTree
      goalHyps goalConcl hClosed hThRoot hGoalHash⟩

/-- `zkHolSemBook_regions_sound` for a theory whose tree the receiver builds (`buildHolTheoryTree`) from the axiom list and
the name tables. -/
theorem zkHolSemBook_built_theory_sound
    (H : Sponge64) (mem : Heap) (rec : SRec)
    (hsem : BookSem zkHolSemBook mem (SemSponge H) rec)
    (hentry : rec.region = 0#64)
    (hcarry : rec.carry = [])
    (hok : rec.status = 0#64)
    (tb : Tables) (hTbWf : HolTablesWf tb)
    (tablesDigest : Digest48)
    (thDepth : Nat) (hthDepth : thDepth < 30)
    (thTree : MerkleTree H thDepth)
    (theoryAxioms : List (List Term × Term))
    (hBuilt : buildHolTheoryTree H tb thDepth theoryAxioms = some thTree)
    (goalHyps : List Term) (goalConcl : Term)
    (hClosed : (mem ((readHash4 mem (rec.arg0 + 2#64)).2.2.2 + 10#64)).1 = 0#64)
    (hThRoot :
      let (tr0, tr1, tr2, tr3) := readHash4 mem rec.arg0
      let (tr4, tr5, _, _) := readHash4 mem (rec.arg0 + 2#64)
      ({ lo := (tr0, tr1, tr2, tr3), w4 := tr4, w5 := tr5 } : Digest48) =
        holTheoryRootHash48 H tb tablesDigest thDepth thTree.root)
    (hGoalHash :
      let (gh0, gh1, gh2, gh3) := readHash4 mem (rec.arg0 + 4#64)
      let (gh4, gh5, _, _) := readHash4 mem (rec.arg0 + 6#64)
      holSequentHash48? H tb goalHyps goalConcl =
        some { lo := (gh0, gh1, gh2, gh3), w4 := gh4, w5 := gh5 }) :
    ∃ traceBlocks : List Block64,
      (∀ b ∈ traceBlocks, TraceQueriedSponge zkHolSemBook mem H b rec) ∧
      (CollisionAmong H (fun b => b ∈ traceBlocks ∨
          b ∈ holStatementBlocks H tb tablesDigest thTree theoryAxioms goalHyps goalConcl) ∨
       HolEmptyLeafPreimageAmong H (· ∈ traceBlocks) ∨
       (let bundlePtr := (readHash4 mem (rec.arg0 + 2#64)).2.2.2
        let nNames := (mem (bundlePtr + 12#64)).1
        let nStrs := (mem (bundlePtr + 12#64)).2
        let tbExt := extendHolTables tb nNames.toNat nStrs.toNat
        let D := extractHolDag mem bundlePtr tbExt
        ∃ tHyps tConcl : Nat,
          checkDag D = true ∧
          exports D tHyps tConcl = true ∧
          decL D.w.ar tb tHyps = goalHyps ∧
          decTm D.w.ar tb tConcl = goalConcl ∧
          Deriv theoryAxioms goalHyps goalConcl ∧
          readHash4 mem rec.ret =
            holClosedSettledRoot H
              (holTheoryRootHash48 H tb tablesDigest thDepth thTree.root)
              thDepth
              { lo := readHash4 mem (rec.arg0 + 4#64)
                w4 := (readHash4 mem (rec.arg0 + 6#64)).1
                w5 := (readHash4 mem (rec.arg0 + 6#64)).2.1 }
              rec.arg1)) :=
  zkHolSemBook_regions_sound H mem rec hsem hentry hcarry hok tb hTbWf tablesDigest thDepth hthDepth thTree theoryAxioms
    (buildHolTheoryTree_commits hBuilt) goalHyps goalConcl hClosed hThRoot hGoalHash

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zkHolRootContract_implies_deriv
  PanZk.ZkLean.SemVmBookSound.zkHolSemBook_all_regions_satisfy
  PanZk.ZkLean.SemVmBookSound.zkHolSemBook_regions_sound
  PanZk.ZkLean.SemVmBookSound.zkHolSemBook_built_theory_sound
