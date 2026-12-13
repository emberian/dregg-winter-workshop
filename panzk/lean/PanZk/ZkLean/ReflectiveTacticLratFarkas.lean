import PanZk.ZkLean.ReflectiveTacticRegions

/-!
# `PanZk.ZkLean.ReflectiveTacticLratFarkas`: `lratRupBook_sound` (`R_1..R_4`) & `farkasLiaBook_sound` (`R_5..R_6`)
-/

namespace PanZk.ZkLean.ReflectiveTacticBooks

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false

/-! ### 4.3 `R_lrat_rup` + `R_rup_assign` Soundness (`lratRupBook_sound`) + Negative Tooth -/

/-- Arena cons-list predicate for a finite clause `c` starting at `ptr`. -/
inductive ClauseAt (heap : BitVec 64 → BitVec 64 × BitVec 64) : BitVec 64 → Clause → Prop where
  | nil : ClauseAt heap 0#64 []
  | cons {ptr : BitVec 64} {tl : Clause} (hne : ptr ≠ 0#64)
      (htl : ClauseAt heap (heap ptr).2 tl) :
      ClauseAt heap ptr ((heap ptr).1.toNat :: tl)

theorem clauseAt_det {heap : BitVec 64 → BitVec 64 × BitVec 64} {ptr : BitVec 64} {c₁ c₂ : Clause}
    (h₁ : ClauseAt heap ptr c₁) (h₂ : ClauseAt heap ptr c₂) : c₁ = c₂ := by
  induction h₁ generalizing c₂ with
  | nil => cases h₂ with | nil => rfl | cons hne _ => exact absurd rfl hne
  | cons _ _ ih => cases h₂ with | nil => exact absurd rfl ‹_› | cons _ htl2 => rw [ih htl2]

/-- Original CNF encoded at `tacticPtr` in `heap`. -/
def LratCnfAt (heap : BitVec 64 → BitVec 64 × BitVec 64) (tacticPtr : BitVec 64) (cnf : CNF) : Prop :=
  let stmtBase := (heap tacticPtr).1
  let mnWord := (heap (tacticPtr + 1#64)).1
  let otWord := (heap (tacticPtr + 1#64)).2
  let mOrig := (extractField64 0 32 mnWord).toNat
  let origLitCount := extractField64 0 32 otWord
  let clauseTbl := stmtBase + origLitCount
  cnf.length = mOrig ∧
  ∀ cid < mOrig, ClauseAt heap (heap (clauseTbl + BitVec.ofNat 64 cid)).1 (cnf.getD cid [])

set_option maxHeartbeats 400000 in
/-- **Soundness of `R_3: rup_clause_scan` (`rupClauseScan_sound`):** -/
theorem rupClauseScan_sound {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {r : SRec}
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 3#64) (hst : r.status = 0#64) :
    ∃ c : Clause, ClauseAt heap r.arg0 c ∧
      let scanMode := extractField64 0 32 (r.carry.getD 0 0#64)
      let curRowIdx := extractField64 32 32 (r.carry.getD 0 0#64)
      let stepId := extractField64 0 32 (r.carry.getD 1 0#64)
      let foundFlag := extractField64 32 32 (r.carry.getD 1 0#64)
      let assignTbl := extractField64 32 32 (r.carry.getD 2 0#64)
      (foundFlag = 1#64 ∨ r.arg1.toNat ∈ c) ∧
      (scanMode = 1#64 → ∀ ℓ ∈ c, ℓ ≠ r.arg1.toNat →
        ∃ wIdx : Nat, 1 ≤ wIdx ∧ wIdx < curRowIdx.toNat ∧
          let wm := RupAssignMeta.unpack (heap (assignTbl + BitVec.ofNat 64 (2 * (wIdx - 1)))).1
          wm.stepId = stepId ∧ wm.varId.toNat = ℓ / 2 ∧ wm.sign.toNat = 1 - ℓ % 2) := by
  induction hbook with
  | mk r0 calls hruns hsub ih =>
    obtain ⟨src, hsrc, hreg', hcl, rs, _, _, hst', hcalls, hrep⟩ := hruns
    have heqSrc : src = rupClauseScanSrc := (src_of_regionId hsrc).2.2.2.1 (hreg'.trans hreg)
    subst heqSrc
    let Pcall : SRec → Prop := fun c =>
      c.region = 3#64 → c.status = 0#64 →
      ∃ cl : Clause, ClauseAt heap c.arg0 cl ∧
        let scanMode := extractField64 0 32 (c.carry.getD 0 0#64)
        let curRowIdx := extractField64 32 32 (c.carry.getD 0 0#64)
        let stepId := extractField64 0 32 (c.carry.getD 1 0#64)
        let foundFlag := extractField64 32 32 (c.carry.getD 1 0#64)
        let assignTbl := extractField64 32 32 (c.carry.getD 2 0#64)
        (foundFlag = 1#64 ∨ c.arg1.toNat ∈ cl) ∧
        (scanMode = 1#64 → ∀ ℓ ∈ cl, ℓ ≠ c.arg1.toNat →
          ∃ wIdx : Nat, 1 ≤ wIdx ∧ wIdx < curRowIdx.toNat ∧
            let wm := RupAssignMeta.unpack (heap (assignTbl + BitVec.ofNat 64 (2 * (wIdx - 1)))).1
            wm.stepId = stepId ∧ wm.varId.toNat = ℓ / 2 ∧ wm.sign.toNat = 1 - ℓ % 2)
    have hlogOk : LogOk heap Pcall (evalSrc rupClauseScanSrc r0.arg0 r0.arg1 r0.fuelIn r0.carry rs).log :=
      logOk_of_book hrep (fun c hc => ih c (hcalls ▸ hc))
    have hGoal := evalSrc_wpLogC 3 "rup_clause_scan" 1 3 rupClauseScanProg heap Pcall
      r0.arg0 r0.arg1 r0.fuelIn r0.carry hcl rs
      (fun _ =>
        ∃ cl : Clause, ClauseAt heap r0.arg0 cl ∧
          let scanMode := extractField64 0 32 (r0.carry.getD 0 0#64)
          let curRowIdx := extractField64 32 32 (r0.carry.getD 0 0#64)
          let stepId := extractField64 0 32 (r0.carry.getD 1 0#64)
          let foundFlag := extractField64 32 32 (r0.carry.getD 1 0#64)
          let assignTbl := extractField64 32 32 (r0.carry.getD 2 0#64)
          (foundFlag = 1#64 ∨ r0.arg1.toNat ∈ cl) ∧
          (scanMode = 1#64 → ∀ ℓ ∈ cl, ℓ ≠ r0.arg1.toNat →
            ∃ wIdx : Nat, 1 ≤ wIdx ∧ wIdx < curRowIdx.toNat ∧
              let wm := RupAssignMeta.unpack (heap (assignTbl + BitVec.ofNat 64 (2 * (wIdx - 1)))).1
              wm.stepId = stepId ∧ wm.varId.toNat = ℓ / 2 ∧ wm.sign.toNat = 1 - ℓ % 2))
      (fun V _ hV0 hV1 hVc => ?_) (hst'.trans hst) hlogOk
    · exact hGoal
    · dsimp only [rupClauseScanProg, RupAssignMeta.unpackW]
      sem_vcgen_log
      have hc0 := hVc 0 (by decide)
      have hc1 := hVc 1 (by decide)
      have hc2 := hVc 2 (by decide)
      sem_elim_wires
      by_cases hnil : r0.arg0 = 0#64
      · refine ⟨[], hnil ▸ ClauseAt.nil, Or.inl ?_, fun _ _ hm => nomatch hm⟩
        simp_all
      · -- Unpack recursive call from `Pcall`
        let nextWit : BitVec 64 :=
          if extractField64 0 32 (r0.carry.getD 0 0#64) = 1#64 then
            (heap (extractField64 0 32 (r0.carry.getD 2 0#64))).2
          else 0#64
        have hc2lo32 : nextWit.toNat < 2 ^ 32 := by
          by_cases hu : extractField64 0 32 (r0.carry.getD 0 0#64) = 1#64 <;> simp_all [nextWit]
        have hrec_call : ∃ fIn fOut,
            Pcall ⟨3#64, (heap r0.arg0).2, r0.arg1, fIn, 1#64, fOut, 0#64,
              [r0.carry.getD 0 0#64,
               extractField64 0 32 (r0.carry.getD 1 0#64) |||
                 ((if (heap r0.arg0).1 = r0.arg1 then 1#64 else extractField64 32 32 (r0.carry.getD 1 0#64)) <<< 32),
               nextWit ||| (extractField64 32 32 (r0.carry.getD 2 0#64) <<< 32)]⟩ := by
          by_cases hu : extractField64 0 32 (r0.carry.getD 0 0#64) = 1#64 <;> simp_all [nextWit]
        obtain ⟨_, _, hP⟩ := hrec_call
        obtain ⟨tl, htlAt, htlFound, htlUnit⟩ := hP rfl rfl
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at htlFound htlUnit
        have hcAt : ClauseAt heap r0.arg0 ((heap r0.arg0).1.toNat :: tl) :=
          ClauseAt.cons hnil htlAt
        refine ⟨(heap r0.arg0).1.toNat :: tl, hcAt, ?_, ?_⟩
        · have hfl : extractField64 32 32 (extractField64 0 32 (r0.carry.getD 1 0#64) |||
              ((if (heap r0.arg0).1 = r0.arg1 then 1#64 else extractField64 32 32 (r0.carry.getD 1 0#64)) <<< 32)) =
              (if (heap r0.arg0).1 = r0.arg1 then 1#64 else extractField64 32 32 (r0.carry.getD 1 0#64)) := by
            apply bv64_pack32_hi (extractField64_lt 0 32 _ (by decide))
            split
            · decide
            · exact extractField64_lt 32 32 _ (by decide)
          simp only [List.getD_eq_getElem?_getD] at hfl
          rw [hfl] at htlFound
          rcases htlFound with hf | htlM
          · by_cases hm : (heap r0.arg0).1 = r0.arg1
            · exact Or.inr (hm ▸ List.mem_cons_self)
            · simp [hm] at hf; exact Or.inl hf
          · exact Or.inr (List.mem_cons_of_mem _ htlM)
        · intro hsm ℓ hℓ hne
          rcases List.mem_cons.mp hℓ with rfl | htlM
          · have hlit_ne : (heap r0.arg0).1 ≠ r0.arg1 := fun heq => hne (congrArg BitVec.toNat heq)
            have hlu := bv64_lit_unpack (heap r0.arg0).1
            -- `wIdx` bounds and `RupAssignMeta` checks from `sem_vcgen_log`
            let wIdx : BitVec 64 := (heap (extractField64 0 32 (r0.carry.getD 2 0#64))).1
            have hwAll : 0 < wIdx.toNat ∧
                wIdx.toNat < (extractField64 32 32 (r0.carry.getD 0 0#64)).toNat ∧
                (RupAssignMeta.unpack (heap (extractField64 32 32 (r0.carry.getD 2 0#64) + ((wIdx - 1#64) <<< 1))).1).stepId =
                  extractField64 0 32 (r0.carry.getD 1 0#64) ∧
                (RupAssignMeta.unpack (heap (extractField64 32 32 (r0.carry.getD 2 0#64) + ((wIdx - 1#64) <<< 1))).1).varId =
                  (heap r0.arg0).1 >>> 1 ∧
                (RupAssignMeta.unpack (heap (extractField64 32 32 (r0.carry.getD 2 0#64) + ((wIdx - 1#64) <<< 1))).1).sign =
                  ((heap r0.arg0).1 &&& 1#64) ^^^ 1#64 := by
              simp_all [wIdx, RupAssignMeta.unpack]
            obtain ⟨hwpos, hwlt, hstId, hvar, hsign⟩ := hwAll
            have hoff := bv64_sub1_shl1 hwpos (Nat.lt_trans hwlt (extractField64_lt 32 32 _ (by decide)))
            refine ⟨wIdx.toNat, by omega, hwlt, ?_⟩
            rw [← hoff]
            exact ⟨hstId, by rw [hvar, hlu.1], by rw [hsign, hlu.2.1]⟩
          · have hstepEq : extractField64 0 32 (extractField64 0 32 (r0.carry.getD 1 0#64) |||
                ((if (heap r0.arg0).1 = r0.arg1 then 1#64 else extractField64 32 32 (r0.carry.getD 1 0#64)) <<< 32)) =
                extractField64 0 32 (r0.carry.getD 1 0#64) :=
              bv64_pack32_lo (extractField64_lt 0 32 _ (by decide))
            have hassEq : extractField64 32 32 (nextWit ||| (extractField64 32 32 (r0.carry.getD 2 0#64) <<< 32)) =
                extractField64 32 32 (r0.carry.getD 2 0#64) :=
              bv64_pack32_hi hc2lo32 (extractField64_lt 32 32 _ (by decide))
            simp only [List.getD_eq_getElem?_getD] at hstepEq hassEq
            rw [hstepEq, hassEq] at htlUnit
            exact htlUnit hsm ℓ htlM hne

/-- Per-entry causal soundness invariant of `R_2: rup_assign` entry `k ∈ [1, totalRows]`. -/
def RupEntryValid (heap : BitVec 64 → BitVec 64 × BitVec 64) (tacticPtr : BitVec 64)
    (k : Nat) : Prop :=
  let stmtBase := (heap tacticPtr).1
  let mnWord := (heap (tacticPtr + 1#64)).1
  let otWord := (heap (tacticPtr + 1#64)).2
  let assignTbl := (heap (tacticPtr + 2#64)).1
  let mOrig := (extractField64 0 32 mnWord).toNat
  let nSteps := (extractField64 32 32 mnWord).toNat
  let origLitCount := extractField64 0 32 otWord
  let clauseTbl := stmtBase + origLitCount
  let entryPtr := assignTbl + BitVec.ofNat 64 (2 * (k - 1))
  let rm := RupAssignMeta.unpack (heap entryPtr).1
  let hintCid := (heap entryPtr).2
  1 ≤ rm.stepId.toNat ∧ rm.stepId.toNat ≤ nSteps ∧
  ((∃ tgtC : Clause,
      ClauseAt heap (heap (clauseTbl + BitVec.ofNat 64 (mOrig + rm.stepId.toNat - 1))).1 tgtC ∧
      ((2 * rm.varId.toNat + rm.sign.toNat) ^^^ 1) ∈ tgtC) ∨
   (hintCid.toNat < mOrig + rm.stepId.toNat - 1 ∧
    ∃ hintC : Clause,
      ClauseAt heap (heap (clauseTbl + hintCid)).1 hintC ∧
      (2 * rm.varId.toNat + rm.sign.toNat) ∈ hintC ∧
      ∀ ℓ ∈ hintC, ℓ ≠ 2 * rm.varId.toNat + rm.sign.toNat →
        ∃ wIdx : Nat, 1 ≤ wIdx ∧ wIdx < k ∧
          let wm := RupAssignMeta.unpack (heap (assignTbl + BitVec.ofNat 64 (2 * (wIdx - 1)))).1
          wm.stepId = rm.stepId ∧ wm.varId.toNat = ℓ / 2 ∧ wm.sign.toNat = 1 - ℓ % 2) ∨
   (∃ pIdx : Nat, 1 ≤ pIdx ∧ pIdx < k ∧
      let pm := RupAssignMeta.unpack (heap (assignTbl + BitVec.ofNat 64 (2 * (pIdx - 1)))).1
      pm.stepId = rm.stepId ∧ pm.varId = rm.varId ∧ pm.sign = rm.sign))

set_option maxHeartbeats 800000 in
/-- Any single `BookSem` activation of `R_2: rup_assign` at `rowIdx ≥ 1` with `status = 0#64`
binds `(arg0, arg1)` directly to `assignTbl[rowIdx]` and enforces `rowIdx ≤ totalRows`. -/
theorem rupAssign_single_binds {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {r : SRec}
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 2#64) (hst : r.status = 0#64) :
    let rowIdx := extractField64 0 32 (r.carry.getD 0 0#64)
    let totalRows := extractField64 32 32 (r.carry.getD 0 0#64)
    let tacticPtr := r.carry.getD 1 0#64
    let assignTbl := (heap (tacticPtr + 2#64)).1
    rowIdx.toNat ≤ totalRows.toNat ∧
    (0 < rowIdx.toNat →
      let rm := RupAssignMeta.unpack (heap (assignTbl + BitVec.ofNat 64 (2 * (rowIdx.toNat - 1)))).1
      r.arg0 = (rm.stepId ||| (rm.varId <<< 32)) ∧ r.arg1 = rm.sign) := by
  cases hbook with
  | mk _ calls hruns hsub =>
    obtain ⟨src, hsrc, hreg', hcl, rs, _, _, hst', hcalls, hrep⟩ := hruns
    have heqSrc : src = rupAssignSrc := (src_of_regionId hsrc).2.2.1 (hreg'.trans hreg)
    subst heqSrc
    have hlogOk : LogOk heap (fun _ => True) (evalSrc rupAssignSrc r.arg0 r.arg1 r.fuelIn r.carry rs).log :=
      logOk_of_book hrep (fun _ _ => trivial)
    refine evalSrc_wpLogC 2 "rup_assign" 1 2 rupAssignProg heap (fun _ => True)
      r.arg0 r.arg1 r.fuelIn r.carry hcl rs
      (fun _ =>
        let rowIdx := extractField64 0 32 (r.carry.getD 0 0#64)
        let totalRows := extractField64 32 32 (r.carry.getD 0 0#64)
        let tacticPtr := r.carry.getD 1 0#64
        let assignTbl := (heap (tacticPtr + 2#64)).1
        rowIdx.toNat ≤ totalRows.toNat ∧
        (0 < rowIdx.toNat →
          let rm := RupAssignMeta.unpack (heap (assignTbl + BitVec.ofNat 64 (2 * (rowIdx.toNat - 1)))).1
          r.arg0 = (rm.stepId ||| (rm.varId <<< 32)) ∧ r.arg1 = rm.sign))
      (fun V _ hV0 hV1 hVc => ?_) (hst'.trans hst) hlogOk
    dsimp only [rupAssignProg, RupAssignMeta.unpackW]
    sem_vcgen_log
    have hc0 := hVc 0 (by decide)
    have hc1 := hVc 1 (by decide)
    sem_elim_wires
    refine ⟨by simp_all, fun hpos => ?_⟩
    have hne : extractField64 0 32 (r.carry.getD 0 0#64) ≠ 0#64 := fun hz => by
      have : (extractField64 0 32 (r.carry.getD 0 0#64)).toNat = 0 := by rw [hz]; rfl
      omega
    have hoff := bv64_sub1_shl1 hpos (extractField64_lt 0 32 _ (by decide))
    simp_all [RupAssignMeta.unpack]

set_option maxHeartbeats 1600000 in
/-- **Chain Soundness of `R_2: rup_assign` (`rupAssign_chain_sound`):**
Every row `k` from `max 1 rowIdx` through `totalRows` satisfies `RupEntryValid heap tacticPtr k`. -/
theorem rupAssign_chain_sound {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {r : SRec}
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 2#64) (hst : r.status = 0#64) :
    let rowIdx := (extractField64 0 32 (r.carry.getD 0 0#64)).toNat
    let totalRows := (extractField64 32 32 (r.carry.getD 0 0#64)).toNat
    let tacticPtr := r.carry.getD 1 0#64
    ∀ k, 1 ≤ k → rowIdx ≤ k → k ≤ totalRows → RupEntryValid heap tacticPtr k := by
  induction hbook with
  | mk r0 calls hruns hsub ih =>
    obtain ⟨src, hsrc, hreg', hcl, rs, _, _, hst', hcalls, hrep⟩ := hruns
    have heqSrc : src = rupAssignSrc := (src_of_regionId hsrc).2.2.1 (hreg'.trans hreg)
    subst heqSrc
    let Pcall : SRec → Prop := fun c =>
      BookSem reflectiveTacticsSemBook heap sponge c ∧
      (c.region = 2#64 → c.status = 0#64 →
        ∀ k, 1 ≤ k → (extractField64 0 32 (c.carry.getD 0 0#64)).toNat ≤ k →
          k ≤ (extractField64 32 32 (c.carry.getD 0 0#64)).toNat →
          RupEntryValid heap (c.carry.getD 1 0#64) k)
    dsimp only
    intro k hk1 hkGe hkLe
    have hlogOk : LogOk heap Pcall (evalSrc rupAssignSrc r0.arg0 r0.arg1 r0.fuelIn r0.carry rs).log :=
      logOk_of_book hrep (fun c hc => ⟨hsub c (hcalls ▸ hc), ih c (hcalls ▸ hc)⟩)
    refine evalSrc_wpLogC 2 "rup_assign" 1 2 rupAssignProg heap Pcall
      r0.arg0 r0.arg1 r0.fuelIn r0.carry hcl rs
      (fun _ => RupEntryValid heap (r0.carry.getD 1 0#64) k)
      (fun V _ hV0 hV1 hVc => ?_) (hst'.trans hst) hlogOk
    dsimp only [rupAssignProg, RupAssignMeta.unpackW]
    sem_vcgen_log
    have hc0 := hVc 0 (by decide)
    have hc1 := hVc 1 (by decide)
    sem_elim_wires
    by_cases heqK : k = (extractField64 0 32 (r0.carry.getD 0 0#64)).toNat
    · subst heqK
      have hne0 : extractField64 0 32 (r0.carry.getD 0 0#64) ≠ 0#64 := fun hz => by
        have : (extractField64 0 32 (r0.carry.getD 0 0#64)).toNat = 0 := by rw [hz]; rfl
        omega
      have hoff := bv64_sub1_shl1 hk1 (extractField64_lt 0 32 _ (by decide))
      simp only [hne0, hoff] at *
      sem_elim_wires
      let tacticPtr := r0.carry.getD 1 0#64
      let assignTbl := (heap (tacticPtr + 2#64)).1
      let entryPtr := assignTbl + BitVec.ofNat 64 (2 * ((extractField64 0 32 (r0.carry.getD 0 0#64)).toNat - 1))
      let rm := RupAssignMeta.unpack (heap entryPtr).1
      have hstepPos : 1 ≤ rm.stepId.toNat := by
        have h0lt : 0 < rm.stepId.toNat := by dsimp only [rm, entryPtr, assignTbl, tacticPtr, RupAssignMeta.unpack]; assumption
        omega
      have hstepLe : rm.stepId.toNat ≤ (extractField64 32 32 (heap (tacticPtr + 1#64)).1).toNat := by
        dsimp only [rm, entryPtr, assignTbl, tacticPtr, RupAssignMeta.unpack]; assumption
      have htag : (rm.justKind = 0#64 ∨ rm.justKind = 1#64) ∨ rm.justKind = 2#64 := by
        dsimp only [rm, entryPtr, assignTbl, tacticPtr, RupAssignMeta.unpack]; assumption
      have hlitVal : ((rm.varId <<< 1) ||| rm.sign).toNat = 2 * rm.varId.toNat + rm.sign.toNat :=
        bv64_lit_pack_val rm.varId rm.sign (extractField64_lt 24 24 _ (by decide)) (extractField64_lt 48 1 _ (by decide))
      have hactEq : extractField64 0 32 (heap (tacticPtr + 1#64)).1 + (rm.stepId - 1#64) =
          BitVec.ofNat 64 ((extractField64 0 32 (heap (tacticPtr + 1#64)).1).toNat + rm.stepId.toNat - 1) := by
        apply BitVec.eq_of_toNat_eq
        have hm := extractField64_lt 0 32 (heap (tacticPtr + 1#64)).1 (by decide)
        have hs : rm.stepId.toNat < 2 ^ 24 := extractField64_lt 0 24 (heap entryPtr).1 (by decide)
        rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        have hsub : (2 ^ 64 - 1 + rm.stepId.toNat) % 2 ^ 64 = rm.stepId.toNat - 1 := by omega
        rw [hsub, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      refine ⟨hstepPos, hstepLe, ?_⟩
      rcases htag with (hj0 | hj1) | hj2
      · left
        dsimp only [rm, entryPtr, assignTbl, tacticPtr, RupAssignMeta.unpack] at hj0
        simp only [hj0] at *
        sem_elim_wires
        have hcall0 : ∃ fIn fOut, Pcall ⟨3#64, (heap ((heap tacticPtr).1 + extractField64 0 32 (heap (tacticPtr + 1#64)).2 +
            (extractField64 0 32 (heap (tacticPtr + 1#64)).1 + (rm.stepId - 1#64)))).1,
            ((rm.varId <<< 1) ||| rm.sign) ^^^ 1#64, fIn, 1#64, fOut, 0#64, [0#64, 0#64, 0#64]⟩ := by
          dsimp only [rm, entryPtr, assignTbl, tacticPtr, RupAssignMeta.unpack]
          assumption
        obtain ⟨_, _, hB, _⟩ := hcall0
        obtain ⟨tgtC, hAt, hFnd, _⟩ := rupClauseScan_sound hB rfl rfl
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hFnd
        have hnot1 : extractField64 32 32 0#64 ≠ 1#64 := by decide
        have hmem : (((rm.varId <<< 1) ||| rm.sign) ^^^ 1#64).toNat ∈ tgtC := by
          rcases hFnd with h1 | hm
          · exact absurd h1 hnot1
          · exact hm
        rw [(bv64_lit_unpack _).2.2, hlitVal] at hmem
        rw [hactEq] at hAt
        exact ⟨tgtC, hAt, hmem⟩
      · right; left
        dsimp only [rm, entryPtr, assignTbl, tacticPtr, RupAssignMeta.unpack] at hj1
        simp only [hj1] at *
        sem_elim_wires
        have hltHint : (heap entryPtr).2.toNat < (extractField64 0 32 (heap (tacticPtr + 1#64)).1 + (rm.stepId - 1#64)).toNat := by
          dsimp only [rm, entryPtr, assignTbl, tacticPtr, RupAssignMeta.unpack]; assumption
        have hcall1 : ∃ fIn fOut, Pcall ⟨3#64,
            (heap ((heap tacticPtr).1 + extractField64 0 32 (heap (tacticPtr + 1#64)).2 + (heap entryPtr).2)).1,
            (rm.varId <<< 1) ||| rm.sign, fIn, 1#64, fOut, 0#64,
            [1#64 ||| (extractField64 0 32 (r0.carry.getD 0 0#64) <<< 32),
             rm.stepId ||| (0#64 <<< 32),
             (heap (entryPtr + 1#64)).1 ||| (assignTbl <<< 32)]⟩ := by
          dsimp only [rm, entryPtr, assignTbl, tacticPtr, RupAssignMeta.unpack]; assumption
        have hwit32 : (heap (entryPtr + 1#64)).1.toNat < 2 ^ 32 ∧ assignTbl.toNat < 2 ^ 32 := by
          dsimp only [rm, entryPtr, assignTbl, tacticPtr, RupAssignMeta.unpack]; assumption
        obtain ⟨hwit32, hass32⟩ := hwit32
        rw [hactEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
          have hm := extractField64_lt 0 32 (heap (tacticPtr + 1#64)).1 (by decide)
          have hs : rm.stepId.toNat < 2 ^ 24 := extractField64_lt 0 24 (heap entryPtr).1 (by decide); omega)] at hltHint
        obtain ⟨_, _, hB, _⟩ := hcall1
        obtain ⟨hintC, hAt, hFnd, hUnit⟩ := rupClauseScan_sound hB rfl rfl
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hFnd hUnit
        have hsm1 : extractField64 0 32 (1#64 ||| (extractField64 0 32 (r0.carry.getD 0 0#64) <<< 32)) = 1#64 :=
          bv64_pack32_lo (by decide)
        have hcr : extractField64 32 32 (1#64 ||| (extractField64 0 32 (r0.carry.getD 0 0#64) <<< 32)) =
            extractField64 0 32 (r0.carry.getD 0 0#64) :=
          bv64_pack32_hi (by decide) (extractField64_lt 0 32 _ (by decide))
        have hst1 : extractField64 0 32 (rm.stepId ||| (0#64 <<< 32)) = rm.stepId :=
          bv64_pack32_lo (Nat.lt_trans (extractField64_lt 0 24 _ (by decide)) (by decide))
        have hff0 : extractField64 32 32 (rm.stepId ||| (0#64 <<< 32)) = 0#64 :=
          bv64_pack32_hi (Nat.lt_trans (extractField64_lt 0 24 _ (by decide)) (by decide)) (by decide)
        have hatbl : extractField64 32 32 ((heap (entryPtr + 1#64)).1 ||| (assignTbl <<< 32)) = assignTbl :=
          bv64_pack32_hi hwit32 hass32
        refine ⟨hltHint, hintC, hAt, ?_, ?_⟩
        · rw [hff0] at hFnd
          rcases hFnd with h01 | hm
          · exact absurd h01 (by decide)
          · rwa [hlitVal] at hm
        · simp only [List.getD_eq_getElem?_getD] at hsm1 hcr
          rw [hsm1, hcr, hst1, hatbl, hlitVal] at hUnit
          exact hUnit rfl
      · right; right
        dsimp only [rm, entryPtr, assignTbl, tacticPtr, RupAssignMeta.unpack] at hj2
        simp only [hj2] at *
        sem_elim_wires
        have hposP : 0 < (heap entryPtr).2.toNat := by
          dsimp only [rm, entryPtr, assignTbl, tacticPtr, RupAssignMeta.unpack]; assumption
        have hltP : (heap entryPtr).2.toNat < (extractField64 0 32 (r0.carry.getD 0 0#64)).toNat := by
          dsimp only [rm, entryPtr, assignTbl, tacticPtr, RupAssignMeta.unpack]; assumption
        have hoffP := bv64_sub1_shl1 hposP (Nat.lt_trans hltP (extractField64_lt 0 32 _ (by decide)))
        refine ⟨(heap entryPtr).2.toNat, by omega, hltP, ?_, ?_, ?_⟩ <;>
          (dsimp only [rm, entryPtr, assignTbl, tacticPtr, RupAssignMeta.unpack]; rw [← hoffP]; assumption)
    · -- `k > rowIdx`: recurse on `SP.callNext` to `rowIdx + 1`!
      have hltRow : (extractField64 0 32 (r0.carry.getD 0 0#64)).toNat < (extractField64 32 32 (r0.carry.getD 0 0#64)).toNat := by omega
      have hadd : (extractField64 0 32 (r0.carry.getD 0 0#64) + 1#64).toNat =
          (extractField64 0 32 (r0.carry.getD 0 0#64)).toNat + 1 := by
        have hlt32 := extractField64_lt 0 32 (r0.carry.getD 0 0#64) (by decide)
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]
      have haddLt : (extractField64 0 32 (r0.carry.getD 0 0#64) + 1#64).toNat < 2 ^ 32 := by
        rw [hadd]; exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hltRow) (extractField64_lt 32 32 _ (by decide))
      have hnextIdx : (extractField64 0 32 ((extractField64 0 32 (r0.carry.getD 0 0#64) + 1#64) |||
          (extractField64 32 32 (r0.carry.getD 0 0#64) <<< 32))).toNat =
          (extractField64 0 32 (r0.carry.getD 0 0#64)).toNat + 1 := by
        rw [bv64_pack32_lo haddLt, hadd]
      have htotEq : (extractField64 32 32 ((extractField64 0 32 (r0.carry.getD 0 0#64) + 1#64) |||
          (extractField64 32 32 (r0.carry.getD 0 0#64) <<< 32))).toNat =
          (extractField64 32 32 (r0.carry.getD 0 0#64)).toNat := by
        rw [bv64_pack32_hi haddLt (extractField64_lt 32 32 _ (by decide))]
      have hnextCall : ∃ a0' a1' fIn fOut,
          Pcall ⟨2#64, a0', a1', fIn, 1#64, fOut, 0#64,
            [(extractField64 0 32 (r0.carry.getD 0 0#64) + 1#64) |||
              (extractField64 32 32 (r0.carry.getD 0 0#64) <<< 32), r0.carry.getD 1 0#64]⟩ := by
        simp only [hltRow] at *
        sem_elim_wires
        apply Exists.intro; apply Exists.intro; assumption
      obtain ⟨_, _, _, _, _, hihNext⟩ := hnextCall
      have hihRes := hihNext rfl rfl
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hihRes
      simp only [List.getD_eq_getElem?_getD] at hnextIdx htotEq hkGe hkLe heqK
      exact hihRes k hk1 (by rw [hnextIdx]; omega) (by rw [htotEq]; exact hkLe)

/-- Strong induction over `RupEntryValid`: for any step `t`, if `α` satisfies every active clause
`cid < mOrig + t - 1` and falsifies the step-`t` derived clause `mOrig + t - 1`, then EVERY
entry `k ∈ [1, totalRows]` stamped with `stepId = t` holds under `α`! -/
theorem rupEntries_model_sound (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (tacticPtr : BitVec 64) (totalRows : Nat)
    (hvalid : ∀ k, 1 ≤ k → k ≤ totalRows → RupEntryValid heap tacticPtr k)
    (α : Nat → Bool) (t : Nat)
    (hdb : ∀ cid < (extractField64 0 32 (heap (tacticPtr + 1#64)).1).toNat + t - 1,
      ∀ cl : Clause, ClauseAt heap (heap ((heap tacticPtr).1 + extractField64 0 32 (heap (tacticPtr + 1#64)).2 + BitVec.ofNat 64 cid)).1 cl →
        evalClause α cl = true)
    (hfalsTgt : ∀ tgtC : Clause,
      ClauseAt heap (heap ((heap tacticPtr).1 + extractField64 0 32 (heap (tacticPtr + 1#64)).2 +
        BitVec.ofNat 64 ((extractField64 0 32 (heap (tacticPtr + 1#64)).1).toNat + t - 1))).1 tgtC →
        evalClause α tgtC = false) :
    ∀ k, 1 ≤ k → k ≤ totalRows →
      let assignTbl := (heap (tacticPtr + 2#64)).1
      let rm := RupAssignMeta.unpack (heap (assignTbl + BitVec.ofNat 64 (2 * (k - 1)))).1
      rm.stepId.toNat = t → evalLit α (2 * rm.varId.toNat + rm.sign.toNat) = true := by
  have hstrong : ∀ (B k : Nat), k < B → 1 ≤ k → k ≤ totalRows →
      (RupAssignMeta.unpack (heap ((heap (tacticPtr + 2#64)).1 + BitVec.ofNat 64 (2 * (k - 1)))).1).stepId.toNat = t →
      evalLit α (2 * (RupAssignMeta.unpack (heap ((heap (tacticPtr + 2#64)).1 + BitVec.ofNat 64 (2 * (k - 1)))).1).varId.toNat +
        (RupAssignMeta.unpack (heap ((heap (tacticPtr + 2#64)).1 + BitVec.ofNat 64 (2 * (k - 1)))).1).sign.toNat) = true := by
    intro B
    induction B with
    | zero => intro _ hlt; omega
    | succ b ih =>
      intro k hltB hk1 hkLe hstT
      obtain ⟨_, _, hcase⟩ := hvalid k hk1 hkLe
      let assignTbl := (heap (tacticPtr + 2#64)).1
      let entryPtr := assignTbl + BitVec.ofNat 64 (2 * (k - 1))
      let rm := RupAssignMeta.unpack (heap entryPtr).1
      rcases hcase with hAssume | hUnit | hCopy
      · obtain ⟨tgtC, hAt, hMem⟩ := hAssume
        rw [hstT] at hAt
        have hf := (evalClause_false_iff α tgtC).mp (hfalsTgt tgtC hAt) _ hMem
        have hneg := evalLit_neg α (2 * rm.varId.toNat + rm.sign.toNat)
        rw [hf] at hneg
        cases h : evalLit α (2 * rm.varId.toNat + rm.sign.toNat)
        · rw [h] at hneg; simp at hneg
        · rfl
      · obtain ⟨hcidLt, hintC, hAt, hMem, hOther⟩ := hUnit
        rw [hstT] at hcidLt
        have hcidEq : (heap entryPtr).2 = BitVec.ofNat 64 (heap entryPtr).2.toNat :=
          BitVec.eq_of_toNat_eq (by simp)
        rw [hcidEq] at hAt
        have hsatHint := hdb (heap entryPtr).2.toNat hcidLt hintC hAt
        apply unit_prop_sound α hintC (2 * rm.varId.toNat + rm.sign.toNat) hsatHint
        intro ℓ hℓ hne
        obtain ⟨wIdx, hw1, hwLt, hwStep, hwVar, hwSign⟩ := hOther ℓ hℓ hne
        have hwT : (RupAssignMeta.unpack (heap (assignTbl + BitVec.ofNat 64 (2 * (wIdx - 1)))).1).stepId.toNat = t := by
          rw [hwStep]; exact hstT
        have hwSat := ih wIdx (by omega) hw1 (by omega) hwT
        have hℓneg : 2 * (ℓ / 2) + (1 - ℓ % 2) = ℓ ^^^ 1 := by
          have hlt := evalLit_neg α ℓ
          have hdiv : (ℓ ^^^ 1) / 2 = ℓ / 2 := by
            have : (ℓ ^^^ 1) >>> 1 = ℓ >>> 1 := by
              apply Nat.eq_of_testBit_eq; intro i
              simp only [Nat.testBit_shiftRight, Nat.testBit_xor]
              have h0 : Nat.testBit 1 (1 + i) = false := by
                rw [Nat.testBit_eq_decide_div_mod_eq]
                have : 1 / 2 ^ (1 + i) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
                simp [this]
              rw [h0, Bool.xor_false]
            simpa [Nat.shiftRight_eq_div_pow] using this
          have hmod : (ℓ ^^^ 1) % 2 = 1 - ℓ % 2 := by
            have htb : (ℓ ^^^ 1).testBit 0 = !(ℓ.testBit 0) := by rw [Nat.testBit_xor]; rfl
            simp only [Nat.testBit_zero] at htb
            have hm : ℓ % 2 = 0 ∨ ℓ % 2 = 1 := by omega
            have hm' : (ℓ ^^^ 1) % 2 = 0 ∨ (ℓ ^^^ 1) % 2 = 1 := by omega
            rcases hm with h | h <;> rcases hm' with h' | h'
            · rw [h, h'] at htb; simp at htb
            · omega
            · omega
            · rw [h, h'] at htb; simp at htb
          omega
        rw [hwVar, hwSign, hℓneg] at hwSat
        exact hwSat
      · obtain ⟨pIdx, hp1, hpLt, hpStep, hpVar, hpSign⟩ := hCopy
        have hpT : (RupAssignMeta.unpack (heap (assignTbl + BitVec.ofNat 64 (2 * (pIdx - 1)))).1).stepId.toNat = t := by
          rw [hpStep]; exact hstT
        have hpSat := ih pIdx (by omega) hp1 (by omega) hpT
        rwa [hpVar, hpSign] at hpSat
  intro k hk1 hkLe
  dsimp only
  intro hstT
  exact hstrong (k + 1) k (Nat.lt_succ_self k) hk1 hkLe hstT

/-- Every literal `ℓ ∈ cl` is falsified by some entry `k ∈ [1, totalRows]` of `assignTbl` stamped `step`. -/
def ClauseFalsifiedByTable (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (tacticPtr : BitVec 64) (totalRows step : Nat) (cl : Clause) : Prop :=
  let assignTbl := (heap (tacticPtr + 2#64)).1
  ∀ ℓ ∈ cl, ∃ k : Nat, 1 ≤ k ∧ k ≤ totalRows ∧
    let rm := RupAssignMeta.unpack (heap (assignTbl + BitVec.ofNat 64 (2 * (k - 1)))).1
    rm.stepId.toNat = step ∧ rm.varId.toNat = ℓ / 2 ∧ rm.sign.toNat = 1 - ℓ % 2

set_option maxHeartbeats 1600000 in
/-- **Bottom-Up Extraction Theorem for `R_4: lrat_rup` (`lratRup_chain_extract`):**
Every `SP.look (.shift 1)` call in `R_4` binds a falsified literal to `R_2: rup_assign` (`assignTbl`),
yielding:
1. If `curStep ≤ nSteps`, `curLitPtr` decodes to a clause suffix falsified in generation `curStep`;
2. Every later step `s ∈ [curStep + 1, nSteps]` has an active conflict clause `cid < mOrig + s - 1`
   completely falsified in generation `s`;
3. The final derived clause `mOrig + nSteps - 1` is empty (`0#64`). -/
theorem lratRup_chain_extract {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {r : SRec}
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 4#64) (hst : r.status = 0#64) :
    let totalRows := (extractField64 32 32 r.arg0).toNat
    let curStep := (extractField64 0 32 (r.carry.getD 0 0#64)).toNat
    let curLitPtr := extractField64 32 32 (r.carry.getD 0 0#64)
    let mOrig := (extractField64 0 32 (r.carry.getD 1 0#64)).toNat
    let nSteps := (extractField64 32 32 (r.carry.getD 1 0#64)).toNat
    let clauseTbl := extractField64 0 32 (r.carry.getD 2 0#64)
    1 ≤ nSteps →
    (curStep ≤ nSteps →
      ∃ suf : Clause, ClauseAt heap curLitPtr suf ∧
        ClauseFalsifiedByTable heap r.arg1 totalRows curStep suf) ∧
    (∀ s, curStep < s → s ≤ nSteps →
      ∃ cid < mOrig + s - 1, ∃ cl : Clause,
        ClauseAt heap (heap (clauseTbl + BitVec.ofNat 64 cid)).1 cl ∧
        ClauseFalsifiedByTable heap r.arg1 totalRows s cl) ∧
    (heap (clauseTbl + BitVec.ofNat 64 (mOrig + nSteps - 1))).1 = 0#64 := by
  induction hbook with
  | mk r0 calls hruns hsub ih =>
    obtain ⟨src, hsrc, hreg', hcl, rs, _, _, hst', hcalls, hrep⟩ := hruns
    have heqSrc : src = lratRupSrc := (src_of_regionId hsrc).2.2.2.2.1 (hreg'.trans hreg)
    subst heqSrc
    let Pcall : SRec → Prop := fun c =>
      BookSem reflectiveTacticsSemBook heap sponge c ∧
      (c.region = 4#64 → c.status = 0#64 → 1 ≤ (extractField64 32 32 (c.carry.getD 1 0#64)).toNat →
        ((extractField64 0 32 (c.carry.getD 0 0#64)).toNat ≤ (extractField64 32 32 (c.carry.getD 1 0#64)).toNat →
          ∃ suf : Clause, ClauseAt heap (extractField64 32 32 (c.carry.getD 0 0#64)) suf ∧
            ClauseFalsifiedByTable heap c.arg1 (extractField64 32 32 c.arg0).toNat
              (extractField64 0 32 (c.carry.getD 0 0#64)).toNat suf) ∧
        (∀ s, (extractField64 0 32 (c.carry.getD 0 0#64)).toNat < s →
              s ≤ (extractField64 32 32 (c.carry.getD 1 0#64)).toNat →
          ∃ cid < (extractField64 0 32 (c.carry.getD 1 0#64)).toNat + s - 1, ∃ cl : Clause,
            ClauseAt heap (heap (extractField64 0 32 (c.carry.getD 2 0#64) + BitVec.ofNat 64 cid)).1 cl ∧
            ClauseFalsifiedByTable heap c.arg1 (extractField64 32 32 c.arg0).toNat s cl) ∧
        (heap (extractField64 0 32 (c.carry.getD 2 0#64) +
          BitVec.ofNat 64 ((extractField64 0 32 (c.carry.getD 1 0#64)).toNat +
            (extractField64 32 32 (c.carry.getD 1 0#64)).toNat - 1))).1 = 0#64)
    dsimp only
    intro hnPos
    have hlogOk : LogOk heap Pcall (evalSrc lratRupSrc r0.arg0 r0.arg1 r0.fuelIn r0.carry rs).log :=
      logOk_of_book hrep (fun c hc => ⟨hsub c (hcalls ▸ hc), ih c (hcalls ▸ hc)⟩)
    refine evalSrc_wpLogC 4 "lrat_rup" 1 3 lratRupProg heap Pcall
      r0.arg0 r0.arg1 r0.fuelIn r0.carry hcl rs
      (fun _ =>
        ((extractField64 0 32 (r0.carry.getD 0 0#64)).toNat ≤ (extractField64 32 32 (r0.carry.getD 1 0#64)).toNat →
          ∃ suf : Clause, ClauseAt heap (extractField64 32 32 (r0.carry.getD 0 0#64)) suf ∧
            ClauseFalsifiedByTable heap r0.arg1 (extractField64 32 32 r0.arg0).toNat
              (extractField64 0 32 (r0.carry.getD 0 0#64)).toNat suf) ∧
        (∀ s, (extractField64 0 32 (r0.carry.getD 0 0#64)).toNat < s →
              s ≤ (extractField64 32 32 (r0.carry.getD 1 0#64)).toNat →
          ∃ cid < (extractField64 0 32 (r0.carry.getD 1 0#64)).toNat + s - 1, ∃ cl : Clause,
            ClauseAt heap (heap (extractField64 0 32 (r0.carry.getD 2 0#64) + BitVec.ofNat 64 cid)).1 cl ∧
            ClauseFalsifiedByTable heap r0.arg1 (extractField64 32 32 r0.arg0).toNat s cl) ∧
        (heap (extractField64 0 32 (r0.carry.getD 2 0#64) +
          BitVec.ofNat 64 ((extractField64 0 32 (r0.carry.getD 1 0#64)).toNat +
            (extractField64 32 32 (r0.carry.getD 1 0#64)).toNat - 1))).1 = 0#64)
      (fun V _ hV0 hV1 hVc => ?_) (hst'.trans hst) hlogOk
    dsimp only [lratRupProg]
    sem_vcgen_log
    have hc0 := hVc 0 (by decide); have hc1 := hVc 1 (by decide); have hc2 := hVc 2 (by decide)
    sem_elim_wires
    let u := extractField64 0 32 r0.arg0
    let totalRows := extractField64 32 32 r0.arg0
    let curStep := extractField64 0 32 (r0.carry.getD 0 0#64)
    let curLitPtr := extractField64 32 32 (r0.carry.getD 0 0#64)
    let mOrig := extractField64 0 32 (r0.carry.getD 1 0#64)
    let nSteps := extractField64 32 32 (r0.carry.getD 1 0#64)
    let clauseTbl := extractField64 0 32 (r0.carry.getD 2 0#64)
    let conflictTbl := extractField64 32 32 (r0.carry.getD 2 0#64)
    have hu32 : u.toNat < 2 ^ 32 := extractField64_lt 0 32 r0.arg0 (by decide)
    have htot32 : totalRows.toNat < 2 ^ 32 := extractField64_lt 32 32 r0.arg0 (by decide)
    have hcs32 : curStep.toNat < 2 ^ 32 := extractField64_lt 0 32 (r0.carry.getD 0 0#64) (by decide)
    have hm32 : mOrig.toNat < 2 ^ 32 := extractField64_lt 0 32 (r0.carry.getD 1 0#64) (by decide)
    have hn32 : nSteps.toNat < 2 ^ 32 := extractField64_lt 32 32 (r0.carry.getD 1 0#64) (by decide)
    have hnPos' : 1 ≤ nSteps.toNat := hnPos
    have huLt : u.toNat < totalRows.toNat := by dsimp only [u, totalRows]; assumption
    have hu1N : (u + 1#64).toNat = u.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    have hu1Lt32 : (u + 1#64).toNat < 2 ^ 32 := by omega
    have hfinalCidEq : mOrig + (nSteps - 1#64) = BitVec.ofNat 64 (mOrig.toNat + nSteps.toNat - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hsub : (2 ^ 64 - 1 + nSteps.toNat) % 2 ^ 64 = nSteps.toNat - 1 := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    -- Uniform tail extractor: from the continuation `(ns, nl)` we ALWAYS get the post-step bundle!
    have hTail : ∀ (ns nl : BitVec 64),
        (u.toNat + 1 < totalRows.toNat →
          ∃ fIn fOut, Pcall ⟨4#64, (u + 1#64) ||| (totalRows <<< 32), r0.arg1, fIn, 1#64, fOut, 0#64,
            [ns ||| (nl <<< 32), r0.carry.getD 1 0#64, r0.carry.getD 2 0#64]⟩ ∧
          ns.toNat < 2 ^ 32 ∧ nl.toNat < 2 ^ 32) →
        (¬ u.toNat + 1 < totalRows.toNat →
          ns = nSteps + 1#64 ∧
          (heap (clauseTbl + (mOrig + (nSteps - 1#64)))).1 = 0#64) →
        (ns.toNat ≤ nSteps.toNat →
          ∃ suf : Clause, ClauseAt heap nl suf ∧
            ClauseFalsifiedByTable heap r0.arg1 totalRows.toNat ns.toNat suf) ∧
        (∀ s, ns.toNat < s → s ≤ nSteps.toNat →
          ∃ cid < mOrig.toNat + s - 1, ∃ cl : Clause,
            ClauseAt heap (heap (clauseTbl + BitVec.ofNat 64 cid)).1 cl ∧
            ClauseFalsifiedByTable heap r0.arg1 totalRows.toNat s cl) ∧
        (heap (clauseTbl + BitVec.ofNat 64 (mOrig.toNat + nSteps.toNat - 1))).1 = 0#64 := by
      intro ns nl hRec hEnd
      by_cases hmore : u.toNat + 1 < totalRows.toNat
      · obtain ⟨_, _, ⟨_, hih⟩, hns32, hnl32⟩ := hRec hmore
        have htotEq : extractField64 32 32 ((u + 1#64) ||| (totalRows <<< 32)) = totalRows :=
          bv64_pack32_hi hu1Lt32 htot32
        have hnsEq : extractField64 0 32 (ns ||| (nl <<< 32)) = ns := bv64_pack32_lo hns32
        have hnlEq : extractField64 32 32 (ns ||| (nl <<< 32)) = nl := bv64_pack32_hi hns32 hnl32
        have hres := hih rfl rfl hnPos
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hres
        simpa [htotEq, hnsEq, hnlEq, List.getD_eq_getElem?_getD, nSteps, mOrig, clauseTbl] using hres
      · obtain ⟨hnsDone, hfinal0⟩ := hEnd hmore
        have hnsN : ns.toNat = nSteps.toNat + 1 := by
          rw [hnsDone, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega)]
        rw [hfinalCidEq] at hfinal0
        exact ⟨fun hle => by omega, fun s hs1 hs2 => by omega, hfinal0⟩
    -- Dispatch on `planMode ∈ {0, 1, 2}`!
    let planMode := (heap ((heap (r0.arg1 + 3#64)).1 + u)).1
    have hpm : (planMode = 0#64 ∨ planMode = 1#64) ∨ planMode = 2#64 := by
      dsimp only [planMode, u]; assumption
    rcases hpm with (hp0 | hp1) | hp2
    · -- `planMode = 0` (`WAIT_DERIVE`): `(ns, nl) = (curStep, curLitPtr)` unchanged!
      dsimp only [planMode, u] at hp0
      simp only [hp0, show (0#64 : BitVec 64) ≠ 1#64 by decide, show (0#64 : BitVec 64) ≠ 2#64 by decide] at *
      sem_elim_wires
      exact hTail curStep curLitPtr
        (fun hmore => by
          have hmore' : (u + 1#64).toNat < totalRows.toNat := by rw [hu1N]; exact hmore
          dsimp only [u, totalRows] at hmore'
          simp only [hmore'] at *
          sem_elim_wires
          have hcall : ∃ fIn fOut, Pcall ⟨4#64, (u + 1#64) ||| (totalRows <<< 32), r0.arg1, fIn, 1#64, fOut, 0#64,
              [curStep ||| (curLitPtr <<< 32), r0.carry.getD 1 0#64, r0.carry.getD 2 0#64]⟩ := by
            dsimp only [u, totalRows, curStep, curLitPtr]; assumption
          obtain ⟨fIn, fOut, hP⟩ := hcall
          exact ⟨fIn, fOut, hP, hcs32, extractField64_lt 32 32 _ (by decide)⟩)
        (fun hno => by
          have hno' : ¬ (u + 1#64).toNat < totalRows.toNat := by rw [hu1N]; exact hno
          dsimp only [u, totalRows] at hno'
          simp only [hno'] at *
          sem_elim_wires
          exact ⟨by dsimp only [curStep, nSteps]; assumption,
            by dsimp only [clauseTbl, mOrig, nSteps]; assumption⟩)
    · -- `planMode = 1` (`CHECK_LIT`): pop `lit`, verify falsified via **`SP.look` into `R_2: rup_assign`**!
      dsimp only [planMode, u] at hp1
      simp only [hp1, show (1#64 : BitVec 64) ≠ 0#64 by decide, show (1#64 : BitVec 64) ≠ 2#64 by decide] at *
      sem_elim_wires
      have hneLit : curLitPtr ≠ 0#64 := by dsimp only [curLitPtr]; assumption
      have hcurLe : curStep.toNat ≤ nSteps.toNat := by dsimp only [curStep, nSteps]; assumption
      have hcurPos : 1 ≤ curStep.toNat := by
        have h0lt : 0 < curStep.toNat := by dsimp only [curStep]; assumption
        omega
      let lit := (heap curLitPtr).1
      let tailPtr := (heap curLitPtr).2
      have hlu := bv64_lit_unpack lit
      -- Extract the `SP.look (.shift 1)` record of `R_2: rup_assign` from `Pcall`!
      have hlookRec : ∃ fIn fOut,
          Pcall ⟨2#64, curStep ||| ((lit >>> 1) <<< 32), (lit &&& 1#64) ^^^ 1#64, fIn, 1#64, fOut, 0#64,
            [(u + 1#64) ||| (totalRows <<< 32), r0.arg1]⟩ := by
        dsimp only [u, totalRows, curStep, curLitPtr, lit]
        apply Exists.intro; apply Exists.intro; assumption
      obtain ⟨_, _, hLookBook, _⟩ := hlookRec
      obtain ⟨_, hbind⟩ := rupAssign_single_binds hLookBook rfl rfl
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hbind
      have hrowIdxEq : extractField64 0 32 ((u + 1#64) ||| (totalRows <<< 32)) = u + 1#64 :=
        bv64_pack32_lo hu1Lt32
      have hrowPos : 0 < (extractField64 0 32 ((u + 1#64) ||| (totalRows <<< 32))).toNat := by
        rw [hrowIdxEq, hu1N]; omega
      obtain ⟨hkeyEq, hsignEq⟩ := hbind hrowPos
      rw [hrowIdxEq, hu1N] at hkeyEq hsignEq
      have hlitVar32 : (lit >>> 1).toNat < 2 ^ 32 := by
        have hboth : curStep.toNat < 2 ^ 32 ∧ (lit >>> 1).toNat < 2 ^ 32 := by
          dsimp only [curStep, curLitPtr, lit]; assumption
        exact hboth.2
      obtain ⟨hstepMatch, hvarMatch⟩ := bv64_pack32_inj
        hcs32 hlitVar32
        (Nat.lt_trans (extractField64_lt 0 24 _ (by decide)) (by decide))
        (Nat.lt_trans (extractField64_lt 24 24 _ (by decide)) (by decide)) hkeyEq
      have hlitFals : ∃ k : Nat, 1 ≤ k ∧ k ≤ totalRows.toNat ∧
          let rm := RupAssignMeta.unpack (heap ((heap (r0.arg1 + 2#64)).1 + BitVec.ofNat 64 (2 * (k - 1)))).1
          rm.stepId.toNat = curStep.toNat ∧ rm.varId.toNat = lit.toNat / 2 ∧ rm.sign.toNat = 1 - lit.toNat % 2 := by
        refine ⟨u.toNat + 1, by omega, by omega, ?_, ?_, ?_⟩
        · exact congrArg BitVec.toNat hstepMatch.symm
        · rw [← hlu.1]; exact congrArg BitVec.toNat hvarMatch.symm
        · rw [← hlu.2.1]; exact congrArg BitVec.toNat hsignEq.symm
      clear hLookBook hbind hrowIdxEq hrowPos hkeyEq hsignEq hstepMatch hvarMatch hlitVar32 hlu
      by_cases htail0 : tailPtr = 0#64
      · -- Finished current conflict clause (`tailPtr = 0`): advance `curStep` to `curStep + 1`!
        have htail0Save : (heap curLitPtr).2 = 0#64 := htail0
        dsimp only [tailPtr, curLitPtr] at htail0
        simp only [htail0] at *
        sem_elim_wires
        have hstep1N : (curStep + 1#64).toNat = curStep.toNat + 1 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
        let nextCid := (heap (conflictTbl + curStep)).1
        let loadedLit := if curStep.toNat + 1 ≤ nSteps.toNat then (heap (clauseTbl + nextCid)).1 else 0#64
        have hT := hTail (curStep + 1#64) loadedLit
          (fun hmore => by
            have hmore' : (u + 1#64).toNat < totalRows.toNat := by rw [hu1N]; exact hmore
            dsimp only [u, totalRows] at hmore'
            by_cases hms : curStep.toNat + 1 ≤ nSteps.toNat
            · have hms' : (curStep + 1#64).toNat ≤ nSteps.toNat := by rw [hstep1N]; exact hms
              dsimp only [curStep, nSteps] at hms'
              simp only [hmore', hms'] at *
              sem_elim_wires
              have hbounds : (curStep + 1#64).toNat < 2 ^ 32 ∧ loadedLit.toNat < 2 ^ 32 := by
                simp only [loadedLit, hms, ↓reduceIte]; dsimp only [curStep, clauseTbl, nextCid, conflictTbl]; assumption
              have hcall : ∃ fIn fOut, Pcall ⟨4#64, (u + 1#64) ||| (totalRows <<< 32), r0.arg1, fIn, 1#64, fOut, 0#64,
                  [(curStep + 1#64) ||| (loadedLit <<< 32), r0.carry.getD 1 0#64, r0.carry.getD 2 0#64]⟩ := by
                simp only [loadedLit, hms, ↓reduceIte]; dsimp only [u, totalRows, curStep, clauseTbl, nextCid, conflictTbl]; assumption
              obtain ⟨fIn, fOut, hP⟩ := hcall
              exact ⟨fIn, fOut, hP, hbounds.1, hbounds.2⟩
            · have hms' : ¬ (curStep + 1#64).toNat ≤ nSteps.toNat := by rw [hstep1N]; exact hms
              dsimp only [curStep, nSteps] at hms'
              simp only [hmore', hms'] at *
              sem_elim_wires
              have hbounds : (curStep + 1#64).toNat < 2 ^ 32 ∧ loadedLit.toNat < 2 ^ 32 := by
                simp only [loadedLit, hms, ↓reduceIte]; dsimp only [curStep]; assumption
              have hcall : ∃ fIn fOut, Pcall ⟨4#64, (u + 1#64) ||| (totalRows <<< 32), r0.arg1, fIn, 1#64, fOut, 0#64,
                  [(curStep + 1#64) ||| (loadedLit <<< 32), r0.carry.getD 1 0#64, r0.carry.getD 2 0#64]⟩ := by
                simp only [loadedLit, hms, ↓reduceIte]; dsimp only [u, totalRows, curStep]; assumption
              obtain ⟨fIn, fOut, hP⟩ := hcall
              exact ⟨fIn, fOut, hP, hbounds.1, hbounds.2⟩)
          (fun hno => by
            have hno' : ¬ (u + 1#64).toNat < totalRows.toNat := by rw [hu1N]; exact hno
            dsimp only [u, totalRows] at hno'
            simp only [hno'] at *
            sem_elim_wires
            exact ⟨by dsimp only [curStep, nSteps]; assumption,
              by dsimp only [clauseTbl, mOrig, nSteps]; assumption⟩)
        refine ⟨fun _ => ⟨[lit.toNat], ClauseAt.cons hneLit (by rw [htail0Save]; exact ClauseAt.nil), fun ℓ hℓ => ?_⟩, ?_, hT.2.2⟩
        · simp only [List.mem_singleton] at hℓ; subst hℓ; exact hlitFals
        · intro s hsGt hsLe
          by_cases hsEq : s = curStep.toNat + 1
          · subst hsEq
            have hcidLt : nextCid.toNat < mOrig.toNat + curStep.toNat := by
              have hms' : (curStep + 1#64).toNat ≤ nSteps.toNat := by rw [hstep1N]; exact hsLe
              dsimp only [curStep, nSteps] at hms'
              simp only [hms'] at *
              sem_elim_wires
              have hlt' : nextCid.toNat < (mOrig + curStep).toNat := by
                dsimp only [nextCid, conflictTbl, curStep, mOrig]; assumption
              rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)] at hlt'; exact hlt'
            obtain ⟨suf, hAt, hFals⟩ := hT.1 (by rw [hstep1N]; exact hsLe)
            have hsLe' : curStep.toNat + 1 ≤ nSteps.toNat := hsLe
            simp only [loadedLit, hsLe', ↓reduceIte] at hAt
            rw [hstep1N] at hFals
            have hcidBv : BitVec.ofNat 64 nextCid.toNat = nextCid := BitVec.eq_of_toNat_eq (by simp)
            dsimp only [mOrig, curStep, clauseTbl] at hcidLt hAt hFals ⊢
            refine ⟨nextCid.toNat, by omega, suf, by rwa [hcidBv], hFals⟩
          · exact hT.2.1 s (by rw [hstep1N]; dsimp only [curStep] at hsGt hsEq ⊢; omega) hsLe
      · -- More literals remain in current conflict clause (`tailPtr ≠ 0`): stay on `curStep`!
        dsimp only [tailPtr, curLitPtr] at htail0
        simp only [htail0] at *
        sem_elim_wires
        have hT := hTail curStep tailPtr
          (fun hmore => by
            have hmore' : (u + 1#64).toNat < totalRows.toNat := by rw [hu1N]; exact hmore
            dsimp only [u, totalRows] at hmore'
            simp only [hmore'] at *
            sem_elim_wires
            have hbounds : curStep.toNat < 2 ^ 32 ∧ tailPtr.toNat < 2 ^ 32 := by
              dsimp only [curStep, tailPtr, curLitPtr]; assumption
            have hcall : ∃ fIn fOut, Pcall ⟨4#64, (u + 1#64) ||| (totalRows <<< 32), r0.arg1, fIn, 1#64, fOut, 0#64,
                [curStep ||| (tailPtr <<< 32), r0.carry.getD 1 0#64, r0.carry.getD 2 0#64]⟩ := by
              dsimp only [u, totalRows, curStep, tailPtr, curLitPtr]; assumption
            obtain ⟨fIn, fOut, hP⟩ := hcall
            exact ⟨fIn, fOut, hP, hbounds.1, hbounds.2⟩)
          (fun hno => by
            have hno' : ¬ (u + 1#64).toNat < totalRows.toNat := by rw [hu1N]; exact hno
            dsimp only [u, totalRows] at hno'
            simp only [hno'] at *
            sem_elim_wires
            exact ⟨by dsimp only [curStep, nSteps]; assumption,
              by dsimp only [clauseTbl, mOrig, nSteps]; assumption⟩)
        obtain ⟨tlSuf, htlAt, htlFals⟩ := hT.1 hcurLe
        refine ⟨fun _ => ⟨lit.toNat :: tlSuf, ClauseAt.cons hneLit htlAt, fun ℓ hℓ => ?_⟩, hT.2.1, hT.2.2⟩
        rcases List.mem_cons.mp hℓ with rfl | htl
        · exact hlitFals
        · exact htlFals ℓ htl
    · -- `planMode = 2` (`EMPTY_CONFLICT`): `curLitPtr == 0`, advance `curStep` to `curStep + 1`!
      dsimp only [planMode, u] at hp2
      simp only [hp2, show (2#64 : BitVec 64) ≠ 0#64 by decide, show (2#64 : BitVec 64) ≠ 1#64 by decide] at *
      sem_elim_wires
      have hlit0 : curLitPtr = 0#64 := by dsimp only [curLitPtr]; assumption
      have hcurLe : curStep.toNat ≤ nSteps.toNat := by dsimp only [curStep, nSteps]; assumption
      have hstep1N : (curStep + 1#64).toNat = curStep.toNat + 1 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      let nextCid := (heap (conflictTbl + curStep)).1
      let loadedLit := if curStep.toNat + 1 ≤ nSteps.toNat then (heap (clauseTbl + nextCid)).1 else 0#64
      have hT := hTail (curStep + 1#64) loadedLit
        (fun hmore => by
          have hmore' : (u + 1#64).toNat < totalRows.toNat := by rw [hu1N]; exact hmore
          dsimp only [u, totalRows] at hmore'
          by_cases hms : curStep.toNat + 1 ≤ nSteps.toNat
          · have hms' : (curStep + 1#64).toNat ≤ nSteps.toNat := by rw [hstep1N]; exact hms
            dsimp only [curStep, nSteps] at hms'
            simp only [hmore', hms'] at *
            sem_elim_wires
            have hbounds : (curStep + 1#64).toNat < 2 ^ 32 ∧ loadedLit.toNat < 2 ^ 32 := by
              simp only [loadedLit, hms, ↓reduceIte]; dsimp only [curStep, clauseTbl, nextCid, conflictTbl]; assumption
            have hcall : ∃ fIn fOut, Pcall ⟨4#64, (u + 1#64) ||| (totalRows <<< 32), r0.arg1, fIn, 1#64, fOut, 0#64,
                [(curStep + 1#64) ||| (loadedLit <<< 32), r0.carry.getD 1 0#64, r0.carry.getD 2 0#64]⟩ := by
              simp only [loadedLit, hms, ↓reduceIte]; dsimp only [u, totalRows, curStep, clauseTbl, nextCid, conflictTbl]; assumption
            obtain ⟨fIn, fOut, hP⟩ := hcall
            exact ⟨fIn, fOut, hP, hbounds.1, hbounds.2⟩
          · have hms' : ¬ (curStep + 1#64).toNat ≤ nSteps.toNat := by rw [hstep1N]; exact hms
            dsimp only [curStep, nSteps] at hms'
            simp only [hmore', hms'] at *
            sem_elim_wires
            have hbounds : (curStep + 1#64).toNat < 2 ^ 32 ∧ loadedLit.toNat < 2 ^ 32 := by
              simp only [loadedLit, hms, ↓reduceIte]; dsimp only [curStep]; assumption
            have hcall : ∃ fIn fOut, Pcall ⟨4#64, (u + 1#64) ||| (totalRows <<< 32), r0.arg1, fIn, 1#64, fOut, 0#64,
                [(curStep + 1#64) ||| (loadedLit <<< 32), r0.carry.getD 1 0#64, r0.carry.getD 2 0#64]⟩ := by
              simp only [loadedLit, hms, ↓reduceIte]; dsimp only [u, totalRows, curStep]; assumption
            obtain ⟨fIn, fOut, hP⟩ := hcall
            exact ⟨fIn, fOut, hP, hbounds.1, hbounds.2⟩)
        (fun hno => by
          have hno' : ¬ (u + 1#64).toNat < totalRows.toNat := by rw [hu1N]; exact hno
          dsimp only [u, totalRows] at hno'
          simp only [hno'] at *
          sem_elim_wires
          exact ⟨by dsimp only [curStep, nSteps]; assumption,
            by dsimp only [clauseTbl, mOrig, nSteps]; assumption⟩)
      refine ⟨fun _ => ⟨[], by dsimp only [curLitPtr] at hlit0; rw [hlit0]; exact ClauseAt.nil, fun _ h => nomatch h⟩, ?_, hT.2.2⟩
      intro s hsGt hsLe
      by_cases hsEq : s = curStep.toNat + 1
      · subst hsEq
        have hcidLt : nextCid.toNat < mOrig.toNat + curStep.toNat := by
          have hms' : (curStep + 1#64).toNat ≤ nSteps.toNat := by rw [hstep1N]; exact hsLe
          dsimp only [curStep, nSteps] at hms'
          simp only [hms'] at *
          sem_elim_wires
          have hlt' : nextCid.toNat < (mOrig + curStep).toNat := by
            dsimp only [nextCid, conflictTbl, curStep, mOrig]; assumption
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)] at hlt'; exact hlt'
        obtain ⟨suf, hAt, hFals⟩ := hT.1 (by rw [hstep1N]; exact hsLe)
        have hsLe' : curStep.toNat + 1 ≤ nSteps.toNat := hsLe
        simp only [loadedLit, hsLe', ↓reduceIte] at hAt
        rw [hstep1N] at hFals
        have hcidBv : BitVec.ofNat 64 nextCid.toNat = nextCid := BitVec.eq_of_toNat_eq (by simp)
        dsimp only [mOrig, curStep, clauseTbl] at hcidLt hAt hFals ⊢
        refine ⟨nextCid.toNat, by omega, suf, by rwa [hcidBv], hFals⟩
      · exact hT.2.1 s (by rw [hstep1N]; dsimp only [curStep] at hsGt hsEq ⊢; omega) hsLe

/-- **Master Theorem 1 (`lratRupBook_sound`):**
Any accepted `BookSem` execution of `R_1: lrat_root` (`R_2: rup_assign` + `R_4: lrat_rup` via
keyed `SP.look`, `0` Twist mutable RAM, `0` sponge hashes) proves `CNF.Unsat cnf`! -/
theorem lratRupBook_sound {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {r : SRec} {cnf : CNF}
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 1#64) (hst : r.status = 0#64)
    (hcnf : LratCnfAt heap r.arg0 cnf) :
    CNF.Unsat cnf := by
  cases hbook with
  | mk _ calls hruns hsub =>
    obtain ⟨src, hsrc, hreg', hcl, rs, _, _, hst', hcalls, hrep⟩ := hruns
    have heqSrc : src = lratRootSrc := (src_of_regionId hsrc).2.1 (hreg'.trans hreg)
    subst heqSrc
    let Pcall : SRec → Prop := fun c => BookSem reflectiveTacticsSemBook heap sponge c
    have hlogOk : LogOk heap Pcall (evalSrc lratRootSrc r.arg0 r.arg1 r.fuelIn r.carry rs).log :=
      logOk_of_book hrep (fun c hc => hsub c (hcalls ▸ hc))
    have hRoot := evalSrc_wpLogC 1 "lrat_root" 1 0 lratRootProg heap Pcall
      r.arg0 r.arg1 r.fuelIn r.carry hcl rs
      (fun _ =>
        let stmtBase := (heap r.arg0).1
        let mnWord := (heap (r.arg0 + 1#64)).1
        let otWord := (heap (r.arg0 + 1#64)).2
        let conflictTbl := (heap (r.arg0 + 2#64)).2
        let mOrig := extractField64 0 32 mnWord
        let nSteps := extractField64 32 32 mnWord
        let origLitCount := extractField64 0 32 otWord
        let totalRows := extractField64 32 32 otWord
        let clauseTbl := stmtBase + origLitCount
        let cCid0 := (heap conflictTbl).1
        1 ≤ nSteps.toNat ∧ 1 ≤ totalRows.toNat ∧ cCid0.toNat < mOrig.toNat ∧
        (∀ k, 1 ≤ k → k ≤ totalRows.toNat → RupEntryValid heap r.arg0 k) ∧
        (∃ cl0 : Clause, ClauseAt heap (heap (clauseTbl + cCid0)).1 cl0 ∧
          ClauseFalsifiedByTable heap r.arg0 totalRows.toNat 1 cl0) ∧
        (∀ s, 1 < s → s ≤ nSteps.toNat →
          ∃ cid < mOrig.toNat + s - 1, ∃ cl : Clause,
            ClauseAt heap (heap (clauseTbl + BitVec.ofNat 64 cid)).1 cl ∧
            ClauseFalsifiedByTable heap r.arg0 totalRows.toNat s cl) ∧
        (heap (clauseTbl + BitVec.ofNat 64 (mOrig.toNat + nSteps.toNat - 1))).1 = 0#64)
      (fun V _ hV0 hV1 _ => ?_) (hst'.trans hst) hlogOk
    · -- Pure propositional induction from `hRoot` to `CNF.Unsat cnf`!
      obtain ⟨hnPos, htotPos, hc0Lt, hEntries, ⟨cl0, hcl0At, hcl0Fals⟩, hLater, hFinal0⟩ := hRoot
      intro α
      cases hsat : evalCNF α cnf
      · rfl
      · exfalso
        have hallOrig := (evalCNF_true_iff α cnf).mp hsat
        let stmtBase := (heap r.arg0).1
        let mnWord := (heap (r.arg0 + 1#64)).1
        let otWord := (heap (r.arg0 + 1#64)).2
        let mOrig := (extractField64 0 32 mnWord).toNat
        let nSteps := (extractField64 32 32 mnWord).toNat
        let clauseTbl := stmtBase + extractField64 0 32 otWord
        have hmOrigDef : mOrig = (extractField64 0 32 (heap (r.arg0 + 1#64)).1).toNat := rfl
        have hnStepsDef : nSteps = (extractField64 32 32 (heap (r.arg0 + 1#64)).1).toNat := rfl
        -- Prove by induction on `t ≤ nSteps` that `α` satisfies every clause `cid < mOrig + t`!
        have hDB : ∀ t ≤ nSteps, ∀ cid < mOrig + t, ∀ cl : Clause,
            ClauseAt heap (heap (clauseTbl + BitVec.ofNat 64 cid)).1 cl → evalClause α cl = true := by
          intro t
          induction t with
          | zero =>
            intro _ cid hcid cl hclAt
            have hmem : cnf.getD cid [] ∈ cnf := by
              have hlt : cid < cnf.length := by rw [hcnf.1]; omega
              have heq : cnf.getD cid [] = cnf[cid] := by simp [List.getD_eq_getElem?_getD, hlt]
              rw [heq]; exact List.getElem_mem hlt
            have hAtOrig := hcnf.2 cid (by omega)
            rw [clauseAt_det hclAt hAtOrig]
            exact hallOrig _ hmem
          | succ t ih =>
            intro htLe cid hcid cl hclAt
            by_cases hlt : cid < mOrig + t
            · exact ih (by omega) cid hlt cl hclAt
            · have heqCid : cid = mOrig + t := by omega
              subst heqCid
              cases hev : evalClause α cl
              · exfalso
                have hfalsTgt : ∀ tgtC : Clause,
                    ClauseAt heap (heap (clauseTbl + BitVec.ofNat 64 (mOrig + (t + 1) - 1))).1 tgtC →
                    evalClause α tgtC = false := by
                  intro tgtC htAt
                  have : mOrig + (t + 1) - 1 = mOrig + t := by omega
                  rw [this] at htAt; rw [clauseAt_det htAt hclAt]; exact hev
                have hAssignTrue := rupEntries_model_sound heap r.arg0
                  (extractField64 32 32 otWord).toNat hEntries α (t + 1)
                  (fun c hc cl' hAt' => ih (by omega) c (by rw [hmOrigDef]; omega) cl' hAt') hfalsTgt
                have hStepConflict : ∃ cidC < mOrig + t, ∃ clC : Clause,
                    ClauseAt heap (heap (clauseTbl + BitVec.ofNat 64 cidC)).1 clC ∧
                    ClauseFalsifiedByTable heap r.arg0 (extractField64 32 32 otWord).toNat (t + 1) clC := by
                  by_cases ht0 : t = 0
                  · subst ht0
                    have hc0Bv : BitVec.ofNat 64 (heap (heap (r.arg0 + 2#64)).2).1.toNat =
                        (heap (heap (r.arg0 + 2#64)).2).1 := BitVec.eq_of_toNat_eq (by simp)
                    exact ⟨(heap (heap (r.arg0 + 2#64)).2).1.toNat, hc0Lt, cl0, by rwa [hc0Bv], hcl0Fals⟩
                  · obtain ⟨cidC, hcidLt, clC, hAtC, hFalsC⟩ := hLater (t + 1) (by omega) htLe
                    exact ⟨cidC, by rw [hmOrigDef]; omega, clC, hAtC, hFalsC⟩
                obtain ⟨cidC, hcidLt, clC, hAtC, hFalsC⟩ := hStepConflict
                have hTrueC := ih (by omega) cidC hcidLt clC hAtC
                have hFalseC : evalClause α clC = false := by
                  apply conflict_clause_false
                  intro ℓ hℓ
                  obtain ⟨k, hk1, hkLe, hstK, hvarK, hsignK⟩ := hFalsC ℓ hℓ
                  have hlitK := hAssignTrue k hk1 hkLe hstK
                  have hℓneg : 2 * (ℓ / 2) + (1 - ℓ % 2) = ℓ ^^^ 1 := by
                    have hdiv : (ℓ ^^^ 1) / 2 = ℓ / 2 := by
                      have : (ℓ ^^^ 1) >>> 1 = ℓ >>> 1 := by
                        apply Nat.eq_of_testBit_eq; intro i
                        simp only [Nat.testBit_shiftRight, Nat.testBit_xor]
                        have h0 : Nat.testBit 1 (1 + i) = false := by
                          rw [Nat.testBit_eq_decide_div_mod_eq]
                          have : 1 / 2 ^ (1 + i) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
                          simp [this]
                        rw [h0, Bool.xor_false]
                      simpa [Nat.shiftRight_eq_div_pow] using this
                    have hmod : (ℓ ^^^ 1) % 2 = 1 - ℓ % 2 := by
                      have htb : (ℓ ^^^ 1).testBit 0 = !(ℓ.testBit 0) := by rw [Nat.testBit_xor]; rfl
                      simp only [Nat.testBit_zero] at htb
                      have hm : ℓ % 2 = 0 ∨ ℓ % 2 = 1 := by omega
                      have hm' : (ℓ ^^^ 1) % 2 = 0 ∨ (ℓ ^^^ 1) % 2 = 1 := by omega
                      rcases hm with h | h <;> rcases hm' with h' | h'
                      · rw [h, h'] at htb; simp at htb
                      · omega
                      · omega
                      · rw [h, h'] at htb; simp at htb
                    omega
                  rwa [hvarK, hsignK, hℓneg] at hlitK
                rw [hFalseC] at hTrueC; simp at hTrueC
              · rfl
        have hNilAt : ClauseAt heap (heap (clauseTbl + BitVec.ofNat 64 (mOrig + nSteps - 1))).1 [] := by
          rw [hFinal0]; exact ClauseAt.nil
        have hTrueNil := hDB nSteps (Nat.le_refl _) (mOrig + nSteps - 1) (by rw [hnStepsDef]; omega) [] hNilAt
        simp [evalClause] at hTrueNil
    · -- Discharge `SemWPLog` for `lratRootProg`!
      dsimp only [lratRootProg]
      sem_vcgen_log
      sem_elim_wires
      have hCallR2 : ∃ fIn fOut, Pcall ⟨2#64, 0#64, 0#64, fIn, 1#64, fOut, 0#64,
          [0#64 ||| (extractField64 32 32 (heap (r.arg0 + 1#64)).2 <<< 32), r.arg0]⟩ := by simp_all
      have hCallR4 : ∃ fIn fOut, Pcall ⟨4#64, 0#64 ||| (extractField64 32 32 (heap (r.arg0 + 1#64)).2 <<< 32),
          r.arg0, fIn, 1#64, fOut, 0#64,
          [1#64 ||| ((heap ((heap r.arg0).1 + extractField64 0 32 (heap (r.arg0 + 1#64)).2 +
              (heap (heap (r.arg0 + 2#64)).2).1)).1 <<< 32),
           (heap (r.arg0 + 1#64)).1,
           ((heap r.arg0).1 + extractField64 0 32 (heap (r.arg0 + 1#64)).2) |||
             ((heap (r.arg0 + 2#64)).2 <<< 32)]⟩ := by simp_all
      have hclLit32 : (heap ((heap r.arg0).1 + extractField64 0 32 (heap (r.arg0 + 1#64)).2 +
          (heap (heap (r.arg0 + 2#64)).2).1)).1.toNat < 2 ^ 32 := by simp_all
      have hctbl32 : ((heap r.arg0).1 + extractField64 0 32 (heap (r.arg0 + 1#64)).2).toNat < 2 ^ 32 := by simp_all
      have hconf32 : (heap (r.arg0 + 2#64)).2.toNat < 2 ^ 32 := by simp_all
      obtain ⟨_, _, hB2⟩ := hCallR2
      obtain ⟨_, _, hB4⟩ := hCallR4
      have hR2 := rupAssign_chain_sound hB2 rfl rfl
      have hR4 := lratRup_chain_extract hB4 rfl rfl
      have h0lo : extractField64 0 32 (0#64 ||| (extractField64 32 32 (heap (r.arg0 + 1#64)).2 <<< 32)) = 0#64 :=
        bv64_pack32_lo (by decide)
      have htotHi : extractField64 32 32 (0#64 ||| (extractField64 32 32 (heap (r.arg0 + 1#64)).2 <<< 32)) =
          extractField64 32 32 (heap (r.arg0 + 1#64)).2 :=
        bv64_pack32_hi (by decide) (extractField64_lt 32 32 _ (by decide))
      have h1lo : extractField64 0 32 (1#64 ||| ((heap ((heap r.arg0).1 + extractField64 0 32 (heap (r.arg0 + 1#64)).2 +
          (heap (heap (r.arg0 + 2#64)).2).1)).1 <<< 32)) = 1#64 := bv64_pack32_lo (by decide)
      have hclHi : extractField64 32 32 (1#64 ||| ((heap ((heap r.arg0).1 + extractField64 0 32 (heap (r.arg0 + 1#64)).2 +
          (heap (heap (r.arg0 + 2#64)).2).1)).1 <<< 32)) =
          (heap ((heap r.arg0).1 + extractField64 0 32 (heap (r.arg0 + 1#64)).2 +
          (heap (heap (r.arg0 + 2#64)).2).1)).1 := bv64_pack32_hi (by decide) hclLit32
      have hctLo : extractField64 0 32 (((heap r.arg0).1 + extractField64 0 32 (heap (r.arg0 + 1#64)).2) |||
          ((heap (r.arg0 + 2#64)).2 <<< 32)) =
          (heap r.arg0).1 + extractField64 0 32 (heap (r.arg0 + 1#64)).2 := bv64_pack32_lo hctbl32
      have hnPos : 1 ≤ (extractField64 32 32 (heap (r.arg0 + 1#64)).1).toNat := by simp_all; omega
      have htotPos : 1 ≤ (extractField64 32 32 (heap (r.arg0 + 1#64)).2).toNat := by simp_all; omega
      have hc0Lt : (heap (heap (r.arg0 + 2#64)).2).1.toNat < (extractField64 0 32 (heap (r.arg0 + 1#64)).1).toNat := by simp_all
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hR2 hR4
      rw [h0lo, htotHi] at hR2
      rw [htotHi, h1lo, hclHi, hctLo] at hR4
      obtain ⟨hSuf0, hLat, hFin⟩ := hR4 hnPos
      refine ⟨hnPos, htotPos, hc0Lt, fun k hk1 hkLe => hR2 k hk1 (by simp) hkLe,
        hSuf0 hnPos, hLat, hFin⟩

/-- **Negative Falsifiability Tooth (`tooth_lrat_sat_cnf_refuted`):**
Satisfiable CNF `[[x₀], [x₁]]` (`[[0], [2]]`) CANNOT be accepted by `R_1: lrat_root` in `BookSem`
under ANY heap, witness, or sponge! -/
theorem tooth_lrat_sat_cnf_refuted (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop) (r : SRec)
    (hcnf : LratCnfAt heap r.arg0 [[0], [2]])
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 1#64) :
    r.status ≠ 0#64 := by
  intro hok
  have hunsat := lratRupBook_sound hbook hreg hok hcnf (fun _ => true)
  exact absurd hunsat (by decide)

/-! ### 4.4 `R_farkas_lia` + `R_farkas_col` Soundness (`farkasLiaBook_sound`) + Negative Tooth -/

/-- Column-major `SignedCoeff` linear system decoded at `tacticPtr` in `heap`. -/
def LinSysAt (heap : BitVec 64 → BitVec 64 × BitVec 64) (tacticPtr : BitVec 64)
    (nVars kIneqs : Nat) (sys : LinSystem) : Prop :=
  let stmtBase := (heap tacticPtr).1
  let nkWord := (heap (tacticPtr + 1#64)).1
  (extractField64 0 32 nkWord).toNat = nVars ∧
  (extractField64 32 32 nkWord).toNat = kIneqs ∧
  sys.length = kIneqs ∧
  (∀ ineq ∈ sys, ineq.coeffs.length = nVars) ∧
  (∀ i < kIneqs, ∀ j < nVars,
    (sys.getD i ⟨[], 0⟩).coeffs.getD j 0 =
      (SignedCoeff.unpack (heap (stmtBase + BitVec.ofNat 64 (j * kIneqs + i))).1).toInt) ∧
  (∀ i < kIneqs,
    (sys.getD i ⟨[], 0⟩).rhs =
      (SignedCoeff.unpack (heap (stmtBase + BitVec.ofNat 64 (nVars * kIneqs + i))).1).toInt)

/-- Exact signed column dot-product sum from row `start` to `k - 1`. -/
def colTailSum (heap : BitVec 64 → BitVec 64 × BitVec 64) (lamTbl colPtr : BitVec 64)
    (start k : Nat) : Int :=
  (List.range (k - start)).foldl (fun acc d =>
    let idx := start + d
    let lam := (heap (lamTbl + BitVec.ofNat 64 idx)).1.toNat
    let sc := SignedCoeff.unpack (heap (colPtr + BitVec.ofNat 64 idx)).1
    acc + Int.ofNat lam * sc.toInt) 0

private theorem colTailSum_step (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (lamTbl colPtr : BitVec 64) (i k : Nat) (hlt : i < k) :
    colTailSum heap lamTbl colPtr i k =
      Int.ofNat (heap (lamTbl + BitVec.ofNat 64 i)).1.toNat *
        (SignedCoeff.unpack (heap (colPtr + BitVec.ofNat 64 i)).1).toInt +
      colTailSum heap lamTbl colPtr (i + 1) k := by
  unfold colTailSum
  have hsub : k - i = (k - (i + 1)) + 1 := by omega
  rw [hsub]
  have hrg : List.range ((k - (i + 1)) + 1) = 0 :: (List.range (k - (i + 1))).map (· + 1) :=
    List.range_succ_eq_map (n := k - (i + 1))
  rw [hrg, List.foldl_cons, Int.zero_add, Nat.add_zero]
  rw [foldl_add_shift]
  congr 1
  rw [List.foldl_map]
  congr 1; funext acc d
  have : i + (d + 1) = i + 1 + d := by omega
  rw [this]

private theorem colTailSum_last (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (lamTbl colPtr : BitVec 64) (i k : Nat) (heq : i + 1 = k) :
    colTailSum heap lamTbl colPtr i k =
      Int.ofNat (heap (lamTbl + BitVec.ofNat 64 i)).1.toNat *
        (SignedCoeff.unpack (heap (colPtr + BitVec.ofNat 64 i)).1).toInt := by
  rw [colTailSum_step heap lamTbl colPtr i k (by omega)]
  have : k - (i + 1) = 0 := by omega
  simp [colTailSum, this]

/-- **Soundness of `R_6: farkas_col` (`farkasCol_sound`):**
Overflow-proof split-unsigned accumulation establishes exact integer `= 0` (for variable columns)
or `< 0` (for the RHS column). -/
theorem farkasCol_sound {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {r : SRec}
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 6#64) (hst : r.status = 0#64) :
    let i := (extractField64 0 32 r.arg0).toNat
    let k := (extractField64 32 32 r.arg0).toNat
    let lamTbl := extractField64 0 32 (r.carry.getD 0 0#64)
    let isRhs := extractField64 32 32 (r.carry.getD 0 0#64)
    let posSum := (r.carry.getD 1 0#64).toNat
    let negSum := (r.carry.getD 2 0#64).toNat
    let total : Int := Int.ofNat posSum - Int.ofNat negSum + colTailSum heap lamTbl r.arg1 i k
    (isRhs = 1#64 → total < 0) ∧ (isRhs ≠ 1#64 → total = 0) := by
  induction hbook with
  | mk r0 calls hruns hsub ih =>
    obtain ⟨src, hsrc, hreg', hcl, rs, _, _, hst', hcalls, hrep⟩ := hruns
    have heqSrc : src = farkasColSrc := (src_of_regionId hsrc).2.2.2.2.2.2.1 (hreg'.trans hreg)
    subst heqSrc
    let Pcall : SRec → Prop := fun c =>
      c.region = 6#64 → c.status = 0#64 →
      let total : Int :=
        Int.ofNat (c.carry.getD 1 0#64).toNat - Int.ofNat (c.carry.getD 2 0#64).toNat +
          colTailSum heap (extractField64 0 32 (c.carry.getD 0 0#64)) c.arg1
            (extractField64 0 32 c.arg0).toNat (extractField64 32 32 c.arg0).toNat
      (extractField64 32 32 (c.carry.getD 0 0#64) = 1#64 → total < 0) ∧
      (extractField64 32 32 (c.carry.getD 0 0#64) ≠ 1#64 → total = 0)
    have hlogOk : LogOk heap Pcall (evalSrc farkasColSrc r0.arg0 r0.arg1 r0.fuelIn r0.carry rs).log :=
      logOk_of_book hrep (fun c hc => ih c (hcalls ▸ hc))
    refine evalSrc_wpLogC 6 "farkas_col" 1 3 farkasColProg heap Pcall
      r0.arg0 r0.arg1 r0.fuelIn r0.carry hcl rs
      (fun _ =>
        let total : Int :=
          Int.ofNat (r0.carry.getD 1 0#64).toNat - Int.ofNat (r0.carry.getD 2 0#64).toNat +
            colTailSum heap (extractField64 0 32 (r0.carry.getD 0 0#64)) r0.arg1
              (extractField64 0 32 r0.arg0).toNat (extractField64 32 32 r0.arg0).toNat
        (extractField64 32 32 (r0.carry.getD 0 0#64) = 1#64 → total < 0) ∧
        (extractField64 32 32 (r0.carry.getD 0 0#64) ≠ 1#64 → total = 0))
      (fun V _ hV0 hV1 hVc => ?_) (hst'.trans hst) hlogOk
    dsimp only [farkasColProg, SignedCoeff.unpackW]
    sem_vcgen_log
    have hc0 := hVc 0 (by decide); have hc1 := hVc 1 (by decide); have hc2 := hVc 2 (by decide)
    sem_elim_wires
    let iW := extractField64 0 32 r0.arg0
    let kW := extractField64 32 32 r0.arg0
    let lamTbl := extractField64 0 32 (r0.carry.getD 0 0#64)
    let isRhs := extractField64 32 32 (r0.carry.getD 0 0#64)
    let posSum := r0.carry.getD 1 0#64
    let negSum := r0.carry.getD 2 0#64
    let lam := (heap (lamTbl + iW)).1
    let sc := SignedCoeff.unpack (heap (r0.arg1 + iW)).1
    let prodLo := BitVec.ofNat 64 (lam.toNat * sc.mag.toNat)
    let posNext := if sc.sign = 1#64 then posSum else posSum + prodLo
    let negNext := if sc.sign = 1#64 then negSum + prodLo else negSum
    -- Extract all circuit VCs BEFORE introducing derived arithmetic equalities (zero rewrite loops!):
    have hiLtK : iW.toNat < kW.toNat := by simp_all [iW, kW]
    have hlamLt : lam.toNat < 2 ^ 30 := by
      have : lam.toNat < (0x4000_0000#64 : BitVec 64).toNat := by simp_all [lam, lamTbl, iW]
      simpa using this
    have hposNoOvf : posSum.toNat ≤ posNext.toNat := by
      simp_all [posNext, posSum, prodLo, lam, sc, lamTbl, iW, SignedCoeff.unpack]
    have hnegNoOvf : negSum.toNat ≤ negNext.toNat := by
      simp_all [negNext, negSum, prodLo, lam, sc, lamTbl, iW, SignedCoeff.unpack]
    have hnextCallRaw : (iW + 1#64).toNat < kW.toNat → ∃ fIn fOut,
        Pcall ⟨6#64, (iW + 1#64) ||| (kW <<< 32), r0.arg1, fIn, 1#64, fOut, 0#64,
          [r0.carry.getD 0 0#64, posNext, negNext]⟩ := by
      intro hlt; simp_all [iW, kW, posNext, negNext, posSum, negSum, prodLo, lam, sc, lamTbl, SignedCoeff.unpack]
    have hlastRhsRaw : ¬ (iW + 1#64).toNat < kW.toNat → isRhs = 1#64 → posNext.toNat < negNext.toNat := by
      intro hge hrhs; simp_all [iW, kW, isRhs, posNext, negNext, posSum, negSum, prodLo, lam, sc, lamTbl, SignedCoeff.unpack]
    have hlastVarRaw : ¬ (iW + 1#64).toNat < kW.toNat → isRhs ≠ 1#64 → posNext = negNext := by
      intro hge hnrhs; simp_all [iW, kW, isRhs, posNext, negNext, posSum, negSum, prodLo, lam, sc, lamTbl, SignedCoeff.unpack]
    -- Pure integer arithmetic from extracted VCs:
    have hiBv : BitVec.ofNat 64 iW.toNat = iW := BitVec.eq_of_toNat_eq (by simp)
    have hmagLt : sc.mag.toNat < 2 ^ 31 := extractField64_lt 1 31 _ (by decide)
    have hprodLt : lam.toNat * sc.mag.toNat < 2 ^ 64 := by
      have h1 : lam.toNat * sc.mag.toNat < 2 ^ 30 * 2 ^ 31 := Nat.mul_lt_mul_of_lt_of_lt hlamLt hmagLt
      have h2 : 2 ^ 30 * 2 ^ 31 < 2 ^ 64 := by decide
      omega
    have hprodVal : prodLo.toNat = lam.toNat * sc.mag.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hprodLt]
    have hdeltaEq : Int.ofNat posNext.toNat - Int.ofNat negNext.toNat =
        Int.ofNat posSum.toNat - Int.ofNat negSum.toNat + Int.ofNat lam.toNat * sc.toInt := by
      have hsign01 : sc.sign = 0#64 ∨ sc.sign = 1#64 := by
        have hlt : sc.sign.toNat < 2 ^ 1 := extractField64_lt 0 1 (heap (r0.arg1 + iW)).1 (by decide)
        have h01 : sc.sign.toNat = 0 ∨ sc.sign.toNat = 1 := by omega
        rcases h01 with h | h
        · left; exact BitVec.eq_of_toNat_eq (by simpa using h)
        · right; exact BitVec.eq_of_toNat_eq (by simpa using h)
      unfold SignedCoeff.toInt
      rcases hsign01 with hs0 | hs1
      · simp only [posNext, negNext, hs0, show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hposNoOvf ⊢
        rw [bv64_add_no_overflow hposNoOvf, hprodVal]
        change Int.ofNat posSum.toNat + Int.ofNat (lam.toNat * sc.mag.toNat) - Int.ofNat negSum.toNat =
          Int.ofNat posSum.toNat - Int.ofNat negSum.toNat + Int.ofNat (lam.toNat * sc.mag.toNat)
        omega
      · simp only [posNext, negNext, hs1, show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte] at hnegNoOvf ⊢
        rw [bv64_add_no_overflow hnegNoOvf, hprodVal, Int.mul_neg]
        change Int.ofNat posSum.toNat - (Int.ofNat negSum.toNat + Int.ofNat (lam.toNat * sc.mag.toNat)) =
          Int.ofNat posSum.toNat - Int.ofNat negSum.toNat + -(Int.ofNat (lam.toNat * sc.mag.toNat))
        omega
    have hi32 : iW.toNat < 2 ^ 32 := extractField64_lt 0 32 r0.arg0 (by decide)
    have hk32 : kW.toNat < 2 ^ 32 := extractField64_lt 32 32 r0.arg0 (by decide)
    have hi1N : (iW + 1#64).toNat = iW.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    by_cases hmore : iW.toNat + 1 < kW.toNat
    · obtain ⟨_, _, hih⟩ := hnextCallRaw (by rw [hi1N]; exact hmore)
      have hi1Lt32 : (iW + 1#64).toNat < 2 ^ 32 := by omega
      have hres := hih rfl rfl
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hres
      rw [bv64_pack32_lo hi1Lt32, bv64_pack32_hi hi1Lt32 hk32, hi1N] at hres
      have htotEq : Int.ofNat posSum.toNat - Int.ofNat negSum.toNat + colTailSum heap lamTbl r0.arg1 iW.toNat kW.toNat =
          Int.ofNat posNext.toNat - Int.ofNat negNext.toNat + colTailSum heap lamTbl r0.arg1 (iW.toNat + 1) kW.toNat := by
        rw [colTailSum_step heap lamTbl r0.arg1 iW.toNat kW.toNat hiLtK, hiBv]
        dsimp only [lam, sc] at hdeltaEq
        omega
      dsimp only [posSum, negSum, lamTbl, iW, kW] at htotEq hres ⊢
      rw [htotEq]; exact hres
    · have hlast : iW.toNat + 1 = kW.toNat := by omega
      have htotEq : Int.ofNat posSum.toNat - Int.ofNat negSum.toNat + colTailSum heap lamTbl r0.arg1 iW.toNat kW.toNat =
          Int.ofNat posNext.toNat - Int.ofNat negNext.toNat := by
        rw [colTailSum_last heap lamTbl r0.arg1 iW.toNat kW.toNat hlast, hiBv]
        dsimp only [lam, sc] at hdeltaEq
        omega
      dsimp only [posSum, negSum, lamTbl, iW, kW] at htotEq
      constructor
      · intro hrhs
        change Int.ofNat (r0.carry.getD 1 0#64).toNat - Int.ofNat (r0.carry.getD 2 0#64).toNat +
          colTailSum heap (extractField64 0 32 (r0.carry.getD 0 0#64)) r0.arg1
            (extractField64 0 32 r0.arg0).toNat (extractField64 32 32 r0.arg0).toNat < 0
        rw [htotEq]
        have hlt := hlastRhsRaw (by rw [hi1N]; exact hmore) hrhs
        change (posNext.toNat : Int) - (negNext.toNat : Int) < 0
        omega
      · intro hnrhs
        change Int.ofNat (r0.carry.getD 1 0#64).toNat - Int.ofNat (r0.carry.getD 2 0#64).toNat +
          colTailSum heap (extractField64 0 32 (r0.carry.getD 0 0#64)) r0.arg1
            (extractField64 0 32 r0.arg0).toNat (extractField64 32 32 r0.arg0).toNat = 0
        rw [htotEq]
        have heq := hlastVarRaw (by rw [hi1N]; exact hmore) hnrhs
        rw [heq]; omega

/-- **Master Theorem 2 (`farkasLiaBook_sound`):**
Any accepted `BookSem` execution of `R_5: farkas_lia` (started at `colIdx = 0`, `colOffset = 0`)
proves `LinSystem.Unsat sys` over `ℤ`! -/
theorem farkasLiaBook_sound {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {r : SRec} {nVars kIneqs : Nat} {sys : LinSystem}
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 5#64) (hst : r.status = 0#64)
    (hcol0 : r.arg0 = 0#64)
    (hsys : LinSysAt heap r.arg1 nVars kIneqs sys) :
    LinSystem.Unsat sys := by
  -- Prove general column-range extraction by `BookSem` induction on `R_5: farkas_lia`:
  have hChain : ∀ {rec : SRec}, BookSem reflectiveTacticsSemBook heap sponge rec →
      rec.region = 5#64 → rec.status = 0#64 →
      let stmtBase := (heap rec.arg1).1
      let nkWord := (heap (rec.arg1 + 1#64)).1
      let lamTbl := (heap (rec.arg1 + 1#64)).2
      let nV := (extractField64 0 32 nkWord).toNat
      let kI := (extractField64 32 32 nkWord).toNat
      rec.carry.getD 0 0#64 = BitVec.ofNat 64 (rec.arg0.toNat * kI) →
      (∀ j, rec.arg0.toNat ≤ j → j < nV →
        colTailSum heap lamTbl (stmtBase + BitVec.ofNat 64 (j * kI)) 0 kI = 0) ∧
      colTailSum heap lamTbl (stmtBase + BitVec.ofNat 64 (nV * kI)) 0 kI < 0 := by
    intro rec hb
    induction hb with
    | mk r0 calls hruns hsub ih =>
      intro hreg0 hst0
      dsimp only
      intro hoff0
      obtain ⟨src, hsrc, hreg', hcl, rs, _, _, hst', hcalls, hrep⟩ := hruns
      have heqSrc : src = farkasLiaSrc := (src_of_regionId hsrc).2.2.2.2.2.1 (hreg'.trans hreg0)
      subst heqSrc
      let Pcall : SRec → Prop := fun c =>
        BookSem reflectiveTacticsSemBook heap sponge c ∧
        (c.region = 5#64 → c.status = 0#64 →
          let stmtBase := (heap c.arg1).1
          let nkWord := (heap (c.arg1 + 1#64)).1
          let lamTbl := (heap (c.arg1 + 1#64)).2
          let nV := (extractField64 0 32 nkWord).toNat
          let kI := (extractField64 32 32 nkWord).toNat
          c.carry.getD 0 0#64 = BitVec.ofNat 64 (c.arg0.toNat * kI) →
          (∀ j, c.arg0.toNat ≤ j → j < nV →
            colTailSum heap lamTbl (stmtBase + BitVec.ofNat 64 (j * kI)) 0 kI = 0) ∧
          colTailSum heap lamTbl (stmtBase + BitVec.ofNat 64 (nV * kI)) 0 kI < 0)
      have hlogOk : LogOk heap Pcall (evalSrc farkasLiaSrc r0.arg0 r0.arg1 r0.fuelIn r0.carry rs).log :=
        logOk_of_book hrep (fun c hc => ⟨hsub c (hcalls ▸ hc), ih c (hcalls ▸ hc)⟩)
      refine evalSrc_wpLogC 5 "farkas_lia" 1 2 farkasLiaProg heap Pcall
        r0.arg0 r0.arg1 r0.fuelIn r0.carry hcl rs
        (fun _ =>
          let stmtBase := (heap r0.arg1).1
          let nkWord := (heap (r0.arg1 + 1#64)).1
          let lamTbl := (heap (r0.arg1 + 1#64)).2
          let nV := (extractField64 0 32 nkWord).toNat
          let kI := (extractField64 32 32 nkWord).toNat
          (∀ j, r0.arg0.toNat ≤ j → j < nV →
            colTailSum heap lamTbl (stmtBase + BitVec.ofNat 64 (j * kI)) 0 kI = 0) ∧
          colTailSum heap lamTbl (stmtBase + BitVec.ofNat 64 (nV * kI)) 0 kI < 0)
        (fun V _ hV0 hV1 hVc => ?_) (hst'.trans hst0) hlogOk
      dsimp only [farkasLiaProg]
      sem_vcgen_log
      have hc0 := hVc 0 (by decide); have hc1 := hVc 1 (by decide)
      sem_elim_wires
      let stmtBase := (heap r0.arg1).1
      let nkWord := (heap (r0.arg1 + 1#64)).1
      let lamTbl := (heap (r0.arg1 + 1#64)).2
      let nVW := extractField64 0 32 nkWord
      let kIW := extractField64 32 32 nkWord
      have hnkEq : r0.carry.getD 1 0#64 = nkWord := by simp_all [nkWord]
      rw [hnkEq] at *
      have hleNV : r0.arg0.toNat ≤ nVW.toNat := by simp_all [nVW, nkWord]
      have hlam32 : lamTbl.toNat < 2 ^ 32 := by simp_all [lamTbl]
      have hcolCall : ∃ fIn fOut,
          Pcall ⟨6#64, 0#64 ||| (kIW <<< 32), stmtBase + r0.carry.getD 0 0#64, fIn, 1#64, fOut, 0#64,
            [lamTbl ||| ((if r0.arg0 = nVW then 1#64 else 0#64) <<< 32), 0#64, 0#64]⟩ := by
        simp_all [stmtBase, nkWord, lamTbl, nVW, kIW]
      obtain ⟨_, _, hB6, _⟩ := hcolCall
      have hCol := farkasCol_sound hB6 rfl rfl
      have hflag32 : (if r0.arg0 = nVW then 1#64 else 0#64).toNat < 2 ^ 32 := by
        by_cases h : r0.arg0 = nVW <;> simp [h]
      have hkIW32 : kIW.toNat < 2 ^ 32 := extractField64_lt 32 32 nkWord (by decide)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hCol
      rw [bv64_pack32_lo (a := 0#64) (by decide), bv64_pack32_hi (a := 0#64) (by decide) hkIW32,
        bv64_pack32_lo hlam32, bv64_pack32_hi hlam32 hflag32] at hCol
      simp only [List.getD_eq_getElem?_getD] at hoff0
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Int.sub_self, Int.zero_add, hoff0] at hCol
      by_cases hrhs : r0.arg0 = nVW
      · rw [hrhs] at hCol
        have hlt0 := hCol.1 (by simp)
        refine ⟨fun j hj1 hj2 => by rw [hrhs] at hj1; dsimp only [nVW, nkWord] at hj1; omega, ?_⟩
        simpa [hrhs, stmtBase, lamTbl, nVW, kIW, nkWord] using hlt0
      · have hcol0Eq := hCol.2 (by simp [hrhs])
        have hltNV : r0.arg0.toNat < nVW.toNat := by
          have : r0.arg0.toNat ≠ nVW.toNat := fun heq => hrhs (BitVec.eq_of_toNat_eq heq)
          omega
        have hnextCall : ∃ fIn fOut,
            Pcall ⟨5#64, r0.arg0 + 1#64, r0.arg1, fIn, 1#64, fOut, 0#64,
              [r0.carry.getD 0 0#64 + kIW, nkWord]⟩ := by
          simp_all [nkWord, nVW, kIW]
        obtain ⟨_, _, _, hihNext⟩ := hnextCall
        have hnVW32 : nVW.toNat < 2 ^ 32 := extractField64_lt 0 32 nkWord (by decide)
        have ha1N : (r0.arg0 + 1#64).toNat = r0.arg0.toNat + 1 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
        have hoffNext : r0.carry.getD 0 0#64 + kIW = BitVec.ofNat 64 ((r0.arg0 + 1#64).toNat * kIW.toNat) := by
          simp only [List.getD_eq_getElem?_getD, hoff0, ha1N, Nat.add_mul, Nat.one_mul]
          apply BitVec.eq_of_toNat_eq
          dsimp only [kIW, nkWord]
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        obtain ⟨hTailCols, hTailRhs⟩ := hihNext rfl rfl (by simpa [List.getD_eq_getElem?_getD] using hoffNext)
        refine ⟨fun j hj1 hj2 => ?_, hTailRhs⟩
        by_cases hjEq : j = r0.arg0.toNat
        · subst hjEq; exact hcol0Eq
        · exact hTailCols j (by rw [ha1N]; omega) hj2
  -- Verify `r.carry.getD 0 0#64 = 0#64` at `r.arg0 = 0#64` and apply `farkas_unsat_sound`!
  have hoffZero : r.carry.getD 0 0#64 = BitVec.ofNat 64 (r.arg0.toNat * kIneqs) := by
    cases hbook with
    | mk _ calls hruns hsub =>
      obtain ⟨src, hsrc, hreg', hcl, rs, _, _, hst', hcalls, hrep⟩ := hruns
      have heqSrc : src = farkasLiaSrc := (src_of_regionId hsrc).2.2.2.2.2.1 (hreg'.trans hreg)
      subst heqSrc
      have hlogOk : LogOk heap (fun _ => True) (evalSrc farkasLiaSrc r.arg0 r.arg1 r.fuelIn r.carry rs).log :=
        logOk_of_book hrep (fun _ _ => trivial)
      have h0 : r.carry.getD 0 0#64 = 0#64 :=
        evalSrc_wpLogC 5 "farkas_lia" 1 2 farkasLiaProg heap (fun _ => True)
          r.arg0 r.arg1 r.fuelIn r.carry hcl rs (fun _ => r.carry.getD 0 0#64 = 0#64)
          (fun V _ hV0 _ hVc => by
            dsimp only [farkasLiaProg]; sem_vcgen_log
            have := hVc 0 (by decide); simp_all) (hst'.trans hst) hlogOk
      rw [h0, hcol0]; simp
  obtain ⟨hCols, hRhs⟩ := hChain hbook hreg hst (by rw [hsys.2.1]; exact hoffZero)
  let lamTbl := (heap (r.arg1 + 1#64)).2
  let lamList : List Nat := (List.range kIneqs).map fun i => (heap (lamTbl + BitVec.ofNat 64 i)).1.toNat
  have hlamGet : ∀ i < kIneqs, lamList.getD i 0 = (heap (lamTbl + BitVec.ofNat 64 i)).1.toNat := by
    intro i hi
    simp [lamList, List.getD_eq_getElem?_getD, hi]
  apply farkas_unsat_sound nVars sys lamList hsys.2.2.2.1
  · intro j hj
    have hc := hCols j (by rw [hcol0]; exact Nat.zero_le j) (by rw [hsys.1]; exact hj)
    rw [hsys.2.1] at hc
    rw [hsys.2.2.1]
    refine Eq.trans ?_ hc
    unfold colTailSum
    simp only [Nat.sub_zero, Nat.zero_add]
    have hpt : ∀ i ∈ List.range kIneqs,
        Int.ofNat (lamList.getD i 0) * (sys.getD i ⟨[], 0⟩).coeffs.getD j 0 =
        Int.ofNat (heap (lamTbl + BitVec.ofNat 64 i)).1.toNat *
          (SignedCoeff.unpack (heap ((heap r.arg1).1 + BitVec.ofNat 64 (j * kIneqs) + BitVec.ofNat 64 i)).1).toInt := by
      intro i hi
      have hlt := List.mem_range.mp hi
      rw [hlamGet i hlt, hsys.2.2.2.2.1 i hlt j hj]
      have haddr : (heap r.arg1).1 + BitVec.ofNat 64 (j * kIneqs + i) =
          (heap r.arg1).1 + BitVec.ofNat 64 (j * kIneqs) + BitVec.ofNat 64 i := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]
      rw [haddr]
    have hfoldEq : ∀ (ls : List Nat) (f g : Nat → Int), (∀ i ∈ ls, f i = g i) →
        ls.foldl (fun acc i => acc + f i) 0 = ls.foldl (fun acc i => acc + g i) 0 := by
      intro ls f g hfg
      induction ls with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.foldl_cons, Int.zero_add]
        rw [foldl_add_shift tl f, foldl_add_shift tl g, hfg a List.mem_cons_self,
          ih (fun i hi => hfg i (List.mem_cons_of_mem _ hi))]
    exact hfoldEq (List.range kIneqs) _ _ hpt
  · rw [hsys.1, hsys.2.1] at hRhs
    rw [hsys.2.2.1]
    have hEqRhs : (List.range kIneqs).foldl
        (fun acc i => acc + Int.ofNat (lamList.getD i 0) * (sys.getD i ⟨[], 0⟩).rhs) 0 =
        colTailSum heap lamTbl ((heap r.arg1).1 + BitVec.ofNat 64 (nVars * kIneqs)) 0 kIneqs := by
      unfold colTailSum; simp only [Nat.sub_zero, Nat.zero_add]
      have hpt : ∀ i ∈ List.range kIneqs,
          Int.ofNat (lamList.getD i 0) * (sys.getD i ⟨[], 0⟩).rhs =
          Int.ofNat (heap (lamTbl + BitVec.ofNat 64 i)).1.toNat *
            (SignedCoeff.unpack (heap ((heap r.arg1).1 + BitVec.ofNat 64 (nVars * kIneqs) + BitVec.ofNat 64 i)).1).toInt := by
        intro i hi
        have hlt := List.mem_range.mp hi
        rw [hlamGet i hlt, hsys.2.2.2.2.2 i hlt]
        have haddr : (heap r.arg1).1 + BitVec.ofNat 64 (nVars * kIneqs + i) =
            (heap r.arg1).1 + BitVec.ofNat 64 (nVars * kIneqs) + BitVec.ofNat 64 i := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]
        rw [haddr]
      have hfoldEq : ∀ (ls : List Nat) (f g : Nat → Int), (∀ i ∈ ls, f i = g i) →
          ls.foldl (fun acc i => acc + f i) 0 = ls.foldl (fun acc i => acc + g i) 0 := by
        intro ls f g hfg
        induction ls with
        | nil => rfl
        | cons a tl ih =>
          simp only [List.foldl_cons, Int.zero_add]
          rw [foldl_add_shift tl f, foldl_add_shift tl g, hfg a List.mem_cons_self,
            ih (fun i hi => hfg i (List.mem_cons_of_mem _ hi))]
      exact hfoldEq (List.range kIneqs) _ _ hpt
    rw [hEqRhs]; exact hRhs

/-- **Negative Falsifiability Tooth (`tooth_farkas_consistent_system_refuted`):**
The consistent integer linear system `x₀ ≤ 5 ∧ -x₀ ≤ -2` (witnessed by `x₀ = 3`) CANNOT be
accepted by `R_5: farkas_lia` under ANY heap, multiplier vector, or sponge! -/
theorem tooth_farkas_consistent_system_refuted (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop) (r : SRec)
    (hsys : LinSysAt heap r.arg1 1 2 [⟨[1], 5⟩, ⟨[-1], -2⟩])
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 5#64) (hcol0 : r.arg0 = 0#64) :
    r.status ≠ 0#64 := by
  intro hok
  have hunsat := farkasLiaBook_sound hbook hreg hok hcol0 hsys
  apply hunsat (fun _ => 3)
  intro ineq hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;> (unfold LinIneq.Sat dotInt; decide)


#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.rupClauseScan_sound
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.rupAssign_single_binds
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.rupAssign_chain_sound
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.lratRupBook_sound
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.tooth_lrat_sat_cnf_refuted
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.farkasCol_sound
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.farkasLiaBook_sound
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.tooth_farkas_consistent_system_refuted

end PanZk.ZkLean.ReflectiveTacticBooks
