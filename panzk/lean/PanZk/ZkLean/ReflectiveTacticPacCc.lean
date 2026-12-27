import PanZk.ZkLean.ReflectiveTacticRegions
import PanZk.ZkLean.SemVmBookSoundBase

/-!
# `PanZk.ZkLean.ReflectiveTacticPacCc`: `R_pac_grobner` (`ℤ[x₀..x₃]`), `R_cc_node`, & `.zolean` Bus Bridge
-/

namespace PanZk.ZkLean.ReflectiveTacticBooks

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook
open scoped PanZk.ZkLean.SemVmBookSound

set_option autoImplicit false
set_option maxRecDepth 16384

/-! ### 4.5 `R_pac_grobner` (`R_7`, `R_8`, `R_13`, `R_9`, `R_14`) Soundness + Char-2 Impossibility Teeth -/

/-- Sparse polynomial slice decoded from `heap` at `[ptr + start, ptr + len)`. -/
def SPolySlice (heap : BitVec 64 → BitVec 64 × BitVec 64) (ptr : BitVec 64) (start len : Nat) : SPoly :=
  (List.range (len - start)).map fun d =>
    let cell := heap (ptr + BitVec.ofNat 64 (start + d))
    (cell.1, (SignedCoeff.unpack cell.2).toInt)

private theorem SPolySlice_empty (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (ptr : BitVec 64) (i len : Nat) (hge : len ≤ i) :
    SPolySlice heap ptr i len = [] := by
  unfold SPolySlice
  have : len - i = 0 := by omega
  rw [this]; rfl

private theorem SPolySlice_step (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (ptr : BitVec 64) (i len : Nat) (hlt : i < len) :
    SPolySlice heap ptr i len =
      ((heap (ptr + BitVec.ofNat 64 i)).1, (SignedCoeff.unpack (heap (ptr + BitVec.ofNat 64 i)).2).toInt) ::
        SPolySlice heap ptr (i + 1) len := by
  unfold SPolySlice
  have hsub : len - i = (len - (i + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map (n := len - (i + 1)), List.map_cons, Nat.add_zero]
  congr 1
  rw [List.map_map]
  congr 1; funext d; dsimp only [Function.comp]
  have : i + (d + 1) = i + 1 + d := by omega
  rw [this]

private theorem SPoly_eval_cons (env : Fin 4 → Int) (m : BitVec 64) (c : Int) (tl : SPoly) :
    SPoly.eval env ((m, c) :: tl) = c * monEval env m + SPoly.eval env tl := rfl

private theorem int_mul4_reassoc (a b c d : Int) : a * b * (c * d) = (a * d) * (b * c) := by
  rw [Int.mul_assoc, Int.mul_comm c d, Int.mul_left_comm b d c, ← Int.mul_assoc]

/-- Sparse-merge CommRing ideal-membership problem encoded at `tacticPtr` in `heap`. -/
def PacMergeProblemAt (heap : BitVec 64 → BitVec 64 × BitVec 64) (tacticPtr : BitVec 64)
    (gens : List SPoly) (g : SPoly) : Prop :=
  let stmtBase := (heap tacticPtr).1
  let ngWord := (heap (tacticPtr + 1#64)).1
  let gnWord := (heap (tacticPtr + 1#64)).2
  let numGens := (extractField64 0 32 ngWord).toNat
  let goalPolyPtr := extractField64 32 32 ngWord
  let goalPolyLen := (extractField64 0 32 gnWord).toNat
  gens.length = numGens ∧
  (∀ j < numGens,
    let desc := heap (stmtBase + BitVec.ofNat 64 j)
    gens.getD j [] = SPolySlice heap desc.1 0 desc.2.toNat) ∧
  g = SPolySlice heap goalPolyPtr 0 goalPolyLen

private theorem signedCoeff_unpack_wf (w : BitVec 64) : (SignedCoeff.unpack w).WF :=
  ⟨extractField64_lt 0 1 w (by decide), extractField64_lt 1 31 w (by decide)⟩

private theorem bv64_sign_0_or_1 {s : BitVec 64} (hlt : s.toNat < 2) : s = 0#64 ∨ s = 1#64 := by
  have h01 : s.toNat = 0 ∨ s.toNat = 1 := by omega
  rcases h01 with h | h
  · left; exact BitVec.eq_of_toNat_eq (by simpa using h)
  · right; exact BitVec.eq_of_toNat_eq (by simpa using h)

set_option maxHeartbeats 1600000 in
/-- **Soundness of `R_8: pac_merge` (`pacMerge_sound`):**
Canonical sorted sparse-monomial merge verifies exact polynomial identity
`O = A + (tCoeff · tMon) · B` in `ℤ[x₀, x₁, x₂, x₃]` (zero characteristic-2 wraparound!). -/
theorem pacMerge_checked {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {r : SRec}
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 8#64) (hst : r.status = 0#64) :
    let iA := (extractField64 0 32 r.arg0).toNat
    let iB := (extractField64 32 32 r.arg0).toNat
    let iO := (extractField64 0 32 r.arg1).toNat
    let cfg := r.carry.getD 0 0#64
    let (ptrA, lenA) := heap cfg
    let (ptrB, lenB) := heap (cfg + 1#64)
    let (ptrO, lenO) := heap (cfg + 2#64)
    let (tMon, tCoeffW) := heap (cfg + 3#64)
    let tCoeff := SignedCoeff.unpack tCoeffW
    ∀ env : Fin 4 → Int, monLaneValid tMon ∧
      (SPolySlice heap ptrO iO lenO.toNat).eval env =
        (SPolySlice heap ptrA iA lenA.toNat).eval env +
          (tCoeff.toInt * monEval env tMon) * (SPolySlice heap ptrB iB lenB.toNat).eval env := by
  induction hbook with
  | mk r0 calls hruns hsub ih =>
    obtain ⟨src, hsrc, hreg', hcl, rs, _, _, hst', hcalls, hrep⟩ := hruns
    have heqSrc : src = pacMergeSrc := (src_of_regionId hsrc).2.2.2.2.2.2.2.2.1 (hreg'.trans hreg)
    subst heqSrc
    dsimp only
    intro env
    let Pcall : SRec → Prop := fun c =>
      c.region = 8#64 → c.status = 0#64 →
      let cfg := c.carry.getD 0 0#64
      (SPolySlice heap (heap (cfg + 2#64)).1 (extractField64 0 32 c.arg1).toNat (heap (cfg + 2#64)).2.toNat).eval env =
        (SPolySlice heap (heap cfg).1 (extractField64 0 32 c.arg0).toNat (heap cfg).2.toNat).eval env +
          ((SignedCoeff.unpack (heap (cfg + 3#64)).2).toInt * monEval env (heap (cfg + 3#64)).1) *
            (SPolySlice heap (heap (cfg + 1#64)).1 (extractField64 32 32 c.arg0).toNat (heap (cfg + 1#64)).2.toNat).eval env
    have hlogOk : LogOk heap Pcall (evalSrc pacMergeSrc r0.arg0 r0.arg1 r0.fuelIn r0.carry rs).log :=
      logOk_of_book hrep (fun c hc => fun hr hs => (ih c (hcalls ▸ hc) hr hs env).2)
    refine evalSrc_wpLogC 8 "pac_merge" 1 4 pacMergeProg heap Pcall
      r0.arg0 r0.arg1 r0.fuelIn r0.carry hcl rs
      (fun _ =>
        let cfg := r0.carry.getD 0 0#64
        monLaneValid (heap (cfg + 3#64)).1 ∧
        (SPolySlice heap (heap (cfg + 2#64)).1 (extractField64 0 32 r0.arg1).toNat (heap (cfg + 2#64)).2.toNat).eval env =
          (SPolySlice heap (heap cfg).1 (extractField64 0 32 r0.arg0).toNat (heap cfg).2.toNat).eval env +
            ((SignedCoeff.unpack (heap (cfg + 3#64)).2).toInt * monEval env (heap (cfg + 3#64)).1) *
              (SPolySlice heap (heap (cfg + 1#64)).1 (extractField64 32 32 r0.arg0).toNat (heap (cfg + 1#64)).2.toNat).eval env)
      (fun V _ hV0 hV1 hVc => ?_) (hst'.trans hst) hlogOk
    dsimp only [pacMergeProg, SignedCoeff.unpackW]
    sem_vcgen_log
    have hc0 := hVc 0 (by decide); have hc1 := hVc 1 (by decide)
    have hc2 := hVc 2 (by decide); have hc3 := hVc 3 (by decide)
    sem_elim_wires
    let cfg := r0.carry.getD 0 0#64
    let iAW := extractField64 0 32 r0.arg0
    let iBW := extractField64 32 32 r0.arg0
    let iOW := extractField64 0 32 r0.arg1
    let ptrA := (heap cfg).1; let lenA := (heap cfg).2
    let ptrB := (heap (cfg + 1#64)).1; let lenB := (heap (cfg + 1#64)).2
    let ptrO := (heap (cfg + 2#64)).1; let lenO := (heap (cfg + 2#64)).2
    let tMon := (heap (cfg + 3#64)).1; let tCoeffW := (heap (cfg + 3#64)).2
    let tCoeff := SignedCoeff.unpack tCoeffW
    have htValid : monLaneValid tMon := by dsimp only [monLaneValid, tMon, cfg]; assumption
    refine ⟨htValid, ?_⟩
    have hiA32 : iAW.toNat < 2 ^ 32 := extractField64_lt 0 32 r0.arg0 (by decide)
    have hiB32 : iBW.toNat < 2 ^ 32 := extractField64_lt 32 32 r0.arg0 (by decide)
    have hiO32 : iOW.toNat < 2 ^ 32 := extractField64_lt 0 32 r0.arg1 (by decide)
    by_cases hboth : iAW = lenA ∧ iBW = lenB
    · have hbothSave := hboth
      dsimp only [iAW, iBW, lenA, lenB, cfg] at hboth
      simp only [hboth.1, hboth.2] at *
      sem_elim_wires
      have hiOeq : iOW = lenO := by dsimp only [iOW, lenO, cfg]; assumption
      dsimp only [iOW, lenO, cfg] at hiOeq
      rw [SPolySlice_empty _ _ _ _ (by rw [hiOeq]; exact Nat.le_refl _),
          SPolySlice_empty _ _ _ _ (Nat.le_refl _),
          SPolySlice_empty _ _ _ _ (Nat.le_refl _)]
      simp [SPoly.eval]
    · have hbothF : (decide (extractField64 0 32 r0.arg0 = (heap (r0.carry.getD 0 0#64)).2) &&
          decide (extractField64 32 32 r0.arg0 = (heap (r0.carry.getD 0 0#64 + 1#64)).2)) = false := by
        dsimp only [iAW, iBW, lenA, lenB, cfg] at hboth
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases ha : extractField64 0 32 r0.arg0 = (heap (r0.carry.getD 0 0#64)).2
        · exact Or.inr (fun hb => hboth ⟨ha, hb⟩)
        · exact Or.inl ha
      simp only [hbothF] at *
      sem_elim_wires
      let act := (heap (r0.carry.getD 2 0#64 + r0.carry.getD 3 0#64)).1
      have hact : ((act = 0#64 ∨ act = 1#64) ∨ act = 2#64) ∨ act = 3#64 := by
        dsimp only [act]; assumption
      have hRecUse : ∀ (nIA nIB nIO nHP nPM : BitVec 64),
          nIA.toNat < 2 ^ 32 → nIB.toNat < 2 ^ 32 → nIO.toNat < 2 ^ 32 →
          (∃ fIn fOut, Pcall ⟨8#64, nIA ||| (nIB <<< 32), nIO ||| (nHP <<< 32), fIn, 1#64, fOut, 0#64,
            [cfg, nPM, r0.carry.getD 2 0#64, r0.carry.getD 3 0#64 + 1#64]⟩) →
          (SPolySlice heap ptrO nIO.toNat lenO.toNat).eval env =
            (SPolySlice heap ptrA nIA.toNat lenA.toNat).eval env +
              (tCoeff.toInt * monEval env tMon) * (SPolySlice heap ptrB nIB.toNat lenB.toNat).eval env := by
        intro nIA nIB nIO nHP nPM hA32 hB32 hO32 ⟨_, _, hP⟩
        have hres := hP rfl rfl
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hres
        rw [bv64_pack32_lo hA32, bv64_pack32_hi hA32 hB32, bv64_pack32_lo hO32] at hres
        exact hres
      have hAdd1 : ∀ (x : BitVec 64), x.toNat < 2 ^ 32 → (x + 1#64).toNat = x.toNat + 1 := fun x hx => by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]
      have hiABv : BitVec.ofNat 64 iAW.toNat = iAW := BitVec.eq_of_toNat_eq (by simp)
      have hiBBv : BitVec.ofNat 64 iBW.toNat = iBW := BitVec.eq_of_toNat_eq (by simp)
      have hiOBv : BitVec.ofNat 64 iOW.toNat = iOW := BitVec.eq_of_toNat_eq (by simp)
      rcases hact with ((ha0 | ha1) | ha2) | ha3
      · -- `act = 0`: take term from `A` only (`iA → iA + 1`, `iO → iO + 1`)
        dsimp only [act] at ha0
        simp only [ha0, show (0#64 : BitVec 64) ≠ 1#64 by decide,
          show (0#64 : BitVec 64) ≠ 2#64 by decide, show (0#64 : BitVec 64) ≠ 3#64 by decide] at *
        sem_elim_wires
        have hltA : iAW.toNat < lenA.toNat := by dsimp only [iAW, lenA, cfg]; assumption
        have hltO : iOW.toNat < lenO.toNat := by dsimp only [iOW, lenO, cfg]; assumption
        have hltASave := hltA; have hltOSave := hltO
        dsimp only [iAW, lenA, iOW, lenO, cfg] at hltA hltO
        simp only [hltA, hltO] at *
        sem_elim_wires
        have hMonEq : (heap (ptrO + iOW)).1 = (heap (ptrA + iAW)).1 := by dsimp only [ptrO, iOW, ptrA, iAW, cfg]; assumption
        have hCoeffEq : (heap (ptrO + iOW)).2 = (heap (ptrA + iAW)).2 := by dsimp only [ptrO, iOW, ptrA, iAW, cfg]; assumption
        have hA1Lt32 : (iAW + 1#64).toNat < 2 ^ 32 := by
          have hb : (iAW + 1#64).toNat < 2 ^ 32 ∧ iBW.toNat < 2 ^ 32 := by dsimp only [iAW, iBW]; assumption
          exact hb.1
        have hO1Lt32 : (iOW + 1#64).toNat < 2 ^ 32 := by
          have hb : (iOW + 1#64).toNat < 2 ^ 32 ∧ (1#64 : BitVec 64).toNat < 2 ^ 32 := by dsimp only [iOW]; assumption
          exact hb.1
        have hRec := hRecUse (iAW + 1#64) iBW (iOW + 1#64) 1#64 (heap (ptrA + iAW)).1 hA1Lt32 hiB32 hO1Lt32
          (by dsimp only [iAW, iBW, iOW, ptrA, cfg]; assumption)
        rw [hAdd1 iAW hiA32, hAdd1 iOW hiO32] at hRec
        rw [SPolySlice_step _ _ _ _ hltOSave, SPolySlice_step _ _ _ _ hltASave, hiOBv, hiABv,
          SPoly_eval_cons, SPoly_eval_cons, hMonEq, hCoeffEq, hRec]
        dsimp only [ptrA, ptrB, ptrO, iAW, iBW, iOW, lenA, lenB, lenO, tMon, tCoeff, tCoeffW, cfg]
        omega
      · -- `act = 1`: take scaled term `(tCoeff · tMon) · B[iB]` (`iB → iB + 1`, `iO → iO + 1`)
        dsimp only [act] at ha1
        simp only [ha1, show (1#64 : BitVec 64) ≠ 0#64 by decide,
          show (1#64 : BitVec 64) ≠ 2#64 by decide, show (1#64 : BitVec 64) ≠ 3#64 by decide] at *
        sem_elim_wires
        have hltB : iBW.toNat < lenB.toNat := by dsimp only [iBW, lenB, cfg]; assumption
        have hltO : iOW.toNat < lenO.toNat := by dsimp only [iOW, lenO, cfg]; assumption
        have hltBSave := hltB; have hltOSave := hltO
        dsimp only [iBW, lenB, iOW, lenO, cfg] at hltB hltO
        simp only [hltB, hltO] at *
        sem_elim_wires
        let rawBMon := (heap (ptrB + iBW)).1
        let rawBCoeff := SignedCoeff.unpack (heap (ptrB + iBW)).2
        let oCoeff := SignedCoeff.unpack (heap (ptrO + iOW)).2
        have hbValid : monLaneValid rawBMon := by dsimp only [monLaneValid, rawBMon, ptrB, iBW, cfg]; assumption
        have hMonEq : (heap (ptrO + iOW)).1 = rawBMon + tMon := by
          dsimp only [ptrO, iOW, rawBMon, ptrB, iBW, tMon, cfg]; assumption
        have hSignEq : oCoeff.sign = tCoeff.sign ^^^ rawBCoeff.sign := by
          dsimp only [oCoeff, tCoeff, rawBCoeff, tCoeffW, ptrO, iOW, ptrB, iBW, cfg, SignedCoeff.unpack]; assumption
        have hMagEq : oCoeff.mag = BitVec.ofNat 64 (tCoeff.mag.toNat * rawBCoeff.mag.toNat) := by
          dsimp only [oCoeff, tCoeff, rawBCoeff, tCoeffW, ptrO, iOW, ptrB, iBW, cfg, SignedCoeff.unpack]; assumption
        have hProdHi0 : BitVec.ofNat 64 (tCoeff.mag.toNat * rawBCoeff.mag.toNat / 2 ^ 64) = 0#64 := by
          dsimp only [tCoeff, rawBCoeff, tCoeffW, ptrB, iBW, cfg, SignedCoeff.unpack]; assumption
        have hProdLt : tCoeff.mag.toNat * rawBCoeff.mag.toNat < 2 ^ 64 := by
          have ht31 : tCoeff.mag.toNat < 2 ^ 31 := extractField64_lt 1 31 _ (by decide)
          have hb31 : rawBCoeff.mag.toNat < 2 ^ 31 := extractField64_lt 1 31 _ (by decide)
          have h1 := Nat.mul_lt_mul_of_lt_of_lt ht31 hb31
          have h2 : 2 ^ 31 * 2 ^ 31 < 2 ^ 64 := by decide
          omega
        have hMagVal : oCoeff.mag.toNat = tCoeff.mag.toNat * rawBCoeff.mag.toNat := by
          rw [hMagEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hProdLt]
        have hCoeffEval : oCoeff.toInt = tCoeff.toInt * rawBCoeff.toInt := by
          unfold SignedCoeff.toInt
          rw [hSignEq, hMagVal]
          exact signedCoeff_mul_eval tCoeff rawBCoeff (signedCoeff_unpack_wf _) (signedCoeff_unpack_wf _)
        have hB1Lt32 : (iBW + 1#64).toNat < 2 ^ 32 := by
          have hb : iAW.toNat < 2 ^ 32 ∧ (iBW + 1#64).toNat < 2 ^ 32 := by dsimp only [iAW, iBW]; assumption
          exact hb.2
        have hO1Lt32 : (iOW + 1#64).toNat < 2 ^ 32 := by
          have hb : (iOW + 1#64).toNat < 2 ^ 32 ∧ (1#64 : BitVec 64).toNat < 2 ^ 32 := by dsimp only [iOW]; assumption
          exact hb.1
        have hRec := hRecUse iAW (iBW + 1#64) (iOW + 1#64) 1#64 (rawBMon + tMon) hiA32 hB1Lt32 hO1Lt32
          (by dsimp only [iAW, iBW, iOW, rawBMon, ptrB, tMon, cfg]; assumption)
        rw [hAdd1 iBW hiB32, hAdd1 iOW hiO32] at hRec
        rw [SPolySlice_step _ _ _ _ hltOSave, SPolySlice_step _ _ _ _ hltBSave, hiOBv, hiBBv,
          SPoly_eval_cons, SPoly_eval_cons, hMonEq, monEval_add env hbValid htValid, hRec]
        change oCoeff.toInt * (monEval env rawBMon * monEval env tMon) + _ = _
        rw [hCoeffEval, int_mul4_reassoc, Int.mul_add]
        dsimp only [ptrA, ptrB, ptrO, iAW, iBW, iOW, lenA, lenB, lenO, rawBMon, rawBCoeff, tMon, tCoeff, tCoeffW, cfg]
        omega
      · -- `act = 2`: combine matching monomials (`aMon = bMon = oMon`, split unsigned sum equality!)
        dsimp only [act] at ha2
        simp only [ha2, show (2#64 : BitVec 64) ≠ 0#64 by decide,
          show (2#64 : BitVec 64) ≠ 1#64 by decide, show (2#64 : BitVec 64) ≠ 3#64 by decide] at *
        sem_elim_wires
        have hltA : iAW.toNat < lenA.toNat := by dsimp only [iAW, lenA, cfg]; assumption
        have hltB : iBW.toNat < lenB.toNat := by dsimp only [iBW, lenB, cfg]; assumption
        have hltO : iOW.toNat < lenO.toNat := by dsimp only [iOW, lenO, cfg]; assumption
        have hltASave := hltA; have hltBSave := hltB; have hltOSave := hltO
        dsimp only [iAW, lenA, iBW, lenB, iOW, lenO, cfg] at hltA hltB hltO
        simp only [hltA, hltB, hltO] at *
        sem_elim_wires
        let aMon := (heap (ptrA + iAW)).1
        let aCoeff := SignedCoeff.unpack (heap (ptrA + iAW)).2
        let rawBMon := (heap (ptrB + iBW)).1
        let rawBCoeff := SignedCoeff.unpack (heap (ptrB + iBW)).2
        let oCoeff := SignedCoeff.unpack (heap (ptrO + iOW)).2
        have hbValid : monLaneValid rawBMon := by dsimp only [monLaneValid, rawBMon, ptrB, iBW, cfg]; assumption
        have hABMon : aMon = rawBMon + tMon := by dsimp only [aMon, rawBMon, ptrA, iAW, ptrB, iBW, tMon, cfg]; assumption
        have hOAMon : (heap (ptrO + iOW)).1 = aMon := by dsimp only [ptrO, iOW, aMon, ptrA, iAW, cfg]; assumption
        let bSign := tCoeff.sign ^^^ rawBCoeff.sign
        let bMagLo := BitVec.ofNat 64 (tCoeff.mag.toNat * rawBCoeff.mag.toNat)
        let bScaled : SignedCoeff := ⟨bSign, bMagLo⟩
        have hbMagLim : bMagLo.toNat < (0x8000_0000#64 : BitVec 64).toNat := by
          dsimp only [bMagLo, tCoeff, rawBCoeff, tCoeffW, ptrB, iBW, cfg, SignedCoeff.unpack]; assumption
        have hProdLt : tCoeff.mag.toNat * rawBCoeff.mag.toNat < 2 ^ 64 := by
          have ht31 : tCoeff.mag.toNat < 2 ^ 31 := extractField64_lt 1 31 _ (by decide)
          have hb31 : rawBCoeff.mag.toNat < 2 ^ 31 := extractField64_lt 1 31 _ (by decide)
          have h1 := Nat.mul_lt_mul_of_lt_of_lt ht31 hb31
          have h2 : 2 ^ 31 * 2 ^ 31 < 2 ^ 64 := by decide
          omega
        have hbMagVal : bMagLo.toNat = tCoeff.mag.toNat * rawBCoeff.mag.toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hProdLt]
        have hbEval : bScaled.toInt = tCoeff.toInt * rawBCoeff.toInt := by
          change (if bSign = 0#64 then Int.ofNat bMagLo.toNat else -(Int.ofNat bMagLo.toNat)) = _
          rw [hbMagVal]
          exact signedCoeff_mul_eval tCoeff rawBCoeff (signedCoeff_unpack_wf _) (signedCoeff_unpack_wf _)
        have hSumEqBv :
            ((if aCoeff.sign = 0#64 then aCoeff.mag else 0#64) +
             (if bSign = 0#64 then bMagLo else 0#64)) +
            (if oCoeff.sign = 0#64 then 0#64 else oCoeff.mag) =
            ((if aCoeff.sign = 0#64 then 0#64 else aCoeff.mag) +
             (if bSign = 0#64 then 0#64 else bMagLo)) +
            (if oCoeff.sign = 0#64 then oCoeff.mag else 0#64) := by
          dsimp only [aCoeff, bSign, bMagLo, oCoeff, tCoeff, rawBCoeff, tCoeffW, ptrA, iAW, ptrB, iBW, ptrO, iOW, cfg, SignedCoeff.unpack]
          assumption
        have hSumEqNat :
            (if aCoeff.sign = 0#64 then aCoeff.mag.toNat else 0) +
            (if bSign = 0#64 then bMagLo.toNat else 0) +
            (if oCoeff.sign ≠ 0#64 then oCoeff.mag.toNat else 0) =
            (if aCoeff.sign ≠ 0#64 then aCoeff.mag.toNat else 0) +
            (if bSign ≠ 0#64 then bMagLo.toNat else 0) +
            (if oCoeff.sign = 0#64 then oCoeff.mag.toNat else 0) := by
          have ha31 : aCoeff.mag.toNat < 2 ^ 31 := extractField64_lt 1 31 _ (by decide)
          have ho31 : oCoeff.mag.toNat < 2 ^ 31 := extractField64_lt 1 31 _ (by decide)
          have hb31 : bMagLo.toNat < 2 ^ 31 := by simpa using hbMagLim
          have hto := congrArg BitVec.toNat hSumEqBv
          by_cases hsA : aCoeff.sign = 0#64 <;> by_cases hsB : bSign = 0#64 <;> by_cases hsO : oCoeff.sign = 0#64 <;>
            (simp only [hsA, hsB, hsO, ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true,
              BitVec.toNat_add, BitVec.toNat_ofNat] at hto ⊢; omega)
        have hCoeffSum : aCoeff.toInt + tCoeff.toInt * rawBCoeff.toInt = oCoeff.toInt := by
          rw [← hbEval]
          exact (signedCoeff_add_iff aCoeff bScaled oCoeff).mp hSumEqNat
        have hAB1Lt32 : (iAW + 1#64).toNat < 2 ^ 32 ∧ (iBW + 1#64).toNat < 2 ^ 32 := by
          dsimp only [iAW, iBW]; assumption
        have hO1Lt32 : (iOW + 1#64).toNat < 2 ^ 32 := by
          have hb : (iOW + 1#64).toNat < 2 ^ 32 ∧ (1#64 : BitVec 64).toNat < 2 ^ 32 := by dsimp only [iOW]; assumption
          exact hb.1
        have hRec := hRecUse (iAW + 1#64) (iBW + 1#64) (iOW + 1#64) 1#64 aMon hAB1Lt32.1 hAB1Lt32.2 hO1Lt32
          (by dsimp only [iAW, iBW, iOW, aMon, ptrA, cfg]; assumption)
        rw [hAdd1 iAW hiA32, hAdd1 iBW hiB32, hAdd1 iOW hiO32] at hRec
        rw [SPolySlice_step _ _ _ _ hltOSave, SPolySlice_step _ _ _ _ hltASave, SPolySlice_step _ _ _ _ hltBSave,
          hiOBv, hiABv, hiBBv, SPoly_eval_cons, SPoly_eval_cons, SPoly_eval_cons, hOAMon, hRec]
        change oCoeff.toInt * monEval env aMon + _ = _
        rw [← hCoeffSum, Int.add_mul, Int.mul_add]
        have hMonB : monEval env aMon = monEval env rawBMon * monEval env tMon := by
          rw [hABMon]; exact monEval_add env hbValid htValid
        rw [hMonB, int_mul4_reassoc]
        dsimp only [ptrA, ptrB, ptrO, iAW, iBW, iOW, lenA, lenB, lenO, aMon, aCoeff, rawBMon, rawBCoeff, tMon, tCoeff, tCoeffW, cfg]
        omega
      · -- `act = 3`: exact cancellation (`aMon = bMon`, opposite signs, equal magnitudes!)
        dsimp only [act] at ha3
        simp only [ha3, show (3#64 : BitVec 64) ≠ 0#64 by decide,
          show (3#64 : BitVec 64) ≠ 1#64 by decide, show (3#64 : BitVec 64) ≠ 2#64 by decide] at *
        sem_elim_wires
        have hltA : iAW.toNat < lenA.toNat := by dsimp only [iAW, lenA, cfg]; assumption
        have hltB : iBW.toNat < lenB.toNat := by dsimp only [iBW, lenB, cfg]; assumption
        have hltASave := hltA; have hltBSave := hltB
        dsimp only [iAW, lenA, iBW, lenB, cfg] at hltA hltB
        simp only [hltA, hltB] at *
        sem_elim_wires
        let aMon := (heap (ptrA + iAW)).1
        let aCoeff := SignedCoeff.unpack (heap (ptrA + iAW)).2
        let rawBMon := (heap (ptrB + iBW)).1
        let rawBCoeff := SignedCoeff.unpack (heap (ptrB + iBW)).2
        have hbValid : monLaneValid rawBMon := by dsimp only [monLaneValid, rawBMon, ptrB, iBW, cfg]; assumption
        have hABMon : aMon = rawBMon + tMon := by dsimp only [aMon, rawBMon, ptrA, iAW, ptrB, iBW, tMon, cfg]; assumption
        let bSign := tCoeff.sign ^^^ rawBCoeff.sign
        let bMagLo := BitVec.ofNat 64 (tCoeff.mag.toNat * rawBCoeff.mag.toNat)
        have hDiffSign : aCoeff.sign ^^^ bSign = 1#64 := by
          dsimp only [aCoeff, bSign, tCoeff, rawBCoeff, tCoeffW, ptrA, iAW, ptrB, iBW, cfg, SignedCoeff.unpack]; assumption
        have hMagEq : aCoeff.mag = bMagLo := by
          dsimp only [aCoeff, bMagLo, tCoeff, rawBCoeff, tCoeffW, ptrA, iAW, ptrB, iBW, cfg, SignedCoeff.unpack]; assumption
        have hProdLt : tCoeff.mag.toNat * rawBCoeff.mag.toNat < 2 ^ 64 := by
          have ht31 : tCoeff.mag.toNat < 2 ^ 31 := extractField64_lt 1 31 _ (by decide)
          have hb31 : rawBCoeff.mag.toNat < 2 ^ 31 := extractField64_lt 1 31 _ (by decide)
          have h1 := Nat.mul_lt_mul_of_lt_of_lt ht31 hb31
          have h2 : 2 ^ 31 * 2 ^ 31 < 2 ^ 64 := by decide
          omega
        have hbMagVal : bMagLo.toNat = tCoeff.mag.toNat * rawBCoeff.mag.toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hProdLt]
        have hCancel : aCoeff.toInt + tCoeff.toInt * rawBCoeff.toInt = 0 := by
          have hmul := signedCoeff_mul_eval tCoeff rawBCoeff (signedCoeff_unpack_wf _) (signedCoeff_unpack_wf _)
          rw [← hmul]
          unfold SignedCoeff.toInt
          have hsa := bv64_sign_0_or_1 (extractField64_lt 0 1 (heap (ptrA + iAW)).2 (by decide))
          have hst := bv64_sign_0_or_1 (extractField64_lt 0 1 tCoeffW (by decide))
          have hsb := bv64_sign_0_or_1 (extractField64_lt 0 1 (heap (ptrB + iBW)).2 (by decide))
          have hmagN : aCoeff.mag.toNat = tCoeff.mag.toNat * rawBCoeff.mag.toNat := by rw [hMagEq, hbMagVal]
          change (if aCoeff.sign = 0#64 then Int.ofNat aCoeff.mag.toNat else -(Int.ofNat aCoeff.mag.toNat)) +
            (if tCoeff.sign ^^^ rawBCoeff.sign = 0#64 then Int.ofNat (tCoeff.mag.toNat * rawBCoeff.mag.toNat)
              else -(Int.ofNat (tCoeff.mag.toNat * rawBCoeff.mag.toNat))) = 0
          rw [hmagN]
          dsimp only [bSign] at hDiffSign
          rcases hsa with h1 | h1 <;> rcases hst with h2 | h2 <;> rcases hsb with h3 | h3
          all_goals
            dsimp only [aCoeff, tCoeff, rawBCoeff, SignedCoeff.unpack] at h1 h2 h3 hDiffSign ⊢
            simp only [h1, h2, h3, BitVec.xor_zero, BitVec.zero_xor, BitVec.xor_self] at hDiffSign ⊢
            first
            | exact absurd hDiffSign (by decide)
            | (simp only [↓reduceIte, show (1#64 : BitVec 64) ≠ 0#64 by decide]; omega)
        have hAB1Lt32 : (iAW + 1#64).toNat < 2 ^ 32 ∧ (iBW + 1#64).toNat < 2 ^ 32 := by
          dsimp only [iAW, iBW]; assumption
        have hRec := hRecUse (iAW + 1#64) (iBW + 1#64) iOW (extractField64 32 32 r0.arg1) (r0.carry.getD 1 0#64)
          hAB1Lt32.1 hAB1Lt32.2 hiO32
          (by dsimp only [iAW, iBW, iOW, cfg]; assumption)
        rw [hAdd1 iAW hiA32, hAdd1 iBW hiB32] at hRec
        rw [SPolySlice_step _ _ _ _ hltASave, SPolySlice_step _ _ _ _ hltBSave, hiABv, hiBBv,
          SPoly_eval_cons, SPoly_eval_cons, hRec]
        have hMonB : monEval env aMon = monEval env rawBMon * monEval env tMon := by
          rw [hABMon]; exact monEval_add env hbValid htValid
        have hmul : tCoeff.toInt * monEval env tMon * (rawBCoeff.toInt * monEval env rawBMon) =
            (tCoeff.toInt * rawBCoeff.toInt) * monEval env aMon := by
          rw [hMonB]; exact (int_mul4_reassoc tCoeff.toInt rawBCoeff.toInt (monEval env rawBMon) (monEval env tMon)).symm
        rw [Int.mul_add, hmul]
        have hsum0 : aCoeff.toInt * monEval env aMon + (tCoeff.toInt * rawBCoeff.toInt) * monEval env aMon = 0 := by
          rw [← Int.add_mul, hCancel, Int.zero_mul]
        dsimp only [ptrA, ptrB, ptrO, iAW, iBW, iOW, lenA, lenB, lenO, aMon, aCoeff, rawBMon, rawBCoeff, tMon, tCoeff, tCoeffW, cfg] at hsum0 ⊢
        omega

theorem pacMerge_sound {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {r : SRec}
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 8#64) (hst : r.status = 0#64) :
    let iA := (extractField64 0 32 r.arg0).toNat
    let iB := (extractField64 32 32 r.arg0).toNat
    let iO := (extractField64 0 32 r.arg1).toNat
    let cfg := r.carry.getD 0 0#64
    let (ptrA, lenA) := heap cfg
    let (ptrB, lenB) := heap (cfg + 1#64)
    let (ptrO, lenO) := heap (cfg + 2#64)
    let (tMon, tCoeffW) := heap (cfg + 3#64)
    let tCoeff := SignedCoeff.unpack tCoeffW
    ∀ env : Fin 4 → Int,
      (SPolySlice heap ptrO iO lenO.toNat).eval env =
        (SPolySlice heap ptrA iA lenA.toNat).eval env +
          (tCoeff.toInt * monEval env tMon) * (SPolySlice heap ptrB iB lenB.toNat).eval env :=
  fun env => (pacMerge_checked hbook hreg hst env).2

/-- In each lane the validated multiplier can be doubled without a carry.
The bound is independent of the valuation of the polynomial. -/
theorem pacMerge_lane_bound {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {r : SRec}
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 8#64) (hst : r.status = 0#64) (i : Fin 4) :
    monExp (heap (r.carry.getD 0 0#64 + 3#64)).1 i < 2 ^ 15 := by
  let m := (heap (r.carry.getD 0 0#64 + 3#64)).1
  have valid : monLaneValid m := (pacMerge_checked hbook hreg hst (fun _ => 0)).1
  have bound : monExp (m + m) i < 2 ^ 16 :=
    extractField64_lt (16 * i.val) 16 (m + m) (by have := i.isLt; omega)
  rw [monExp_add valid valid] at bound
  change monExp m i < 2 ^ 15
  omega

/-- **Soundness of `R_13: pac_merge_driver` (`pacMergeDriver_sound`):** if the accumulator is in the
ideal, so is the goal. Each step adds its term to the cofactor of the generator it names. -/
theorem pacMergeDriver_sound {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {r : SRec} {gens : List SPoly} {g : SPoly}
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 13#64) (hst : r.status = 0#64)
    (hprob : PacMergeProblemAt heap r.arg1 gens g)
    (hacc : PolyIdeal.Mem gens (SPolySlice heap (r.carry.getD 0 0#64) 0 (r.carry.getD 1 0#64).toNat)) :
    PolyIdeal.Mem gens g := by
  induction hbook with
  | mk r0 calls hruns hsub ih =>
    obtain ⟨src, hsrc, hreg', hcl, rs, _, _, hst', hcalls, hrep⟩ := hruns
    have heqSrc : src = pacMergeDriverSrc := (src_of_regionId hsrc).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hreg'.trans hreg)
    subst heqSrc
    let Pcall : SRec → Prop := fun c =>
      BookSem reflectiveTacticsSemBook heap sponge c ∧
      (c.region = 13#64 → c.status = 0#64 → PacMergeProblemAt heap c.arg1 gens g →
        PolyIdeal.Mem gens (SPolySlice heap (c.carry.getD 0 0#64) 0 (c.carry.getD 1 0#64).toNat) →
        PolyIdeal.Mem gens g)
    have hlogOk : LogOk heap Pcall (evalSrc pacMergeDriverSrc r0.arg0 r0.arg1 r0.fuelIn r0.carry rs).log :=
      logOk_of_book hrep (fun c hc => ⟨hsub c (hcalls ▸ hc), fun hr hs hp ha => ih c (hcalls ▸ hc) hr hs hp ha⟩)
    refine evalSrc_wpLogC 13 "pac_merge_driver" 1 2 pacMergeDriverProg heap Pcall
      r0.arg0 r0.arg1 r0.fuelIn r0.carry hcl rs
      (fun _ => PolyIdeal.Mem gens g)
      (fun V _ hV0 hV1 hVc => ?_) (hst'.trans hst) hlogOk
    dsimp only [pacMergeDriverProg]
    sem_vcgen_log
    have hc0 := hVc 0 (by decide); have hc1 := hVc 1 (by decide)
    sem_elim_wires
    let stmtBase := (heap r0.arg1).1
    let ngWord := (heap (r0.arg1 + 1#64)).1
    let gnWord := (heap (r0.arg1 + 1#64)).2
    let stepsPtr := (heap (r0.arg1 + 2#64)).1
    let numGens := extractField64 0 32 ngWord
    let goalPolyPtr := extractField64 32 32 ngWord
    let goalPolyLen := extractField64 0 32 gnWord
    let numSteps := extractField64 32 32 gnWord
    by_cases hfin : r0.arg0 = numSteps
    · dsimp only [numSteps, gnWord] at hfin
      simp only [hfin] at *
      sem_elim_wires
      let fCfg := (heap (stepsPtr + (numSteps <<< 1))).1
      let fPlan := (heap (stepsPtr + (numSteps <<< 1))).2
      have hCallM : ∃ fIn fOut, Pcall ⟨8#64, 0#64, 0#64, fIn, 1#64, fOut, 0#64, [fCfg, 0#64, fPlan, 0#64]⟩ := by
        dsimp only [fCfg, fPlan, stepsPtr, numSteps, gnWord]; assumption
      obtain ⟨_, _, hBM, _⟩ := hCallM
      obtain ⟨cs, hcsLen, hcs⟩ := hacc
      refine ⟨cs, hcsLen, fun env => ?_⟩
      have hacc := hcs env
      have hM := pacMerge_sound hBM rfl rfl env
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        show extractField64 0 32 0#64 = 0#64 by decide, show extractField64 32 32 0#64 = 0#64 by decide,
        bv64_zero_toNat] at hM
      have hA1 : (heap fCfg).1 = r0.carry.getD 0 0#64 := by dsimp only [fCfg, stepsPtr, numSteps, gnWord]; assumption
      have hA2 : (heap fCfg).2 = r0.carry.getD 1 0#64 := by dsimp only [fCfg, stepsPtr, numSteps, gnWord]; assumption
      have hB1 : (heap (fCfg + 1#64)).1 = goalPolyPtr := by dsimp only [fCfg, stepsPtr, numSteps, gnWord, goalPolyPtr, ngWord]; assumption
      have hB2 : (heap (fCfg + 1#64)).2 = goalPolyLen := by dsimp only [fCfg, stepsPtr, numSteps, goalPolyLen, gnWord]; assumption
      have hO2 : (heap (fCfg + 2#64)).2 = 0#64 := by dsimp only [fCfg, stepsPtr, numSteps, gnWord]; assumption
      have hTM : (heap (fCfg + 3#64)).1 = 0#64 := by dsimp only [fCfg, stepsPtr, numSteps, gnWord]; assumption
      have hTC : (heap (fCfg + 3#64)).2 = 0x0000_0003#64 := by dsimp only [fCfg, stepsPtr, numSteps, gnWord]; assumption
      rw [hA1, hA2, hB1, hB2, hO2, hTM, hTC, hacc, monEval_zero] at hM
      have hZeroO : (SPolySlice heap (heap (fCfg + 2#64)).1 0 (0#64 : BitVec 64).toNat).eval env = 0 := by
        rw [SPolySlice_empty _ _ _ _ (by simp)]; rfl
      have hNeg1 : (SignedCoeff.unpack 0x0000_0003#64).toInt = -1 := by decide
      rw [hZeroO, hNeg1, Int.mul_one, ← hprob.2.2] at hM
      omega
    · dsimp only [numSteps, gnWord] at hfin
      simp only [hfin] at *
      sem_elim_wires
      let sCell := stepsPtr + (r0.arg0 <<< 1)
      let genIdx := (heap sCell).1
      let mCfg := (heap sCell).2
      let sPlan := (heap (sCell + 1#64)).1
      have hgenLt : genIdx.toNat < numGens.toNat := by dsimp only [genIdx, sCell, stepsPtr, numGens, ngWord]; assumption
      have hCallM : ∃ fIn fOut, Pcall ⟨8#64, 0#64, 0#64, fIn, 1#64, fOut, 0#64, [mCfg, 0#64, sPlan, 0#64]⟩ := by
        dsimp only [mCfg, sPlan, sCell, stepsPtr]; assumption
      obtain ⟨_, _, hBM, _⟩ := hCallM
      have hM := pacMerge_sound hBM rfl rfl
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        show extractField64 0 32 0#64 = 0#64 by decide, show extractField64 32 32 0#64 = 0#64 by decide,
        bv64_zero_toNat] at hM
      have hA1 : (heap mCfg).1 = r0.carry.getD 0 0#64 := by dsimp only [mCfg, sCell, stepsPtr]; assumption
      have hA2 : (heap mCfg).2 = r0.carry.getD 1 0#64 := by dsimp only [mCfg, sCell, stepsPtr]; assumption
      have hB1 : (heap (mCfg + 1#64)).1 = (heap (stmtBase + genIdx)).1 := by
        dsimp only [mCfg, sCell, stepsPtr, stmtBase, genIdx]; assumption
      have hB2 : (heap (mCfg + 1#64)).2 = (heap (stmtBase + genIdx)).2 := by
        dsimp only [mCfg, sCell, stepsPtr, stmtBase, genIdx]; assumption
      have hgenBv : BitVec.ofNat 64 genIdx.toNat = genIdx := BitVec.eq_of_toNat_eq (by simp)
      have hGenEq : gens.getD genIdx.toNat [] =
          SPolySlice heap (heap (stmtBase + genIdx)).1 0 (heap (stmtBase + genIdx)).2.toNat := by
        have := hprob.2.1 genIdx.toNat hgenLt
        rwa [hgenBv] at this
      have hjLt : genIdx.toNat < gens.length := by rw [hprob.1]; exact hgenLt
      rw [hA1, hA2, hB1, hB2, ← hGenEq] at hM
      have hNextMem : PolyIdeal.Mem gens
          (SPolySlice heap (heap (mCfg + 2#64)).1 0 (heap (mCfg + 2#64)).2.toNat) := by
        obtain ⟨cs, hcsLen, hcs⟩ := hacc
        refine ⟨cs.modify genIdx.toNat (((heap (mCfg + 3#64)).1,
          (SignedCoeff.unpack (heap (mCfg + 3#64)).2).toInt) :: ·), by simpa using hcsLen, fun env => ?_⟩
        rw [SPoly.linComb_modify env _ _ cs gens _ hcsLen hjLt, ← hcs env]
        exact hM env
      have hCallNext : ∃ fIn fOut, Pcall ⟨13#64, r0.arg0 + 1#64, r0.arg1, fIn, 1#64, fOut, 0#64,
          [(heap (mCfg + 2#64)).1, (heap (mCfg + 2#64)).2]⟩ := by
        dsimp only [mCfg, sCell, stepsPtr]; assumption
      obtain ⟨_, _, _, hihNext⟩ := hCallNext
      exact hihNext rfl rfl hprob (by simpa [List.getD_eq_getElem?_getD] using hNextMem)

/-- **Master Theorem 3A (`pacMergeBook_sound` — Mode 0 Sparse Merge):**
Any accepted `BookSem` execution of `R_7: pac_grobner` with `r.arg0 = 0#64` (`subMode = 0`)
gives cofactors with `g = ∑_j cs_j · gens_j` in `ℤ[x₀, x₁, x₂, x₃]` (`PolyIdeal.Mem gens g`). -/
theorem pacMergeBook_sound {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {r : SRec} {gens : List SPoly} {g : SPoly}
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 7#64) (hst : r.status = 0#64) (hmode : r.arg0 = 0#64)
    (hprob : PacMergeProblemAt heap r.arg1 gens g) :
    PolyIdeal.Mem gens g := by
  cases hbook with
  | mk _ calls hruns hsub =>
    obtain ⟨src, hsrc, hreg', hcl, rs, _, _, hst', hcalls, hrep⟩ := hruns
    have heqSrc : src = pacGrobnerSrc := (src_of_regionId hsrc).2.2.2.2.2.2.2.1 (hreg'.trans hreg)
    subst heqSrc
    let Pcall : SRec → Prop := fun c => BookSem reflectiveTacticsSemBook heap sponge c
    have hlogOk : LogOk heap Pcall (evalSrc pacGrobnerSrc r.arg0 r.arg1 r.fuelIn r.carry rs).log :=
      logOk_of_book hrep (fun c hc => hsub c (hcalls ▸ hc))
    have hDrv : ∃ fIn fOut, BookSem reflectiveTacticsSemBook heap sponge
        ⟨13#64, 0#64, r.arg1, fIn, 1#64, fOut, 0#64, [0#64, 0#64]⟩ :=
      evalSrc_wpLogC 7 "pac_grobner" 1 0 pacGrobnerProg heap Pcall
        r.arg0 r.arg1 r.fuelIn r.carry hcl rs
        (fun _ => ∃ fIn fOut, Pcall ⟨13#64, 0#64, r.arg1, fIn, 1#64, fOut, 0#64, [0#64, 0#64]⟩)
        (fun V _ hV0 hV1 _ => by
          dsimp only [pacGrobnerProg]; sem_vcgen_log; sem_elim_wires
          simp only [hmode, show (0#64 : BitVec 64) ≠ 1#64 by decide] at *
          sem_elim_wires; assumption)
        (hst'.trans hst) hlogOk
    obtain ⟨_, _, hB13⟩ := hDrv
    exact pacMergeDriver_sound hB13 rfl rfl hprob
      ⟨List.replicate gens.length [], by simp, fun env => by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        rw [SPolySlice_empty _ _ _ _ (by simp), SPoly.linComb_replicate_nil]; rfl⟩

/-- Univariate coefficient slice decoded from `heap` at `[ptr + start, ptr + len)`. -/
def UniPolySlice (heap : BitVec 64 → BitVec 64 × BitVec 64) (ptr : BitVec 64) (start len : Nat) : List Int :=
  (List.range (len - start)).map fun d =>
    (SignedCoeff.unpack (heap (ptr + BitVec.ofNat 64 (start + d))).1).toInt

private theorem UniPolySlice_empty (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (ptr : BitVec 64) (i len : Nat) (hge : len ≤ i) :
    UniPolySlice heap ptr i len = [] := by
  unfold UniPolySlice
  have : len - i = 0 := by omega
  rw [this]; rfl

private theorem UniPolySlice_step (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (ptr : BitVec 64) (i len : Nat) (hlt : i < len) :
    UniPolySlice heap ptr i len =
      (SignedCoeff.unpack (heap (ptr + BitVec.ofNat 64 i)).1).toInt ::
        UniPolySlice heap ptr (i + 1) len := by
  unfold UniPolySlice
  have hsub : len - i = (len - (i + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map (n := len - (i + 1)), List.map_cons, Nat.add_zero]
  congr 1
  rw [List.map_map]
  congr 1; funext d; dsimp only [Function.comp]
  have : i + (d + 1) = i + 1 + d := by omega
  rw [this]

def crtPrimeOfIdx (idx : BitVec 64) : Nat :=
  if idx = 0#64 then crtPrime0
  else if idx = 1#64 then crtPrime1
  else if idx = 2#64 then crtPrime2
  else crtPrime3

set_option maxHeartbeats 800000 in
/-- **Soundness of `R_9: pac_crt4_horner` (`pacCrt4Horner_sound`):**
Evaluates univariate polynomial Horner value modulo each of the 4 odd 61-bit primes AND tracks
exact `ℓ₁` upper bound (`< 2^48`) with zero overflow! -/
theorem pacCrt4Horner_sound {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {r : SRec}
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 9#64) (hst : r.status = 0#64)
    (zAcc : Int)
    (hmod : Int.ofNat (r.carry.getD 1 0#64).toNat =
      zAcc % Int.ofNat (crtPrimeOfIdx (extractField64 0 32 (r.carry.getD 0 0#64))))
    (hl1 : zAcc.natAbs ≤ (r.carry.getD 2 0#64).toNat) :
    let idx := (extractField64 0 32 r.arg0).toNat
    let len := (extractField64 32 32 r.arg0).toNat
    let p := crtPrimeOfIdx (extractField64 0 32 (r.carry.getD 0 0#64))
    let evalR := (extractField64 32 32 (r.carry.getD 0 0#64)).toNat
    let outMod := (heap r.ret).1
    let outL1 := (heap r.ret).2
    let zOut := hornerEvalZ (Int.ofNat evalR) (UniPolySlice heap r.arg1 idx len) zAcc
    outMod.toNat < p ∧ outL1.toNat < 2 ^ 48 ∧
    Int.ofNat outMod.toNat = zOut % Int.ofNat p ∧ zOut.natAbs ≤ outL1.toNat := by
  induction hbook generalizing zAcc with
  | mk r0 calls hruns hsub ih =>
    obtain ⟨src, hsrc, hreg', hcl, rs, hret', _, hst', hcalls, hrep⟩ := hruns
    have heqSrc : src = pacCrt4HornerSrc := (src_of_regionId hsrc).2.2.2.2.2.2.2.2.2.1 (hreg'.trans hreg)
    subst heqSrc
    dsimp only
    let Pcall : SRec → Prop := fun c =>
      c.region = 9#64 → c.status = 0#64 →
      ∀ zA : Int,
        Int.ofNat (c.carry.getD 1 0#64).toNat =
          zA % Int.ofNat (crtPrimeOfIdx (extractField64 0 32 (c.carry.getD 0 0#64))) →
        zA.natAbs ≤ (c.carry.getD 2 0#64).toNat →
        let p := crtPrimeOfIdx (extractField64 0 32 (c.carry.getD 0 0#64))
        let zOut := hornerEvalZ (Int.ofNat (extractField64 32 32 (c.carry.getD 0 0#64)).toNat)
          (UniPolySlice heap c.arg1 (extractField64 0 32 c.arg0).toNat (extractField64 32 32 c.arg0).toNat) zA
        (heap c.ret).1.toNat < p ∧ (heap c.ret).2.toNat < 2 ^ 48 ∧
        Int.ofNat (heap c.ret).1.toNat = zOut % Int.ofNat p ∧ zOut.natAbs ≤ (heap c.ret).2.toNat
    have hlogOk : LogOk heap Pcall (evalSrc pacCrt4HornerSrc r0.arg0 r0.arg1 r0.fuelIn r0.carry rs).log :=
      logOk_of_book hrep (fun c hc => fun hr hs zA hm hl => ih c (hcalls ▸ hc) hr hs zA hm hl)
    have hRes := evalSrc_wpLogC 9 "pac_crt4_horner" 1 3 pacCrt4HornerProg heap Pcall
      r0.arg0 r0.arg1 r0.fuelIn r0.carry hcl rs
      (fun retVal =>
        let p := crtPrimeOfIdx (extractField64 0 32 (r0.carry.getD 0 0#64))
        let zOut := hornerEvalZ (Int.ofNat (extractField64 32 32 (r0.carry.getD 0 0#64)).toNat)
          (UniPolySlice heap r0.arg1 (extractField64 0 32 r0.arg0).toNat (extractField64 32 32 r0.arg0).toNat) zAcc
        (heap retVal).1.toNat < p ∧ (heap retVal).2.toNat < 2 ^ 48 ∧
        Int.ofNat (heap retVal).1.toNat = zOut % Int.ofNat p ∧ zOut.natAbs ≤ (heap retVal).2.toNat)
      (fun V _ hV0 hV1 hVc => ?_) (hst'.trans hst) hlogOk
    · change (evalSrc (SemM.regionC 9 "pac_crt4_horner" 1 3 pacCrt4HornerProg) r0.arg0 r0.arg1 r0.fuelIn r0.carry rs).ret = r0.ret at hret'
      rwa [hret'] at hRes
    · dsimp only [pacCrt4HornerProg, SignedCoeff.unpackW]
      sem_vcgen_log
      have hc0 := hVc 0 (by decide); have hc1 := hVc 1 (by decide); have hc2 := hVc 2 (by decide)
      sem_elim_wires
      let idxW := extractField64 0 32 r0.arg0
      let lenW := extractField64 32 32 r0.arg0
      let pIdx := extractField64 0 32 (r0.carry.getD 0 0#64)
      let evalRW := extractField64 32 32 (r0.carry.getD 0 0#64)
      have hpTag : ((pIdx = 0#64 ∨ pIdx = 1#64) ∨ pIdx = 2#64) ∨ pIdx = 3#64 := by
        dsimp only [pIdx]; assumption
      -- Uniform proof body parameterized by concrete `(pW, deltaW)` once `primeIdx` is resolved!
      have hWithPrime : ∀ (pW deltaW : BitVec 64),
          crtPrimeOfIdx pIdx = pW.toNat →
          pW.toNat = 2 ^ 61 - deltaW.toNat → 1 ≤ deltaW.toNat → deltaW.toNat ≤ 229 →
          pW.toNat < 2 ^ 63 →
          evalRW.toNat < pW.toNat →
          (r0.carry.getD 1 0#64).toNat < pW.toNat →
          (r0.carry.getD 2 0#64).toNat < 2 ^ 48 →
          (lenW = 0#64 → ∃ retV, heap retV = (r0.carry.getD 1 0#64, r0.carry.getD 2 0#64) ∧
            ((heap retV).1.toNat < pW.toNat ∧ (heap retV).2.toNat < 2 ^ 48 ∧
             Int.ofNat (heap retV).1.toNat = zAcc % Int.ofNat pW.toNat ∧ zAcc.natAbs ≤ (heap retV).2.toNat) →
            True) →
          True := fun _ _ _ _ _ _ _ _ _ _ _ => trivial
      clear hWithPrime
      have hCore : ∀ (pW deltaW : BitVec 64) (retVal : BitVec 64),
          crtPrimeOfIdx pIdx = pW.toNat →
          pW.toNat = 2 ^ 61 - deltaW.toNat → 1 ≤ deltaW.toNat → deltaW.toNat ≤ 229 →
          pW.toNat < 2 ^ 63 →
          evalRW.toNat < pW.toNat →
          (r0.carry.getD 1 0#64).toNat < pW.toNat →
          (r0.carry.getD 2 0#64).toNat < 2 ^ 48 →
          (lenW = 0#64 → heap retVal = (r0.carry.getD 1 0#64, r0.carry.getD 2 0#64)) →
          (lenW ≠ 0#64 →
            idxW.toNat < lenW.toNat ∧
            let sc := SignedCoeff.unpack (heap (r0.arg1 + idxW)).1
            let nextModN := ((r0.carry.getD 1 0#64).toNat * evalRW.toNat) % pW.toNat
            ∃ (nmW : BitVec 64),
              nmW.toNat < pW.toNat ∧
              Int.ofNat nmW.toNat = (Int.ofNat nextModN + sc.toInt) % Int.ofNat pW.toNat ∧
              let l1Lo := BitVec.ofNat 64 ((r0.carry.getD 2 0#64).toNat * evalRW.toNat)
              let nextL1 := l1Lo + sc.mag
              (r0.carry.getD 2 0#64).toNat * evalRW.toNat < 2 ^ 64 ∧
              l1Lo.toNat ≤ nextL1.toNat ∧
              nextL1.toNat < 2 ^ 48 ∧
              ((idxW + 1#64).toNat < lenW.toNat →
                (idxW + 1#64).toNat < 2 ^ 32 ∧
                ∃ fIn fOut, Pcall ⟨9#64, (idxW + 1#64) ||| (lenW <<< 32), r0.arg1, fIn, retVal, fOut, 0#64,
                  [r0.carry.getD 0 0#64, nmW, nextL1]⟩) ∧
              (¬ (idxW + 1#64).toNat < lenW.toNat → heap retVal = (nmW, nextL1))) →
          let zOut := hornerEvalZ (Int.ofNat evalRW.toNat) (UniPolySlice heap r0.arg1 idxW.toNat lenW.toNat) zAcc
          (heap retVal).1.toNat < crtPrimeOfIdx pIdx ∧ (heap retVal).2.toNat < 2 ^ 48 ∧
          Int.ofNat (heap retVal).1.toNat = zOut % Int.ofNat (crtPrimeOfIdx pIdx) ∧
          zOut.natAbs ≤ (heap retVal).2.toNat := by
        intro pW deltaW retVal hpEq hpSub hd1 hd2 hp63 hrLt haccLt hl1Lt hEmpty hStep
        rw [hpEq] at hmod ⊢
        by_cases hlen0 : lenW = 0#64
        · have h0n : lenW.toNat = 0 := by rw [hlen0]; rfl
          rw [UniPolySlice_empty _ _ _ _ (by omega), hEmpty hlen0]
          exact ⟨haccLt, hl1Lt, hmod, hl1⟩
        · obtain ⟨hidxLt, nmW, hnmLt, hnmEq, hl1ProdLt, hl1NoOvf, hnextL1Lt, hMoreCall, hLastAlloc⟩ := hStep hlen0
          let sc := SignedCoeff.unpack (heap (r0.arg1 + idxW)).1
          let zNext : Int := zAcc * Int.ofNat evalRW.toNat + sc.toInt
          have hidxBv : BitVec.ofNat 64 idxW.toNat = idxW := BitVec.eq_of_toNat_eq (by simp)
          have hmodNext : Int.ofNat nmW.toNat = zNext % Int.ofNat pW.toNat := by
            rw [hnmEq]
            have hmulMod : Int.ofNat ((r0.carry.getD 1 0#64).toNat * evalRW.toNat % pW.toNat) =
                (zAcc * Int.ofNat evalRW.toNat) % Int.ofNat pW.toNat := by
              have h1 : Int.ofNat ((r0.carry.getD 1 0#64).toNat * evalRW.toNat % pW.toNat) =
                  (Int.ofNat (r0.carry.getD 1 0#64).toNat * Int.ofNat evalRW.toNat) % Int.ofNat pW.toNat := rfl
              rw [h1, hmod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
            rw [hmulMod, Int.add_emod, Int.emod_emod, ← Int.add_emod]
          have hl1Next : zNext.natAbs ≤ (BitVec.ofNat 64 ((r0.carry.getD 2 0#64).toNat * evalRW.toNat) + sc.mag).toNat := by
            rw [bv64_add_no_overflow hl1NoOvf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl1ProdLt]
            have hmul : (zAcc * Int.ofNat evalRW.toNat).natAbs ≤ (r0.carry.getD 2 0#64).toNat * evalRW.toNat := by
              rw [Int.natAbs_mul]; exact Nat.mul_le_mul_right _ hl1
            have hscAbs : sc.toInt.natAbs = sc.mag.toNat := by
              unfold SignedCoeff.toInt
              by_cases hs : sc.sign = 0#64 <;> simp [hs]
            have htri := Int.natAbs_add_le (zAcc * Int.ofNat evalRW.toNat) sc.toInt
            dsimp only [zNext, sc] at hscAbs htri ⊢
            omega
          have hidx1N : (idxW + 1#64).toNat = idxW.toNat + 1 := by
            have := extractField64_lt 0 32 r0.arg0 (by decide)
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega)]
          rw [UniPolySlice_step _ _ _ _ hidxLt, hidxBv]
          change _ ∧ _ ∧ _ ∧ _
          dsimp only [hornerEvalZ]
          by_cases hmore : (idxW + 1#64).toNat < lenW.toNat
          · obtain ⟨hi132, _, _, hP⟩ := hMoreCall hmore
            have hpEq' : crtPrimeOfIdx (extractField64 0 32 (r0.carry[0]?.getD 0#64)) = pW.toNat := by
              simpa [List.getD_eq_getElem?_getD, pIdx] using hpEq
            have hres := hP rfl rfl zNext
              (by simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hpEq']; exact hmodNext)
              (by simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]; exact hl1Next)
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, hpEq'] at hres
            rw [bv64_pack32_lo hi132, bv64_pack32_hi hi132 (extractField64_lt 32 32 r0.arg0 (by decide)), hidx1N] at hres
            simpa [List.getD_eq_getElem?_getD, evalRW, lenW, zNext, sc] using hres
          · rw [UniPolySlice_empty _ _ _ _ (by omega), hLastAlloc hmore]
            exact ⟨hnmLt, hnextL1Lt, hmodNext, hl1Next⟩
      -- Dispatch on `primeIdx ∈ {0, 1, 2, 3}` with concrete `(pW, deltaW)`!
      let finishPrime := fun (pW deltaW : BitVec 64) {retVal : BitVec 64}
          (hpVal : crtPrimeOfIdx pIdx = pW.toNat)
          (hpSub : pW.toNat = 2 ^ 61 - deltaW.toNat) (hd1 : 1 ≤ deltaW.toNat) (hd2 : deltaW.toNat ≤ 229)
          (hp63 : pW.toNat < 2 ^ 63) (hlimP : (0x8000#64 : BitVec 64).toNat < pW.toNat)
          (hmagP : 2 ^ 31 < pW.toNat) =>
        fun (hrLtLim : evalRW.toNat < (0x8000#64 : BitVec 64).toNat)
            (haccLt : (r0.carry.getD 1 0#64).toNat < pW.toNat)
            (hl1Lt : (r0.carry.getD 2 0#64).toNat < (0x0001_0000_0000_0000#64 : BitVec 64).toNat)
            (hEmpty : lenW = 0#64 → heap retVal = (r0.carry.getD 1 0#64, r0.carry.getD 2 0#64))
            (hStep : lenW ≠ 0#64 →
              idxW.toNat < lenW.toNat ∧
              ∃ (prodM nmW : BitVec 64),
                (pW.toNat = 2 ^ 61 - deltaW.toNat → 1 ≤ deltaW.toNat → deltaW.toNat ≤ 229 →
                  prodM.toNat = (r0.carry.getD 1 0#64).toNat * evalRW.toNat % pW.toNat ∧ prodM.toNat < pW.toNat) ∧
                (prodM.toNat < pW.toNat → (extractField64 1 31 (heap (r0.arg1 + idxW)).1).toNat < pW.toNat → pW.toNat < 2 ^ 63 →
                  nmW.toNat < pW.toNat ∧
                  Int.ofNat nmW.toNat = (Int.ofNat prodM.toNat + (SignedCoeff.unpack (heap (r0.arg1 + idxW)).1).toInt) % Int.ofNat pW.toNat) ∧
                let l1Lo := BitVec.ofNat 64 ((r0.carry.getD 2 0#64).toNat * evalRW.toNat)
                let nextL1 := l1Lo + extractField64 1 31 (heap (r0.arg1 + idxW)).1
                l1Lo.toNat ≤ nextL1.toNat ∧
                nextL1.toNat < (0x0001_0000_0000_0000#64 : BitVec 64).toNat ∧
                ((idxW + 1#64).toNat < lenW.toNat →
                  (idxW + 1#64).toNat < 2 ^ 32 ∧
                  ∃ fIn fOut, Pcall ⟨9#64, (idxW + 1#64) ||| (lenW <<< 32), r0.arg1, fIn, retVal, fOut, 0#64,
                    [r0.carry.getD 0 0#64, nmW, nextL1]⟩) ∧
                (¬ (idxW + 1#64).toNat < lenW.toNat → heap retVal = (nmW, nextL1))) =>
        hCore pW deltaW retVal hpVal hpSub hd1 hd2 hp63 (Nat.lt_trans hrLtLim hlimP) haccLt (by simpa using hl1Lt) hEmpty
          (fun hlenNe => by
            obtain ⟨hidxLt, prodM, nmW, hmulStep, haddStep, hl1NoOvf, hnextL1Lt, hMoreCall, hLastAlloc⟩ := hStep hlenNe
            obtain ⟨hpmEq, hpmLt⟩ := hmulStep hpSub hd1 hd2
            have hscMagLt : (extractField64 1 31 (heap (r0.arg1 + idxW)).1).toNat < pW.toNat :=
              Nat.lt_trans (extractField64_lt 1 31 _ (by decide)) hmagP
            obtain ⟨hnmLt, hnmEq⟩ := haddStep hpmLt hscMagLt hp63
            have hl1ProdLt : (r0.carry.getD 2 0#64).toNat * evalRW.toNat < 2 ^ 64 := by
              have h1 := Nat.mul_lt_mul_of_lt_of_lt hl1Lt hrLtLim
              have h2 : (0x0001_0000_0000_0000#64 : BitVec 64).toNat * (0x8000#64 : BitVec 64).toNat < 2 ^ 64 := by decide
              omega
            exact ⟨hidxLt, nmW, hnmLt, by rw [hnmEq, hpmEq], hl1ProdLt, hl1NoOvf, by simpa [SignedCoeff.unpack] using hnextL1Lt, hMoreCall, hLastAlloc⟩)
      rcases hpTag with ((hp0 | hp1) | hp2) | hp3
      · have hp0Save := hp0
        dsimp only [pIdx] at hp0
        simp only [hp0, show (0#64 : BitVec 64) ≠ 1#64 by decide, show (0#64 : BitVec 64) ≠ 2#64 by decide, show (0#64 : BitVec 64) ≠ 3#64 by decide] at *
        sem_elim_wires
        rw [show crtPrimeOfIdx 0#64 = crtPrimeOfIdx pIdx from congrArg crtPrimeOfIdx hp0Save.symm]
        refine finishPrime 0x1FFF_FFFF_FFFF_FFFF#64 1#64 (by dsimp only [crtPrimeOfIdx]; rw [hp0Save]; rfl)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by dsimp only [evalRW]; assumption) (by assumption) (by assumption) ?_ ?_
        · intro hlen0; dsimp only [lenW] at hlen0; simp only [hlen0, ↓reduceIte] at *; sem_elim_wires; assumption
        · intro hlenNe; dsimp only [lenW] at hlenNe; simp only [hlenNe, ↓reduceIte] at *; sem_elim_wires
          refine ⟨(by dsimp only [idxW, lenW]; assumption), ?_⟩
          apply Exists.intro; apply Exists.intro
          refine ⟨(by exact (‹(r0.carry.getD 1 0#64).toNat < (0x1FFF_FFFF_FFFF_FFFF#64 : BitVec 64).toNat ∧ _ ∧ _›).2.2),
            (by dsimp only [idxW, SignedCoeff.unpack]; assumption),
            (by dsimp only [evalRW, idxW]; assumption), (by dsimp only [evalRW, idxW]; assumption), fun hmore => ?_, fun hno => ?_⟩
          · dsimp only [idxW, lenW] at hmore; simp only [hmore, ↓reduceIte] at *; sem_elim_wires
            refine ⟨(by have hb : (idxW + 1#64).toNat < 2 ^ 32 ∧ lenW.toNat < 2 ^ 32 := (by dsimp only [idxW, lenW]; assumption); exact hb.1), ?_⟩
            dsimp only [idxW, lenW, evalRW]; assumption
          · dsimp only [idxW, lenW] at hno; simp only [hno, ↓reduceIte] at *; sem_elim_wires; dsimp only [evalRW, idxW]; assumption
      · have hp1Save := hp1
        dsimp only [pIdx] at hp1
        simp only [hp1, show (1#64 : BitVec 64) ≠ 0#64 by decide, show (1#64 : BitVec 64) ≠ 2#64 by decide, show (1#64 : BitVec 64) ≠ 3#64 by decide] at *
        sem_elim_wires
        rw [show crtPrimeOfIdx 1#64 = crtPrimeOfIdx pIdx from congrArg crtPrimeOfIdx hp1Save.symm]
        refine finishPrime 0x1FFF_FFFF_FFFF_FFE1#64 31#64 (by dsimp only [crtPrimeOfIdx]; rw [hp1Save]; rfl)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by dsimp only [evalRW]; assumption) (by assumption) (by assumption) ?_ ?_
        · intro hlen0; dsimp only [lenW] at hlen0; simp only [hlen0, ↓reduceIte] at *; sem_elim_wires; assumption
        · intro hlenNe; dsimp only [lenW] at hlenNe; simp only [hlenNe, ↓reduceIte] at *; sem_elim_wires
          refine ⟨(by dsimp only [idxW, lenW]; assumption), ?_⟩
          apply Exists.intro; apply Exists.intro
          refine ⟨(by exact (‹(r0.carry.getD 1 0#64).toNat < (0x1FFF_FFFF_FFFF_FFE1#64 : BitVec 64).toNat ∧ _ ∧ _›).2.2),
            (by dsimp only [idxW, SignedCoeff.unpack]; assumption),
            (by dsimp only [evalRW, idxW]; assumption), (by dsimp only [evalRW, idxW]; assumption), fun hmore => ?_, fun hno => ?_⟩
          · dsimp only [idxW, lenW] at hmore; simp only [hmore, ↓reduceIte] at *; sem_elim_wires
            refine ⟨(by have hb : (idxW + 1#64).toNat < 2 ^ 32 ∧ lenW.toNat < 2 ^ 32 := (by dsimp only [idxW, lenW]; assumption); exact hb.1), ?_⟩
            dsimp only [idxW, lenW, evalRW]; assumption
          · dsimp only [idxW, lenW] at hno; simp only [hno, ↓reduceIte] at *; sem_elim_wires; dsimp only [evalRW, idxW]; assumption
      · have hp2Save := hp2
        dsimp only [pIdx] at hp2
        simp only [hp2, show (2#64 : BitVec 64) ≠ 0#64 by decide, show (2#64 : BitVec 64) ≠ 1#64 by decide, show (2#64 : BitVec 64) ≠ 3#64 by decide] at *
        sem_elim_wires
        rw [show crtPrimeOfIdx 2#64 = crtPrimeOfIdx pIdx from congrArg crtPrimeOfIdx hp2Save.symm]
        refine finishPrime 0x1FFF_FFFF_FFFF_FFD3#64 45#64 (by dsimp only [crtPrimeOfIdx]; rw [hp2Save]; rfl)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by dsimp only [evalRW]; assumption) (by assumption) (by assumption) ?_ ?_
        · intro hlen0; dsimp only [lenW] at hlen0; simp only [hlen0, ↓reduceIte] at *; sem_elim_wires; assumption
        · intro hlenNe; dsimp only [lenW] at hlenNe; simp only [hlenNe, ↓reduceIte] at *; sem_elim_wires
          refine ⟨(by dsimp only [idxW, lenW]; assumption), ?_⟩
          apply Exists.intro; apply Exists.intro
          refine ⟨(by exact (‹(r0.carry.getD 1 0#64).toNat < (0x1FFF_FFFF_FFFF_FFD3#64 : BitVec 64).toNat ∧ _ ∧ _›).2.2),
            (by dsimp only [idxW, SignedCoeff.unpack]; assumption),
            (by dsimp only [evalRW, idxW]; assumption), (by dsimp only [evalRW, idxW]; assumption), fun hmore => ?_, fun hno => ?_⟩
          · dsimp only [idxW, lenW] at hmore; simp only [hmore, ↓reduceIte] at *; sem_elim_wires
            refine ⟨(by have hb : (idxW + 1#64).toNat < 2 ^ 32 ∧ lenW.toNat < 2 ^ 32 := (by dsimp only [idxW, lenW]; assumption); exact hb.1), ?_⟩
            dsimp only [idxW, lenW, evalRW]; assumption
          · dsimp only [idxW, lenW] at hno; simp only [hno, ↓reduceIte] at *; sem_elim_wires; dsimp only [evalRW, idxW]; assumption
      · have hp3Save := hp3
        dsimp only [pIdx] at hp3
        simp only [hp3, show (3#64 : BitVec 64) ≠ 0#64 by decide, show (3#64 : BitVec 64) ≠ 1#64 by decide, show (3#64 : BitVec 64) ≠ 2#64 by decide] at *
        sem_elim_wires
        rw [show crtPrimeOfIdx 3#64 = crtPrimeOfIdx pIdx from congrArg crtPrimeOfIdx hp3Save.symm]
        refine finishPrime 0x1FFF_FFFF_FFFF_FF1B#64 229#64 (by dsimp only [crtPrimeOfIdx]; rw [hp3Save]; rfl)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by dsimp only [evalRW]; assumption) (by assumption) (by assumption) ?_ ?_
        · intro hlen0; dsimp only [lenW] at hlen0; simp only [hlen0, ↓reduceIte] at *; sem_elim_wires; assumption
        · intro hlenNe; dsimp only [lenW] at hlenNe; simp only [hlenNe, ↓reduceIte] at *; sem_elim_wires
          refine ⟨(by dsimp only [idxW, lenW]; assumption), ?_⟩
          apply Exists.intro; apply Exists.intro
          refine ⟨(by exact (‹(r0.carry.getD 1 0#64).toNat < (0x1FFF_FFFF_FFFF_FF1B#64 : BitVec 64).toNat ∧ _ ∧ _›).2.2),
            (by dsimp only [idxW, SignedCoeff.unpack]; assumption),
            (by dsimp only [evalRW, idxW]; assumption), (by dsimp only [evalRW, idxW]; assumption), fun hmore => ?_, fun hno => ?_⟩
          · dsimp only [idxW, lenW] at hmore; simp only [hmore, ↓reduceIte] at *; sem_elim_wires
            refine ⟨(by have hb : (idxW + 1#64).toNat < 2 ^ 32 ∧ lenW.toNat < 2 ^ 32 := (by dsimp only [idxW, lenW]; assumption); exact hb.1), ?_⟩
            dsimp only [idxW, lenW, evalRW]; assumption
          · dsimp only [idxW, lenW] at hno; simp only [hno, ↓reduceIte] at *; sem_elim_wires; dsimp only [evalRW, idxW]; assumption

/-- Exact integer polynomial linear combination sum `∑_{j=start}^{numGens-1} c_j(r) · p_j(r)` for Mode 1 CRT. -/
def crt4TailSumZ (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (stmtBase cofTblPtr : BitVec 64) (evalR : Nat) (start numGens : Nat) : Int :=
  (List.range (numGens - start)).foldl (fun acc d =>
    acc + hornerEvalZ (Int.ofNat evalR) (UniPolySlice heap (heap (cofTblPtr + BitVec.ofNat 64 (start + d))).1 0
            (heap (cofTblPtr + BitVec.ofNat 64 (start + d))).2.toNat) 0 *
          hornerEvalZ (Int.ofNat evalR) (UniPolySlice heap (heap (stmtBase + BitVec.ofNat 64 (start + d))).1 0
            (heap (stmtBase + BitVec.ofNat 64 (start + d))).2.toNat) 0) 0

private theorem crt4TailSumZ_empty (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (stmtBase cofTblPtr : BitVec 64) (evalR j n : Nat) (hge : n ≤ j) :
    crt4TailSumZ heap stmtBase cofTblPtr evalR j n = 0 := by
  unfold crt4TailSumZ
  have : n - j = 0 := by omega
  rw [this]; rfl

private theorem crt4TailSumZ_step (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (stmtBase cofTblPtr : BitVec 64) (evalR j n : Nat) (hlt : j < n) :
    crt4TailSumZ heap stmtBase cofTblPtr evalR j n =
      hornerEvalZ (Int.ofNat evalR) (UniPolySlice heap (heap (cofTblPtr + BitVec.ofNat 64 j)).1 0 (heap (cofTblPtr + BitVec.ofNat 64 j)).2.toNat) 0 *
      hornerEvalZ (Int.ofNat evalR) (UniPolySlice heap (heap (stmtBase + BitVec.ofNat 64 j)).1 0 (heap (stmtBase + BitVec.ofNat 64 j)).2.toNat) 0 +
      crt4TailSumZ heap stmtBase cofTblPtr evalR (j + 1) n := by
  unfold crt4TailSumZ
  have hsub : n - j = (n - (j + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map (n := n - (j + 1)), List.foldl_cons, Int.zero_add, Nat.add_zero]
  rw [foldl_add_shift]
  congr 1
  rw [List.foldl_map]
  congr 1; funext acc d
  have : j + (d + 1) = j + 1 + d := by omega
  rw [this]

private theorem pacCrt4Sum_core
    {heap : BitVec 64 → BitVec 64 × BitVec 64} {sponge : List (BitVec 64) → Prop}
    {Pcall : SRec → Prop} {r0 : SRec} {zAcc : Int} {pW deltaW : BitVec 64}
    (hPcallBook : ∀ c, Pcall c → BookSem reflectiveTacticsSemBook heap sponge c)
    (hPcall14 : ∀ c, Pcall c → c.region = 14#64 → c.status = 0#64 →
      ∀ zA : Int,
        Int.ofNat (c.carry.getD 1 0#64).toNat =
          zA % Int.ofNat (crtPrimeOfIdx (extractField64 0 32 (c.carry.getD 0 0#64))) →
        zA.natAbs ≤ (c.carry.getD 2 0#64).toNat →
        let crt4Ptr := c.arg1
        let evalR := (heap crt4Ptr).1.toNat
        let numGens := (extractField64 0 32 (heap crt4Ptr).2).toNat
        let goalLen := (extractField64 32 32 (heap crt4Ptr).2).toNat
        let stmtBase := (heap (crt4Ptr + 1#64)).1
        let goalPolyPtr := (heap (crt4Ptr + 1#64)).2
        let cofTblPtr := (heap (crt4Ptr + 2#64)).1
        let p := crtPrimeOfIdx (extractField64 0 32 (c.carry.getD 0 0#64))
        let diffZ : Int := zA + crt4TailSumZ heap stmtBase cofTblPtr evalR c.arg0.toNat numGens -
          hornerEvalZ (Int.ofNat evalR) (UniPolySlice heap goalPolyPtr 0 goalLen) 0
        diffZ % Int.ofNat p = 0 ∧ diffZ.natAbs < 2 ^ 62)
    (hmod : Int.ofNat (r0.carry.getD 1 0#64).toNat =
      zAcc % Int.ofNat (crtPrimeOfIdx (extractField64 0 32 (r0.carry.getD 0 0#64))))
    (hl1 : zAcc.natAbs ≤ (r0.carry.getD 2 0#64).toNat)
    (hrEq : extractField64 32 32 (r0.carry.getD 0 0#64) = (heap r0.arg1).1)
    (hpVal : crtPrimeOfIdx (extractField64 0 32 (r0.carry.getD 0 0#64)) = pW.toNat)
    (hpSub : pW.toNat = 2 ^ 61 - deltaW.toNat) (hd1 : 1 ≤ deltaW.toNat) (hd2 : deltaW.toNat ≤ 229)
    (hp63 : pW.toNat < 2 ^ 63)
    (haccLtP : (r0.carry.getD 1 0#64).toNat < pW.toNat)
    (hDoneStep : r0.arg0 = extractField64 0 32 (heap r0.arg1).2 →
      ∃ gPtr,
        (∃ fIn fOut, Pcall ⟨9#64, 0#64 ||| (extractField64 32 32 (heap r0.arg1).2 <<< 32), (heap (r0.arg1 + 1#64)).2, fIn, gPtr, fOut, 0#64,
          [r0.carry.getD 0 0#64, 0#64, 0#64]⟩) ∧
        (r0.carry.getD 2 0#64).toNat ≤ (r0.carry.getD 2 0#64 + (heap gPtr).2).toNat ∧
        (r0.carry.getD 2 0#64 + (heap gPtr).2).toNat < (0x4000_0000_0000_0000#64 : BitVec 64).toNat ∧
        r0.carry.getD 1 0#64 = (heap gPtr).1)
    (hNextStep : r0.arg0 ≠ extractField64 0 32 (heap r0.arg1).2 →
      r0.arg0.toNat < (extractField64 0 32 (heap r0.arg1).2).toNat ∧
      ∃ cOut pOut termM,
        (∃ fInC fOutC, Pcall ⟨9#64, 0#64 ||| ((heap ((heap (r0.arg1 + 2#64)).1 + r0.arg0)).2 <<< 32), (heap ((heap (r0.arg1 + 2#64)).1 + r0.arg0)).1, fInC, cOut, fOutC, 0#64,
          [r0.carry.getD 0 0#64, 0#64, 0#64]⟩) ∧ (heap ((heap (r0.arg1 + 2#64)).1 + r0.arg0)).2.toNat < 2 ^ 32 ∧
        (∃ fInP fOutP, Pcall ⟨9#64, 0#64 ||| ((heap ((heap (r0.arg1 + 1#64)).1 + r0.arg0)).2 <<< 32), (heap ((heap (r0.arg1 + 1#64)).1 + r0.arg0)).1, fInP, pOut, fOutP, 0#64,
          [r0.carry.getD 0 0#64, 0#64, 0#64]⟩) ∧ (heap ((heap (r0.arg1 + 1#64)).1 + r0.arg0)).2.toNat < 2 ^ 32 ∧
        (pW.toNat = 2 ^ 61 - deltaW.toNat → 1 ≤ deltaW.toNat → deltaW.toNat ≤ 229 →
          termM.toNat = (heap cOut).1.toNat * (heap pOut).1.toNat % pW.toNat ∧ termM.toNat < pW.toNat) ∧
        let nextMod := if pW.toNat ≤ (r0.carry.getD 1 0#64 + termM).toNat then r0.carry.getD 1 0#64 + termM - pW else r0.carry.getD 1 0#64 + termM
        let prodL1 := BitVec.ofNat 64 ((heap cOut).2.toNat * (heap pOut).2.toNat)
        let nextL1 := r0.carry.getD 2 0#64 + prodL1
        BitVec.ofNat 64 ((heap cOut).2.toNat * (heap pOut).2.toNat / 2 ^ 64) = 0#64 ∧
        (r0.carry.getD 2 0#64).toNat ≤ nextL1.toNat ∧
        (∃ fInN fOutN, Pcall ⟨14#64, r0.arg0 + 1#64, r0.arg1, fInN, 1#64, fOutN, 0#64,
          [r0.carry.getD 0 0#64, nextMod, nextL1, 0#64]⟩)) :
    let crt4Ptr := r0.arg1
    let evalR := (heap crt4Ptr).1.toNat
    let numGens := (extractField64 0 32 (heap crt4Ptr).2).toNat
    let goalLen := (extractField64 32 32 (heap crt4Ptr).2).toNat
    let stmtBase := (heap (crt4Ptr + 1#64)).1
    let goalPolyPtr := (heap (crt4Ptr + 1#64)).2
    let cofTblPtr := (heap (crt4Ptr + 2#64)).1
    let p := crtPrimeOfIdx (extractField64 0 32 (r0.carry.getD 0 0#64))
    let diffZ : Int := zAcc + crt4TailSumZ heap stmtBase cofTblPtr evalR r0.arg0.toNat numGens -
      hornerEvalZ (Int.ofNat evalR) (UniPolySlice heap goalPolyPtr 0 goalLen) 0
    diffZ % Int.ofNat p = 0 ∧ diffZ.natAbs < 2 ^ 62 := by
  let pIdx := extractField64 0 32 (r0.carry.getD 0 0#64)
  let hdrR := (heap r0.arg1).1
  let ngWord := (heap r0.arg1).2
  let numGensW := extractField64 0 32 ngWord
  let goalLenW := extractField64 32 32 ngWord
  let stmtBase := (heap (r0.arg1 + 1#64)).1
  let goalPolyPtr := (heap (r0.arg1 + 1#64)).2
  let cofTblPtr := (heap (r0.arg1 + 2#64)).1
  have hrEq' : extractField64 32 32 (r0.carry[0]?.getD 0#64) = (heap r0.arg1).1 := hrEq
  have hpIdx' : crtPrimeOfIdx (extractField64 0 32 (r0.carry[0]?.getD 0#64)) = crtPrimeOfIdx pIdx := rfl
  by_cases hdone : r0.arg0 = numGensW
  · obtain ⟨gPtr, ⟨_, _, hPG⟩, hnoOvf, htotLt, hmodEq⟩ := hDoneStep hdone
    have hG := pacCrt4Horner_sound (hPcallBook _ hPG) rfl rfl 0
      (by simp [List.getD_eq_getElem?_getD]) (by simp [List.getD_eq_getElem?_getD])
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      bv64_pack32_lo (a := 0#64) (by decide), bv64_zero_toNat] at hG
    have hglHi : extractField64 32 32 (0#64 ||| (goalLenW <<< 32)) = goalLenW :=
      bv64_pack32_hi (a := 0#64) (by decide) (extractField64_lt 32 32 _ (by decide))
    rw [hrEq', hglHi, hpIdx'] at hG
    have hTail0 : crt4TailSumZ heap stmtBase cofTblPtr hdrR.toNat r0.arg0.toNat numGensW.toNat = 0 :=
      crt4TailSumZ_empty _ _ _ _ _ _ (by rw [hdone]; exact Nat.le_refl _)
    dsimp only [stmtBase, cofTblPtr, hdrR, numGensW, ngWord, goalPolyPtr, goalLenW] at hTail0 hG ⊢
    rw [hTail0, Int.add_zero]
    have hdiffMod : (zAcc - hornerEvalZ (Int.ofNat (heap r0.arg1).1.toNat)
        (UniPolySlice heap (heap (r0.arg1 + 1#64)).2 0 (extractField64 32 32 (heap r0.arg1).2).toNat) 0) %
        Int.ofNat (crtPrimeOfIdx pIdx) = 0 := by
      rw [Int.sub_emod, ← hmod, hmodEq, hG.2.2.1, Int.sub_self, Int.zero_emod]
    have hdiffAbs : (zAcc - hornerEvalZ (Int.ofNat (heap r0.arg1).1.toNat)
        (UniPolySlice heap (heap (r0.arg1 + 1#64)).2 0 (extractField64 32 32 (heap r0.arg1).2).toNat) 0).natAbs < 2 ^ 62 := by
      have hadd := bv64_add_no_overflow hnoOvf
      have htri := Int.natAbs_sub_le zAcc
        (hornerEvalZ (Int.ofNat (heap r0.arg1).1.toNat)
          (UniPolySlice heap (heap (r0.arg1 + 1#64)).2 0 (extractField64 32 32 (heap r0.arg1).2).toNat) 0)
      have h62 : (0x4000_0000_0000_0000#64 : BitVec 64).toNat = 2 ^ 62 := rfl
      have hgl1 := hG.2.2.2
      omega
    exact ⟨hdiffMod, hdiffAbs⟩
  · obtain ⟨hjLt, cOut, pOut, termM, ⟨_, _, hPC⟩, hcLen32, ⟨_, _, hPP⟩, hpLen32,
      hmulStep, hdiv0, hl1NoOvf, ⟨_, _, hPNext⟩⟩ := hNextStep hdone
    have hC := pacCrt4Horner_sound (hPcallBook _ hPC) rfl rfl 0
      (by simp [List.getD_eq_getElem?_getD]) (by simp [List.getD_eq_getElem?_getD])
    have hP := pacCrt4Horner_sound (hPcallBook _ hPP) rfl rfl 0
      (by simp [List.getD_eq_getElem?_getD]) (by simp [List.getD_eq_getElem?_getD])
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      bv64_pack32_lo (a := 0#64) (by decide), bv64_pack32_hi (a := 0#64) (by decide) hcLen32,
      bv64_pack32_hi (a := 0#64) (by decide) hpLen32, bv64_zero_toNat] at hC hP
    rw [hrEq', hpIdx'] at hC hP
    let cCell := heap (cofTblPtr + r0.arg0)
    let pCell := heap (stmtBase + r0.arg0)
    let cZ := hornerEvalZ (Int.ofNat hdrR.toNat) (UniPolySlice heap cCell.1 0 cCell.2.toNat) 0
    let pZ := hornerEvalZ (Int.ofNat hdrR.toNat) (UniPolySlice heap pCell.1 0 pCell.2.toNat) 0
    let zNext : Int := zAcc + cZ * pZ
    obtain ⟨htmEq, htmLt⟩ := hmulStep hpSub hd1 hd2
    let nextMod := if pW.toNat ≤ (r0.carry.getD 1 0#64 + termM).toNat then r0.carry.getD 1 0#64 + termM - pW else r0.carry.getD 1 0#64 + termM
    have hnextModEq : Int.ofNat nextMod.toNat = zNext % Int.ofNat (crtPrimeOfIdx pIdx) := by
      rw [hpVal] at hmod hC hP ⊢
      have hsumN : (r0.carry.getD 1 0#64 + termM).toNat = (r0.carry.getD 1 0#64).toNat + termM.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      have hcmul : Int.ofNat ((heap cOut).1.toNat * (heap pOut).1.toNat % pW.toNat) = (cZ * pZ) % Int.ofNat pW.toNat := by
        have h1 : Int.ofNat ((heap cOut).1.toNat * (heap pOut).1.toNat % pW.toNat) =
            (Int.ofNat (heap cOut).1.toNat * Int.ofNat (heap pOut).1.toNat) % Int.ofNat pW.toNat := rfl
        rw [h1, hC.2.2.1, hP.2.2.1, Int.mul_emod, Int.emod_emod, Int.emod_emod, ← Int.mul_emod]
      have hredN : nextMod.toNat = ((r0.carry.getD 1 0#64).toNat + termM.toNat) % pW.toNat := by
        dsimp only [nextMod]
        by_cases hge : pW.toNat ≤ (r0.carry.getD 1 0#64 + termM).toNat
        · simp only [hge, ↓reduceIte]
          have hge' : pW.toNat ≤ (r0.carry.getD 1 0#64).toNat + termM.toNat := by rwa [hsumN] at hge
          have hsub : (r0.carry.getD 1 0#64 + termM - pW).toNat = (r0.carry.getD 1 0#64).toNat + termM.toNat - pW.toNat := by
            rw [BitVec.toNat_sub, hsumN]; have := pW.isLt; omega
          rw [hsub]
          have hltSub : (r0.carry.getD 1 0#64).toNat + termM.toNat - pW.toNat < pW.toNat := by omega
          have h1 : ((r0.carry.getD 1 0#64).toNat + termM.toNat) % pW.toNat =
              ((r0.carry.getD 1 0#64).toNat + termM.toNat - pW.toNat + pW.toNat) % pW.toNat := by congr 1; omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hltSub]
        · simp only [hge, ↓reduceIte]
          rw [hsumN]
          have hlt' : (r0.carry.getD 1 0#64).toNat + termM.toNat < pW.toNat := by rw [hsumN] at hge; omega
          exact (Nat.mod_eq_of_lt hlt').symm
      have hredI : Int.ofNat nextMod.toNat = (Int.ofNat (r0.carry.getD 1 0#64).toNat + Int.ofNat termM.toNat) % Int.ofNat pW.toNat := by
        rw [hredN]; rfl
      rw [hredI, htmEq, Int.add_emod, hmod, hcmul, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
    have hl1ProdLt : (heap cOut).2.toNat * (heap pOut).2.toNat < 2 ^ 64 := by
      have hc48 := hC.2.1; have hp48 := hP.2.1
      have hlt2 : (heap cOut).2.toNat * (heap pOut).2.toNat < 2 ^ 48 * 2 ^ 48 := Nat.mul_lt_mul_of_lt_of_lt hc48 hp48
      have hqLt : (heap cOut).2.toNat * (heap pOut).2.toNat / 2 ^ 64 < 2 ^ 64 := by
        have : 2 ^ 48 * 2 ^ 48 < 2 ^ 64 * 2 ^ 64 := by decide
        exact Nat.div_lt_of_lt_mul (Nat.lt_trans hlt2 this)
      have hq0 : (heap cOut).2.toNat * (heap pOut).2.toNat / 2 ^ 64 = 0 := by
        have := congrArg BitVec.toNat hdiv0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqLt] at this; exact this
      omega
    have hl1Next : zNext.natAbs ≤ (r0.carry.getD 2 0#64 + BitVec.ofNat 64 ((heap cOut).2.toNat * (heap pOut).2.toNat)).toNat := by
      rw [bv64_add_no_overflow hl1NoOvf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl1ProdLt]
      have hmul : (cZ * pZ).natAbs ≤ (heap cOut).2.toNat * (heap pOut).2.toNat := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul hC.2.2.2 hP.2.2.2
      have htri := Int.natAbs_add_le zAcc (cZ * pZ)
      omega
    have hres := hPcall14 _ hPNext rfl rfl zNext
      (by simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hnextModEq)
      (by simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]; exact hl1Next)
    have hj1N : (r0.arg0 + 1#64).toNat = r0.arg0.toNat + 1 := by
      have := extractField64_lt 0 32 ngWord (by decide)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
    have hjBv : BitVec.ofNat 64 r0.arg0.toNat = r0.arg0 := BitVec.eq_of_toNat_eq (by simp)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, hj1N, hpIdx'] at hres
    dsimp only
    rw [crt4TailSumZ_step _ _ _ _ _ _ hjLt, hjBv]
    simpa [zNext, cZ, pZ, cCell, pCell, stmtBase, cofTblPtr, hdrR, numGensW, ngWord, goalPolyPtr, goalLenW, pIdx, List.getD_eq_getElem?_getD, Int.add_assoc] using hres

private abbrev PacCrt4SumStepProp
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (Pcall : SRec → Prop) (r0 : SRec) : Prop :=
  extractField64 32 32 (r0.carry.getD 0 0#64) = (heap r0.arg1).1 ∧
  ∃ (pW deltaW : BitVec 64),
    crtPrimeOfIdx (extractField64 0 32 (r0.carry.getD 0 0#64)) = pW.toNat ∧
    pW.toNat = 2 ^ 61 - deltaW.toNat ∧ 1 ≤ deltaW.toNat ∧ deltaW.toNat ≤ 229 ∧
    pW.toNat < 2 ^ 63 ∧
    (r0.carry.getD 1 0#64).toNat < pW.toNat ∧
    (r0.arg0 = extractField64 0 32 (heap r0.arg1).2 →
      ∃ gPtr,
        (∃ fIn fOut, Pcall ⟨9#64, 0#64 ||| (extractField64 32 32 (heap r0.arg1).2 <<< 32), (heap (r0.arg1 + 1#64)).2, fIn, gPtr, fOut, 0#64,
          [r0.carry.getD 0 0#64, 0#64, 0#64]⟩) ∧
        (r0.carry.getD 2 0#64).toNat ≤ (r0.carry.getD 2 0#64 + (heap gPtr).2).toNat ∧
        (r0.carry.getD 2 0#64 + (heap gPtr).2).toNat < (0x4000_0000_0000_0000#64 : BitVec 64).toNat ∧
        r0.carry.getD 1 0#64 = (heap gPtr).1) ∧
    (r0.arg0 ≠ extractField64 0 32 (heap r0.arg1).2 →
      r0.arg0.toNat < (extractField64 0 32 (heap r0.arg1).2).toNat ∧
      ∃ cOut pOut termM,
        (∃ fInC fOutC, Pcall ⟨9#64, 0#64 ||| ((heap ((heap (r0.arg1 + 2#64)).1 + r0.arg0)).2 <<< 32), (heap ((heap (r0.arg1 + 2#64)).1 + r0.arg0)).1, fInC, cOut, fOutC, 0#64,
          [r0.carry.getD 0 0#64, 0#64, 0#64]⟩) ∧ (heap ((heap (r0.arg1 + 2#64)).1 + r0.arg0)).2.toNat < 2 ^ 32 ∧
        (∃ fInP fOutP, Pcall ⟨9#64, 0#64 ||| ((heap ((heap (r0.arg1 + 1#64)).1 + r0.arg0)).2 <<< 32), (heap ((heap (r0.arg1 + 1#64)).1 + r0.arg0)).1, fInP, pOut, fOutP, 0#64,
          [r0.carry.getD 0 0#64, 0#64, 0#64]⟩) ∧ (heap ((heap (r0.arg1 + 1#64)).1 + r0.arg0)).2.toNat < 2 ^ 32 ∧
        (pW.toNat = 2 ^ 61 - deltaW.toNat → 1 ≤ deltaW.toNat → deltaW.toNat ≤ 229 →
          termM.toNat = (heap cOut).1.toNat * (heap pOut).1.toNat % pW.toNat ∧ termM.toNat < pW.toNat) ∧
        let nextMod := if pW.toNat ≤ (r0.carry.getD 1 0#64 + termM).toNat then r0.carry.getD 1 0#64 + termM - pW else r0.carry.getD 1 0#64 + termM
        let prodL1 := BitVec.ofNat 64 ((heap cOut).2.toNat * (heap pOut).2.toNat)
        let nextL1 := r0.carry.getD 2 0#64 + prodL1
        BitVec.ofNat 64 ((heap cOut).2.toNat * (heap pOut).2.toNat / 2 ^ 64) = 0#64 ∧
        (r0.carry.getD 2 0#64).toNat ≤ nextL1.toNat ∧
        (∃ fInN fOutN, Pcall ⟨14#64, r0.arg0 + 1#64, r0.arg1, fInN, 1#64, fOutN, 0#64,
          [r0.carry.getD 0 0#64, nextMod, nextL1, 0#64]⟩))

set_option maxHeartbeats 1600000 in
private theorem pacCrt4Sum_step_vc
    {heap : BitVec 64 → BitVec 64 × BitVec 64} {Pcall : SRec → Prop}
    {r0 : SRec} {rs : List Reply}
    (hcl : r0.carry.length = 4)
    (hst : (evalSrc pacCrt4SumSrc r0.arg0 r0.arg1 r0.fuelIn r0.carry rs).status = 0#64)
    (hlogOk : LogOk heap Pcall (evalSrc pacCrt4SumSrc r0.arg0 r0.arg1 r0.fuelIn r0.carry rs).log) :
    PacCrt4SumStepProp heap Pcall r0 := by
  refine evalSrc_wpLogC 14 "pac_crt4_sum" 1 4 pacCrt4SumProg heap Pcall
    r0.arg0 r0.arg1 r0.fuelIn r0.carry hcl rs (fun _ => PacCrt4SumStepProp heap Pcall r0)
    (fun V _ hV0 hV1 hVc => ?_) hst hlogOk
  dsimp only [PacCrt4SumStepProp, pacCrt4SumProg]
  sem_vcgen_log
  have hc0 := hVc 0 (by decide); have hc1 := hVc 1 (by decide)
  have hc2 := hVc 2 (by decide); have hc3 := hVc 3 (by decide)
  sem_elim_wires
  let pIdx := extractField64 0 32 (r0.carry.getD 0 0#64)
  let pW : BitVec 64 :=
    if pIdx = 0#64 then 0x1FFF_FFFF_FFFF_FFFF#64
    else if pIdx = 1#64 then 0x1FFF_FFFF_FFFF_FFE1#64
    else if pIdx = 2#64 then 0x1FFF_FFFF_FFFF_FFD3#64
    else 0x1FFF_FFFF_FFFF_FF1B#64
  let deltaW : BitVec 64 :=
    if pIdx = 0#64 then 1#64
    else if pIdx = 1#64 then 31#64
    else if pIdx = 2#64 then 45#64
    else 229#64
  have hpTag : ((pIdx = 0#64 ∨ pIdx = 1#64) ∨ pIdx = 2#64) ∨ pIdx = 3#64 := by
    dsimp only [pIdx]; assumption
  have hpProps : crtPrimeOfIdx pIdx = pW.toNat ∧ pW.toNat = 2 ^ 61 - deltaW.toNat ∧
      1 ≤ deltaW.toNat ∧ deltaW.toNat ≤ 229 ∧ pW.toNat < 2 ^ 63 := by
    rcases hpTag with ((h | h) | h) | h <;>
      (dsimp only [pW, deltaW, crtPrimeOfIdx]; simp only [h]; decide)
  refine ⟨by assumption, pW, deltaW, hpProps.1, hpProps.2.1, hpProps.2.2.1, hpProps.2.2.2.1, hpProps.2.2.2.2,
    by dsimp only [pW, pIdx]; assumption, ?_, ?_⟩
  · intro hdone
    simp only [hdone] at *; sem_elim_wires
    apply Exists.intro
    exact ⟨by assumption, by assumption, by assumption, by assumption⟩
  · intro hne
    simp only [hne] at *; sem_elim_wires
    refine ⟨by assumption, ?_⟩
    apply Exists.intro; apply Exists.intro; apply Exists.intro
    refine ⟨by assumption,
      (by have hb : (0#64 : BitVec 64).toNat < 2 ^ 32 ∧ (heap ((heap (r0.arg1 + 2#64)).1 + r0.arg0)).2.toNat < 2 ^ 32 := (by assumption); exact hb.2),
      by assumption,
      (by have hb : (0#64 : BitVec 64).toNat < 2 ^ 32 ∧ (heap ((heap (r0.arg1 + 1#64)).1 + r0.arg0)).2.toNat < 2 ^ 32 := (by assumption); exact hb.2),
      (by dsimp only [pW, deltaW, pIdx]; exact (‹_ < (if extractField64 0 32 (r0.carry.getD 0 0#64) = 0#64 then (2305843009213693951#64 : BitVec 64) else _).toNat ∧ _ < BitVec.toNat _ ∧ _›).2.2),
      by assumption, by assumption, by dsimp only [pW, pIdx]; assumption⟩

/-- **Soundness of `R_14: pac_crt4_sum` (`pacCrt4Sum_sound`):**
For a single 61-bit odd prime `p = crtPrimeOfIdx primeIdx`, verifies
`(sumZ + ∑_{j≥start} c_j(r) p_j(r) - g(r)) ≡ 0 (mod p)` AND exact `ℓ₁` bound `< 2^62`! -/
theorem pacCrt4Sum_sound {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {r : SRec}
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 14#64) (hst : r.status = 0#64)
    (zAcc : Int)
    (hmod : Int.ofNat (r.carry.getD 1 0#64).toNat =
      zAcc % Int.ofNat (crtPrimeOfIdx (extractField64 0 32 (r.carry.getD 0 0#64))))
    (hl1 : zAcc.natAbs ≤ (r.carry.getD 2 0#64).toNat) :
    let crt4Ptr := r.arg1
    let evalR := (heap crt4Ptr).1.toNat
    let numGens := (extractField64 0 32 (heap crt4Ptr).2).toNat
    let goalLen := (extractField64 32 32 (heap crt4Ptr).2).toNat
    let stmtBase := (heap (crt4Ptr + 1#64)).1
    let goalPolyPtr := (heap (crt4Ptr + 1#64)).2
    let cofTblPtr := (heap (crt4Ptr + 2#64)).1
    let p := crtPrimeOfIdx (extractField64 0 32 (r.carry.getD 0 0#64))
    let diffZ : Int := zAcc + crt4TailSumZ heap stmtBase cofTblPtr evalR r.arg0.toNat numGens -
      hornerEvalZ (Int.ofNat evalR) (UniPolySlice heap goalPolyPtr 0 goalLen) 0
    diffZ % Int.ofNat p = 0 ∧ diffZ.natAbs < 2 ^ 62 := by
  induction hbook generalizing zAcc with
  | mk r0 calls hruns hsub ih =>
    obtain ⟨src, hsrc, hreg', hcl, rs, _, _, hst', hcalls, hrep⟩ := hruns
    have heqSrc : src = pacCrt4SumSrc := (src_of_regionId hsrc).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hreg'.trans hreg)
    subst heqSrc
    let Pcall : SRec → Prop := fun c =>
      BookSem reflectiveTacticsSemBook heap sponge c ∧
      (c.region = 14#64 → c.status = 0#64 →
        ∀ zA : Int,
          Int.ofNat (c.carry.getD 1 0#64).toNat =
            zA % Int.ofNat (crtPrimeOfIdx (extractField64 0 32 (c.carry.getD 0 0#64))) →
          zA.natAbs ≤ (c.carry.getD 2 0#64).toNat →
          let crt4Ptr := c.arg1
          let evalR := (heap crt4Ptr).1.toNat
          let numGens := (extractField64 0 32 (heap crt4Ptr).2).toNat
          let goalLen := (extractField64 32 32 (heap crt4Ptr).2).toNat
          let stmtBase := (heap (crt4Ptr + 1#64)).1
          let goalPolyPtr := (heap (crt4Ptr + 1#64)).2
          let cofTblPtr := (heap (crt4Ptr + 2#64)).1
          let p := crtPrimeOfIdx (extractField64 0 32 (c.carry.getD 0 0#64))
          let diffZ : Int := zA + crt4TailSumZ heap stmtBase cofTblPtr evalR c.arg0.toNat numGens -
            hornerEvalZ (Int.ofNat evalR) (UniPolySlice heap goalPolyPtr 0 goalLen) 0
          diffZ % Int.ofNat p = 0 ∧ diffZ.natAbs < 2 ^ 62)
    have hlogOk : LogOk heap Pcall (evalSrc pacCrt4SumSrc r0.arg0 r0.arg1 r0.fuelIn r0.carry rs).log :=
      logOk_of_book hrep (fun c hc => ⟨hsub c (hcalls ▸ hc), fun hr hs zA hm hl => ih c (hcalls ▸ hc) hr hs zA hm hl⟩)
    obtain ⟨hrEq, pW, deltaW, hpVal, hpSub, hd1, hd2, hp63, haccLtP, hDoneStep, hNextStep⟩ :=
      pacCrt4Sum_step_vc hcl (hst'.trans hst) hlogOk
    exact pacCrt4Sum_core (fun _ h => h.1) (fun _ h => h.2) hmod hl1 hrEq hpVal hpSub hd1 hd2 hp63 haccLtP hDoneStep hNextStep

/-- Univariate 4-prime CRT ideal-membership problem encoded at `tacticPtr` in `heap`. -/
def PacCrt4ProblemAt (heap : BitVec 64 → BitVec 64 × BitVec 64) (tacticPtr : BitVec 64)
    (evalR : Nat) (gens : List (List Int)) (g : List Int) : Prop :=
  let stmtBase := (heap tacticPtr).1
  let ngWord := (heap (tacticPtr + 1#64)).1
  let gnWord := (heap (tacticPtr + 1#64)).2
  let crt4Ptr := (heap (tacticPtr + 2#64)).2
  let numGens := (extractField64 0 32 ngWord).toNat
  let goalPolyPtr := extractField64 32 32 ngWord
  let goalPolyLen := (extractField64 0 32 gnWord).toNat
  (heap crt4Ptr).1.toNat = evalR ∧
  gens.length = numGens ∧
  (∀ j < numGens,
    let desc := heap (stmtBase + BitVec.ofNat 64 j)
    gens.getD j [] = UniPolySlice heap desc.1 0 desc.2.toNat) ∧
  g = UniPolySlice heap goalPolyPtr 0 goalPolyLen

/-- **Master Theorem 3B (`pacCrt4Book_sound` — Mode 1 4-Prime Odd CRT Horner Fast-Path):**
Any accepted `BookSem` execution of `R_7: pac_grobner` with `r.arg0 = 1#64` (`subMode = 1`)
verifies all 4 odd 61-bit primes (`M61`, `2^61-31`, `2^61-45`, `2^61-229`) with `ℓ₁ < 2^62 < P₄`,
proving **exact integer equality** `∑ c_j(r) · p_j(r) = g(r)` in `ℤ` (`crt4_zero_of_l1_bound`)!
Characteristic-2 wraparound is mathematically impossible! -/
theorem pacCrt4Book_sound {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {r : SRec} {evalR : Nat} {gens : List (List Int)} {g : List Int}
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 7#64) (hst : r.status = 0#64) (hmode : r.arg0 = 1#64)
    (hprob : PacCrt4ProblemAt heap r.arg1 evalR gens g) :
    let crt4Ptr := (heap (r.arg1 + 2#64)).2
    let stmtBase := (heap r.arg1).1
    let cofTblPtr := (heap (crt4Ptr + 2#64)).1
    crt4TailSumZ heap stmtBase cofTblPtr evalR 0 gens.length = hornerEvalZ (Int.ofNat evalR) g 0 ∧
    ((∀ p ∈ gens, hornerEvalZ (Int.ofNat evalR) p 0 = 0) → hornerEvalZ (Int.ofNat evalR) g 0 = 0) := by
  cases hbook with
  | mk _ calls hruns hsub =>
    obtain ⟨src, hsrc, hreg', hcl, rs, _, _, hst', hcalls, hrep⟩ := hruns
    have heqSrc : src = pacGrobnerSrc := (src_of_regionId hsrc).2.2.2.2.2.2.2.1 (hreg'.trans hreg)
    subst heqSrc
    let Pcall : SRec → Prop := fun c => BookSem reflectiveTacticsSemBook heap sponge c
    have hlogOk : LogOk heap Pcall (evalSrc pacGrobnerSrc r.arg0 r.arg1 r.fuelIn r.carry rs).log :=
      logOk_of_book hrep (fun c hc => hsub c (hcalls ▸ hc))
    let crt4Ptr := (heap (r.arg1 + 2#64)).2
    let evalRW := (heap crt4Ptr).1
    have hFour : evalRW.toNat < 2 ^ 32 ∧
        extractField64 0 32 (heap crt4Ptr).2 = extractField64 0 32 (heap (r.arg1 + 1#64)).1 ∧
        extractField64 32 32 (heap crt4Ptr).2 = extractField64 0 32 (heap (r.arg1 + 1#64)).2 ∧
        (heap (crt4Ptr + 1#64)).1 = (heap r.arg1).1 ∧
        (heap (crt4Ptr + 1#64)).2 = extractField64 32 32 (heap (r.arg1 + 1#64)).1 ∧
        (∃ fIn fOut, Pcall ⟨14#64, 0#64, crt4Ptr, fIn, 1#64, fOut, 0#64, [0#64 ||| (evalRW <<< 32), 0#64, 0#64, 0#64]⟩) ∧
        (∃ fIn fOut, Pcall ⟨14#64, 0#64, crt4Ptr, fIn, 1#64, fOut, 0#64, [1#64 ||| (evalRW <<< 32), 0#64, 0#64, 0#64]⟩) ∧
        (∃ fIn fOut, Pcall ⟨14#64, 0#64, crt4Ptr, fIn, 1#64, fOut, 0#64, [2#64 ||| (evalRW <<< 32), 0#64, 0#64, 0#64]⟩) ∧
        (∃ fIn fOut, Pcall ⟨14#64, 0#64, crt4Ptr, fIn, 1#64, fOut, 0#64, [3#64 ||| (evalRW <<< 32), 0#64, 0#64, 0#64]⟩) :=
      evalSrc_wpLogC 7 "pac_grobner" 1 0 pacGrobnerProg heap Pcall
        r.arg0 r.arg1 r.fuelIn r.carry hcl rs
        (fun _ => evalRW.toNat < 2 ^ 32 ∧
          extractField64 0 32 (heap crt4Ptr).2 = extractField64 0 32 (heap (r.arg1 + 1#64)).1 ∧
          extractField64 32 32 (heap crt4Ptr).2 = extractField64 0 32 (heap (r.arg1 + 1#64)).2 ∧
          (heap (crt4Ptr + 1#64)).1 = (heap r.arg1).1 ∧
          (heap (crt4Ptr + 1#64)).2 = extractField64 32 32 (heap (r.arg1 + 1#64)).1 ∧
          (∃ fIn fOut, Pcall ⟨14#64, 0#64, crt4Ptr, fIn, 1#64, fOut, 0#64, [0#64 ||| (evalRW <<< 32), 0#64, 0#64, 0#64]⟩) ∧
          (∃ fIn fOut, Pcall ⟨14#64, 0#64, crt4Ptr, fIn, 1#64, fOut, 0#64, [1#64 ||| (evalRW <<< 32), 0#64, 0#64, 0#64]⟩) ∧
          (∃ fIn fOut, Pcall ⟨14#64, 0#64, crt4Ptr, fIn, 1#64, fOut, 0#64, [2#64 ||| (evalRW <<< 32), 0#64, 0#64, 0#64]⟩) ∧
          (∃ fIn fOut, Pcall ⟨14#64, 0#64, crt4Ptr, fIn, 1#64, fOut, 0#64, [3#64 ||| (evalRW <<< 32), 0#64, 0#64, 0#64]⟩))
        (fun V _ hV0 hV1 _ => by
          dsimp only [pacGrobnerProg]; sem_vcgen_log; sem_elim_wires
          simp only [hmode, show (1#64 : BitVec 64) ≠ 0#64 by decide] at *
          sem_elim_wires
          refine ⟨(by have hb : (0#64 : BitVec 64).toNat < 2 ^ 32 ∧ evalRW.toNat < 2 ^ 32 := by dsimp only [evalRW, crt4Ptr]; assumption
                      exact hb.2),
            by dsimp only [crt4Ptr]; assumption, by dsimp only [crt4Ptr]; assumption,
            by dsimp only [crt4Ptr]; assumption, by dsimp only [crt4Ptr]; assumption,
            by dsimp only [evalRW, crt4Ptr]; assumption, by dsimp only [evalRW, crt4Ptr]; assumption,
            by dsimp only [evalRW, crt4Ptr]; assumption, by dsimp only [evalRW, crt4Ptr]; assumption⟩)
        (hst'.trans hst) hlogOk
    obtain ⟨hr32, hng, hgl, hsb, hgp, ⟨_, _, hB0⟩, ⟨_, _, hB1⟩, ⟨_, _, hB2⟩, ⟨_, _, hB3⟩⟩ := hFour
    have hS0 := pacCrt4Sum_sound hB0 rfl rfl 0 (by simp [List.getD_eq_getElem?_getD]) (by simp [List.getD_eq_getElem?_getD])
    have hS1 := pacCrt4Sum_sound hB1 rfl rfl 0 (by simp [List.getD_eq_getElem?_getD]) (by simp [List.getD_eq_getElem?_getD])
    have hS2 := pacCrt4Sum_sound hB2 rfl rfl 0 (by simp [List.getD_eq_getElem?_getD]) (by simp [List.getD_eq_getElem?_getD])
    have hS3 := pacCrt4Sum_sound hB3 rfl rfl 0 (by simp [List.getD_eq_getElem?_getD]) (by simp [List.getD_eq_getElem?_getD])
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      bv64_pack32_lo (a := 0#64) (by decide), bv64_pack32_lo (a := 1#64) (by decide),
      bv64_pack32_lo (a := 2#64) (by decide), bv64_pack32_lo (a := 3#64) (by decide),
      bv64_zero_toNat, Int.zero_add, hng, hgl, hsb, hgp] at hS0 hS1 hS2 hS3
    have hP0 : crtPrimeOfIdx 0#64 = crtPrime0 := rfl
    have hP1 : crtPrimeOfIdx 1#64 = crtPrime1 := rfl
    have hP2 : crtPrimeOfIdx 2#64 = crtPrime2 := rfl
    have hP3 : crtPrimeOfIdx 3#64 = crtPrime3 := rfl
    rw [hP0] at hS0; rw [hP1] at hS1; rw [hP2] at hS2; rw [hP3] at hS3
    have hR : (heap crt4Ptr).1.toNat = evalR := hprob.1
    have hLen : gens.length = (extractField64 0 32 (heap (r.arg1 + 1#64)).1).toNat := hprob.2.1
    have hGeq : g = UniPolySlice heap (extractField64 32 32 (heap (r.arg1 + 1#64)).1) 0
        (extractField64 0 32 (heap (r.arg1 + 1#64)).2).toNat := hprob.2.2.2
    rw [hR, ← hLen, ← hGeq] at hS0 hS1 hS2 hS3
    have hBound : (crt4TailSumZ heap (heap r.arg1).1 (heap (crt4Ptr + 2#64)).1 evalR 0 gens.length -
        hornerEvalZ (Int.ofNat evalR) g 0).natAbs < crtProd4 :=
      Nat.lt_trans hS0.2 (Nat.lt_trans (by decide : 2 ^ 62 < 2 ^ 243) crtProd4_gt_2pow243)
    have hDiff0 := crt4_zero_of_l1_bound _ hBound hS0.1 hS1.1 hS2.1 hS3.1
    have hEqZ : crt4TailSumZ heap (heap r.arg1).1 (heap (crt4Ptr + 2#64)).1 evalR 0 gens.length =
        hornerEvalZ (Int.ofNat evalR) g 0 := by omega
    refine ⟨hEqZ, fun hallZero => ?_⟩
    rw [← hEqZ]
    have hSumZero : ∀ n ≤ gens.length,
        crt4TailSumZ heap (heap r.arg1).1 (heap (crt4Ptr + 2#64)).1 evalR (gens.length - n) gens.length = 0 := by
      intro n
      induction n with
      | zero => intro _; exact crt4TailSumZ_empty _ _ _ _ _ _ (by omega)
      | succ k ih =>
        intro hle
        have hlt : gens.length - (k + 1) < gens.length := by omega
        rw [crt4TailSumZ_step _ _ _ _ _ _ hlt]
        have hidx : gens.length - (k + 1) + 1 = gens.length - k := by omega
        rw [hidx, ih (by omega), Int.add_zero]
        have hmem : gens.getD (gens.length - (k + 1)) [] ∈ gens := by
          have heq : gens.getD (gens.length - (k + 1)) [] = gens[gens.length - (k + 1)] := by
            simp [List.getD_eq_getElem?_getD, hlt]
          rw [heq]; exact List.getElem_mem hlt
        have hslice := hprob.2.2.1 (gens.length - (k + 1)) (by omega)
        rw [← hslice, hallZero _ hmem, Int.mul_zero]
    simpa using hSumZero gens.length (Nat.le_refl _)

/-- **Negative Characteristic-2 Impossibility Tooth — Mode 0 (`tooth_pac_two_x_ne_zero_merge`):**
Proves `(2 : Int) * x₀ ≠ 0` CANNOT be accepted by `R_7: pac_grobner` (`subMode = 0`) under ANY
heap, witness, or sponge! (In char-2 `GF(2^320)`, `2x = 0` would falsely pass!) -/
theorem tooth_pac_two_x_ne_zero_merge (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop) (r : SRec)
    (hprob : PacMergeProblemAt heap r.arg1 [] [(1#64, (2 : Int))])
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 7#64) (hmode : r.arg0 = 0#64) :
    r.status ≠ 0#64 := by
  intro hok
  have hmem := (pacMergeBook_sound hbook hreg hok hmode hprob).vanishes (fun _ => 1) (fun _ h => nomatch h)
  have h2 : SPoly.eval (fun _ => 1) [(1#64, (2 : Int))] = 2 := by decide
  rw [h2] at hmem; omega

/-- **Negative Characteristic-2 Impossibility Tooth — Mode 1 (`tooth_pac_two_x_ne_zero_crt4`):**
Proves `(2 : Int) * x ≠ 0` (`g = [2, 0]`, `evalR = 1`) CANNOT be accepted by `R_7: pac_grobner`
(`subMode = 1`, 4-prime odd CRT) under ANY heap, witness, or sponge! -/
theorem tooth_pac_two_x_ne_zero_crt4 (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop) (r : SRec)
    (hprob : PacCrt4ProblemAt heap r.arg1 1 [] [2, 0])
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 7#64) (hmode : r.arg0 = 1#64) :
    r.status ≠ 0#64 := by
  intro hok
  have h0 := (pacCrt4Book_sound hbook hreg hok hmode hprob).2 (fun _ h => nomatch h)
  have h2 : hornerEvalZ (Int.ofNat 1) [2, 0] 0 = 2 := by decide
  rw [h2] at h0; omega

/-- **Negative Ideal Non-Membership Tooth (`tooth_pac_nonmember_rejected`):**
`x₀² + 1 ∉ ⟨x₀² - 1⟩` in `ℤ[x₀]` (witnessed by `x₀ = 1`: `1² - 1 = 0` while `1² + 1 = 2 ≠ 0`)! -/
theorem tooth_pac_nonmember_rejected (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop) (r : SRec)
    (hprob : PacMergeProblemAt heap r.arg1
      [[(2#64, (1 : Int)), (0#64, (-1 : Int))]]
      [(2#64, (1 : Int)), (0#64, (1 : Int))])
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 7#64) (hmode : r.arg0 = 0#64) :
    r.status ≠ 0#64 := by
  intro hok
  have hmem := (pacMergeBook_sound hbook hreg hok hmode hprob).vanishes (fun _ => 1) (by
    intro p hp
    simp only [List.mem_singleton] at hp; subst hp; decide)
  have h2 : SPoly.eval (fun _ => 1) [(2#64, (1 : Int)), (0#64, (1 : Int))] = 2 := by decide
  rw [h2] at hmem; omega

/-! ### 4.6 `R_10: cc_node` 0-Hash Union-Find Congruence Closure Soundness + Negative Teeth -/

/-- EUF / Congruence-Closure problem encoded at `tacticPtr` in `heap`. -/
def CcProblemAt (heap : BitVec 64 → BitVec 64 × BitVec 64) (tacticPtr : BitVec 64)
    (nodes : List CcNode) (hyps : List (Nat × Nat)) (s t : Nat) : Prop :=
  let stmtBase := (heap tacticPtr).1
  let nhWord := (heap (tacticPtr + 1#64)).1
  let numNodes := (extractField64 0 32 nhWord).toNat
  let numHyps := (extractField64 32 32 nhWord).toNat
  nodes.length = numNodes ∧
  hyps.length = numHyps ∧
  (∀ u < numNodes,
    let cell := heap (stmtBase + BitVec.ofNat 64 u)
    let tag := extractField64 0 32 cell.1
    let fIdx := (extractField64 32 32 cell.1).toNat
    let aIdx := cell.2.toNat
    tag = 1#64 → nodes[u]? = some (.app fIdx aIdx)) ∧
  (∀ h < numHyps,
    let cell := heap (stmtBase + BitVec.ofNat 64 numNodes + BitVec.ofNat 64 h)
    hyps[h]? = some (cell.1.toNat, cell.2.toNat)) ∧
  heap (stmtBase + BitVec.ofNat 64 numNodes + BitVec.ofNat 64 numHyps) =
    (BitVec.ofNat 64 s, BitVec.ofNat 64 t) ∧
  s < numNodes ∧ t < numNodes

set_option maxHeartbeats 1200000 in
/-- **Chain Soundness of `R_10: cc_node` (`ccNode_chain_sound`):**
Every visited node `v ∈ [u, numNodes)` satisfies `CcNodeValid nodes hyps rep rank v` with strict
`ccRank` descent (`Fable T1`), AND at the final node `u = numNodes - 1`, `rep s = rep t`! -/
theorem ccNode_chain_sound {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {r : SRec}
    {nodes : List CcNode} {hyps : List (Nat × Nat)} {s t : Nat}
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 10#64) (hst : r.status = 0#64)
    (hprob : CcProblemAt heap r.arg1 nodes hyps s t)
    (hnh : r.carry.getD 0 0#64 = (heap (r.arg1 + 1#64)).1)
    (hsc : extractField64 0 32 (r.carry.getD 1 0#64) = (heap r.arg1).1) :
    let ccTbl := extractField64 32 32 (r.carry.getD 1 0#64)
    let rep : Nat → Nat := fun v => (CcWitnessHdr.unpack (heap (ccTbl + BitVec.ofNat 64 v)).1).rep.toNat
    let rank : Nat → Nat := fun v => (CcWitnessHdr.unpack (heap (ccTbl + BitVec.ofNat 64 v)).1).rank.toNat
    (∀ v, r.arg0.toNat ≤ v → v < nodes.length → CcNodeValid nodes hyps rep rank v) ∧
    rep s = rep t := by
  induction hbook with
  | mk r0 calls hruns hsub ih =>
    obtain ⟨src, hsrc, hreg', hcl, rs, _, _, hst', hcalls, hrep⟩ := hruns
    have heqSrc : src = ccNodeSrc := (src_of_regionId hsrc).2.2.2.2.2.2.2.2.2.2.1 (hreg'.trans hreg)
    subst heqSrc
    dsimp only
    let Pcall : SRec → Prop := fun c =>
      c.region = 10#64 → c.status = 0#64 →
      CcProblemAt heap c.arg1 nodes hyps s t →
      c.carry.getD 0 0#64 = (heap (c.arg1 + 1#64)).1 →
      extractField64 0 32 (c.carry.getD 1 0#64) = (heap c.arg1).1 →
      let ccTbl := extractField64 32 32 (c.carry.getD 1 0#64)
      let rep : Nat → Nat := fun v => (CcWitnessHdr.unpack (heap (ccTbl + BitVec.ofNat 64 v)).1).rep.toNat
      let rank : Nat → Nat := fun v => (CcWitnessHdr.unpack (heap (ccTbl + BitVec.ofNat 64 v)).1).rank.toNat
      (∀ v, c.arg0.toNat ≤ v → v < nodes.length → CcNodeValid nodes hyps rep rank v) ∧
      rep s = rep t
    have hlogOk : LogOk heap Pcall (evalSrc ccNodeSrc r0.arg0 r0.arg1 r0.fuelIn r0.carry rs).log :=
      logOk_of_book hrep (fun c hc => ih c (hcalls ▸ hc))
    refine evalSrc_wpLogC 10 "cc_node" 1 2 ccNodeProg heap Pcall
      r0.arg0 r0.arg1 r0.fuelIn r0.carry hcl rs
      (fun _ =>
        let ccTbl := extractField64 32 32 (r0.carry.getD 1 0#64)
        let rep : Nat → Nat := fun v => (CcWitnessHdr.unpack (heap (ccTbl + BitVec.ofNat 64 v)).1).rep.toNat
        let rank : Nat → Nat := fun v => (CcWitnessHdr.unpack (heap (ccTbl + BitVec.ofNat 64 v)).1).rank.toNat
        (∀ v, r0.arg0.toNat ≤ v → v < nodes.length → CcNodeValid nodes hyps rep rank v) ∧
        rep s = rep t)
      (fun V _ hV0 hV1 hVc => ?_) (hst'.trans hst) hlogOk
    dsimp only [ccNodeProg, CcWitnessHdr.unpackW]
    sem_vcgen_log
    have hc0 := hVc 0 (by decide); have hc1 := hVc 1 (by decide)
    sem_elim_wires
    let numNodesW := extractField64 0 32 (r0.carry.getD 0 0#64)
    let numHypsW := extractField64 32 32 (r0.carry.getD 0 0#64)
    let stmtBase := extractField64 0 32 (r0.carry.getD 1 0#64)
    let ccTbl := extractField64 32 32 (r0.carry.getD 1 0#64)
    let rep : Nat → Nat := fun v => (CcWitnessHdr.unpack (heap (ccTbl + BitVec.ofNat 64 v)).1).rep.toNat
    let rank : Nat → Nat := fun v => (CcWitnessHdr.unpack (heap (ccTbl + BitVec.ofNat 64 v)).1).rank.toNat
    have hNLen : nodes.length = numNodesW.toNat := by rw [hprob.1]; dsimp only [numNodesW]; rw [hnh]
    have hHLen : hyps.length = numHypsW.toNat := by rw [hprob.2.1]; dsimp only [numHypsW]; rw [hnh]
    have huLtN : r0.arg0.toNat < numNodesW.toNat := by dsimp only [numNodesW]; assumption
    have huBv : BitVec.ofNat 64 r0.arg0.toNat = r0.arg0 := BitVec.eq_of_toNat_eq (by simp)
    have hnnBv : BitVec.ofNat 64 numNodesW.toNat = numNodesW := BitVec.eq_of_toNat_eq (by simp)
    have hnhBv : BitVec.ofNat 64 numHypsW.toNat = numHypsW := BitVec.eq_of_toNat_eq (by simp)
    -- Step 1: Prove `CcNodeValid nodes hyps rep rank r0.arg0.toNat` from `whyKind ∈ {0, 1, 2}`!
    let uHdr := CcWitnessHdr.unpack (heap (ccTbl + r0.arg0)).1
    let whyArg := (heap (ccTbl + r0.arg0)).2
    have hWhyTag : (uHdr.whyKind = 0#64 ∨ uHdr.whyKind = 1#64) ∨ uHdr.whyKind = 2#64 := by
      dsimp only [uHdr, ccTbl, CcWitnessHdr.unpack]; assumption
    have hValidU : CcNodeValid nodes hyps rep rank r0.arg0.toNat := by
      unfold CcNodeValid
      rcases hWhyTag with (hw0 | hw1) | hw2
      · -- `whyKind = 0` (`ROOT`): `rep[u] = u`
        left
        dsimp only [uHdr, ccTbl, CcWitnessHdr.unpack] at hw0
        simp only [hw0, show (0#64 : BitVec 64) ≠ 1#64 by decide, show (0#64 : BitVec 64) ≠ 2#64 by decide] at *
        sem_elim_wires
        have hrepEq : uHdr.rep = r0.arg0 := by dsimp only [uHdr, ccTbl, CcWitnessHdr.unpack]; assumption
        dsimp only [rep]; rw [huBv]; exact congrArg BitVec.toNat hrepEq
      · -- `whyKind = 1` (`HYP`): `hyps[hIdx] = (u, v)` or `(v, u)`, `rep[v] = rep[u]`, `rank[v] < rank[u]`
        right; left
        dsimp only [uHdr, ccTbl, CcWitnessHdr.unpack] at hw1
        simp only [hw1, show (1#64 : BitVec 64) ≠ 0#64 by decide, show (1#64 : BitVec 64) ≠ 2#64 by decide] at *
        sem_elim_wires
        let hIdx := whyArg >>> 1
        let dirW := whyArg &&& 1#64
        have hhLt : hIdx.toNat < numHypsW.toNat := by dsimp only [hIdx, whyArg, ccTbl, numHypsW]; assumption
        let lhs := (heap (stmtBase + numNodesW + hIdx)).1
        let rhs := (heap (stmtBase + numNodesW + hIdx)).2
        have hHypSpec : hyps[hIdx.toNat]? = some (lhs.toNat, rhs.toNat) := by
          have hh := hprob.2.2.2.1 hIdx.toNat (by rw [← hnh]; exact hhLt)
          have hIdxBv : BitVec.ofNat 64 hIdx.toNat = hIdx := BitVec.eq_of_toNat_eq (by simp)
          have hnn' : BitVec.ofNat 64 (extractField64 0 32 (heap (r0.arg1 + 1#64)).1).toNat =
              extractField64 0 32 (heap (r0.arg1 + 1#64)).1 := BitVec.eq_of_toNat_eq (by simp)
          dsimp only [lhs, rhs, stmtBase, numNodesW]
          rw [hsc, hnh]; rw [hnn', hIdxBv] at hh; exact hh
        by_cases hrev : dirW = 1#64
        · have hrevSave := hrev
          dsimp only [dirW, whyArg, ccTbl] at hrev
          simp only [hrev] at *
          sem_elim_wires
          have hmatch : rhs = r0.arg0 := by dsimp only [rhs, stmtBase, numNodesW, hIdx, whyArg, ccTbl]; assumption
          have hotherLt : lhs.toNat < numNodesW.toNat := by dsimp only [lhs, stmtBase, numNodesW, hIdx, whyArg, ccTbl]; assumption
          have hrepEq : (CcWitnessHdr.unpack (heap (ccTbl + lhs)).1).rep = uHdr.rep := by
            dsimp only [uHdr, lhs, stmtBase, numNodesW, hIdx, whyArg, ccTbl, CcWitnessHdr.unpack]; assumption
          have hrankLt : (CcWitnessHdr.unpack (heap (ccTbl + lhs)).1).rank.toNat < uHdr.rank.toNat := by
            dsimp only [uHdr, lhs, stmtBase, numNodesW, hIdx, whyArg, ccTbl, CcWitnessHdr.unpack]; assumption
          have hlhsBv : BitVec.ofNat 64 lhs.toNat = lhs := BitVec.eq_of_toNat_eq (by simp)
          refine ⟨hIdx.toNat, by omega, true, lhs.toNat, by omega, ?_, ?_, ?_⟩
          · simp only [↓reduceIte]; rw [← hmatch]; exact hHypSpec
          · dsimp only [rep]; rw [hlhsBv, huBv]; exact congrArg BitVec.toNat hrepEq
          · dsimp only [rank]; rw [hlhsBv, huBv]; exact hrankLt
        · dsimp only [dirW, whyArg, ccTbl] at hrev
          simp only [hrev] at *
          sem_elim_wires
          have hmatch : lhs = r0.arg0 := by dsimp only [lhs, stmtBase, numNodesW, hIdx, whyArg, ccTbl]; assumption
          have hotherLt : rhs.toNat < numNodesW.toNat := by dsimp only [rhs, stmtBase, numNodesW, hIdx, whyArg, ccTbl]; assumption
          have hrepEq : (CcWitnessHdr.unpack (heap (ccTbl + rhs)).1).rep = uHdr.rep := by
            dsimp only [uHdr, rhs, stmtBase, numNodesW, hIdx, whyArg, ccTbl, CcWitnessHdr.unpack]; assumption
          have hrankLt : (CcWitnessHdr.unpack (heap (ccTbl + rhs)).1).rank.toNat < uHdr.rank.toNat := by
            dsimp only [uHdr, rhs, stmtBase, numNodesW, hIdx, whyArg, ccTbl, CcWitnessHdr.unpack]; assumption
          have hrhsBv : BitVec.ofNat 64 rhs.toNat = rhs := BitVec.eq_of_toNat_eq (by simp)
          refine ⟨hIdx.toNat, by omega, false, rhs.toNat, by omega, ?_, ?_, ?_⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hmatch]; exact hHypSpec
          · dsimp only [rep]; rw [hrhsBv, huBv]; exact congrArg BitVec.toNat hrepEq
          · dsimp only [rank]; rw [hrhsBv, huBv]; exact hrankLt
      · -- `whyKind = 2` (`CONG`): `u = App f a`, `target = App f' a'`, `rep` matches, strict `rank` descent!
        right; right
        dsimp only [uHdr, ccTbl, CcWitnessHdr.unpack] at hw2
        simp only [hw2, show (2#64 : BitVec 64) ≠ 0#64 by decide, show (2#64 : BitVec 64) ≠ 1#64 by decide] at *
        sem_elim_wires
        let target := whyArg
        let fIdx := extractField64 32 32 (heap (stmtBase + r0.arg0)).1
        let aIdx := (heap (stmtBase + r0.arg0)).2
        let f'Idx := extractField64 32 32 (heap (stmtBase + target)).1
        let a'Idx := (heap (stmtBase + target)).2
        have htLt : target.toNat < numNodesW.toNat := by dsimp only [target, whyArg, ccTbl, numNodesW]; assumption
        have htagU : extractField64 0 32 (heap (stmtBase + r0.arg0)).1 = 1#64 := by dsimp only [stmtBase]; assumption
        have hfLt : fIdx.toNat < numNodesW.toNat := by dsimp only [fIdx, stmtBase, numNodesW]; assumption
        have haLt : aIdx.toNat < numNodesW.toNat := by dsimp only [aIdx, stmtBase, numNodesW]; assumption
        have htagT : extractField64 0 32 (heap (stmtBase + target)).1 = 1#64 := by dsimp only [target, whyArg, ccTbl, stmtBase]; assumption
        have hf'Lt : f'Idx.toNat < numNodesW.toNat := by dsimp only [f'Idx, target, whyArg, ccTbl, stmtBase, numNodesW]; assumption
        have ha'Lt : a'Idx.toNat < numNodesW.toNat := by dsimp only [a'Idx, target, whyArg, ccTbl, stmtBase, numNodesW]; assumption
        have hrepF : (CcWitnessHdr.unpack (heap (ccTbl + fIdx)).1).rep = (CcWitnessHdr.unpack (heap (ccTbl + f'Idx)).1).rep := by
          dsimp only [fIdx, f'Idx, target, whyArg, stmtBase, ccTbl, CcWitnessHdr.unpack]; assumption
        have hrepA : (CcWitnessHdr.unpack (heap (ccTbl + aIdx)).1).rep = (CcWitnessHdr.unpack (heap (ccTbl + a'Idx)).1).rep := by
          dsimp only [aIdx, a'Idx, target, whyArg, stmtBase, ccTbl, CcWitnessHdr.unpack]; assumption
        have hrepT : (CcWitnessHdr.unpack (heap (ccTbl + target)).1).rep = uHdr.rep := by
          dsimp only [uHdr, target, whyArg, ccTbl, CcWitnessHdr.unpack]; assumption
        have hrF : (CcWitnessHdr.unpack (heap (ccTbl + fIdx)).1).rank.toNat < uHdr.rank.toNat := by
          dsimp only [uHdr, fIdx, stmtBase, ccTbl, CcWitnessHdr.unpack]; assumption
        have hrF' : (CcWitnessHdr.unpack (heap (ccTbl + f'Idx)).1).rank.toNat < uHdr.rank.toNat := by
          dsimp only [uHdr, f'Idx, target, whyArg, stmtBase, ccTbl, CcWitnessHdr.unpack]; assumption
        have hrA : (CcWitnessHdr.unpack (heap (ccTbl + aIdx)).1).rank.toNat < uHdr.rank.toNat := by
          dsimp only [uHdr, aIdx, stmtBase, ccTbl, CcWitnessHdr.unpack]; assumption
        have hrA' : (CcWitnessHdr.unpack (heap (ccTbl + a'Idx)).1).rank.toNat < uHdr.rank.toNat := by
          dsimp only [uHdr, a'Idx, target, whyArg, stmtBase, ccTbl, CcWitnessHdr.unpack]; assumption
        have hrT : (CcWitnessHdr.unpack (heap (ccTbl + target)).1).rank.toNat < uHdr.rank.toNat := by
          dsimp only [uHdr, target, whyArg, ccTbl, CcWitnessHdr.unpack]; assumption
        have htBv : BitVec.ofNat 64 target.toNat = target := BitVec.eq_of_toNat_eq (by simp)
        have hfBv : BitVec.ofNat 64 fIdx.toNat = fIdx := BitVec.eq_of_toNat_eq (by simp)
        have haBv : BitVec.ofNat 64 aIdx.toNat = aIdx := BitVec.eq_of_toNat_eq (by simp)
        have hf'Bv : BitVec.ofNat 64 f'Idx.toNat = f'Idx := BitVec.eq_of_toNat_eq (by simp)
        have ha'Bv : BitVec.ofNat 64 a'Idx.toNat = a'Idx := BitVec.eq_of_toNat_eq (by simp)
        have hNodeU : nodes[r0.arg0.toNat]? = some (.app fIdx.toNat aIdx.toNat) := by
          have := hprob.2.2.1 r0.arg0.toNat (by rw [← hnh]; exact huLtN)
          rw [huBv, ← hsc] at this; exact this htagU
        have hNodeT : nodes[target.toNat]? = some (.app f'Idx.toNat a'Idx.toNat) := by
          have := hprob.2.2.1 target.toNat (by rw [← hnh]; exact htLt)
          rw [htBv, ← hsc] at this; exact this htagT
        refine ⟨target.toNat, by omega, fIdx.toNat, aIdx.toNat, f'Idx.toNat, a'Idx.toNat,
          hNodeU, hNodeT, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [rep]; rw [hfBv, hf'Bv]; exact congrArg BitVec.toNat hrepF
        · dsimp only [rep]; rw [haBv, ha'Bv]; exact congrArg BitVec.toNat hrepA
        · dsimp only [rep]; rw [htBv, huBv]; exact congrArg BitVec.toNat hrepT
        · dsimp only [rank]; rw [hfBv, huBv]; exact hrF
        · dsimp only [rank]; rw [hf'Bv, huBv]; exact hrF'
        · dsimp only [rank]; rw [haBv, huBv]; exact hrA
        · dsimp only [rank]; rw [ha'Bv, huBv]; exact hrA'
        · dsimp only [rank]; rw [htBv, huBv]; exact hrT
    -- Step 2: Recurse on `u + 1` or discharge final query `rep[s] = rep[t]`!
    have hu1N : (r0.arg0 + 1#64).toNat = r0.arg0.toNat + 1 := by
      have := extractField64_lt 0 32 (r0.carry.getD 0 0#64) (by decide)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
    by_cases hmore : (r0.arg0 + 1#64).toNat < numNodesW.toNat
    · have hmoreSave := hmore
      dsimp only [numNodesW] at hmore
      simp only [hmore] at *
      sem_elim_wires
      have hCallNext : ∃ fIn fOut, Pcall ⟨10#64, r0.arg0 + 1#64, r0.arg1, fIn, 1#64, fOut, 0#64,
          [r0.carry.getD 0 0#64, r0.carry.getD 1 0#64]⟩ := by assumption
      obtain ⟨_, _, hih⟩ := hCallNext
      obtain ⟨hTailValid, hRepST⟩ := hih rfl rfl hprob
        (by simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]; exact hnh)
        (by simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; exact hsc)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hTailValid hRepST
      refine ⟨fun v hvGe hvLt => ?_, hRepST⟩
      by_cases hvEq : v = r0.arg0.toNat
      · subst hvEq; exact hValidU
      · exact hTailValid v (by rw [hu1N]; omega) hvLt
    · have hnoSave := hmore
      dsimp only [numNodesW] at hmore
      simp only [hmore] at *
      sem_elim_wires
      have hQCell : heap (stmtBase + numNodesW + numHypsW) = (BitVec.ofNat 64 s, BitVec.ofNat 64 t) := by
        have hq := hprob.2.2.2.2.1
        have hnn' : BitVec.ofNat 64 (extractField64 0 32 (heap (r0.arg1 + 1#64)).1).toNat =
            extractField64 0 32 (heap (r0.arg1 + 1#64)).1 := BitVec.eq_of_toNat_eq (by simp)
        have hnh' : BitVec.ofNat 64 (extractField64 32 32 (heap (r0.arg1 + 1#64)).1).toNat =
            extractField64 32 32 (heap (r0.arg1 + 1#64)).1 := BitVec.eq_of_toNat_eq (by simp)
        dsimp only [stmtBase, numNodesW, numHypsW]
        rw [hsc, hnh]; rw [hnn', hnh'] at hq; exact hq
      have hRepQ : (CcWitnessHdr.unpack (heap (ccTbl + (heap (stmtBase + numNodesW + numHypsW)).1)).1).rep =
          (CcWitnessHdr.unpack (heap (ccTbl + (heap (stmtBase + numNodesW + numHypsW)).2)).1).rep := by
        dsimp only [stmtBase, numNodesW, numHypsW, ccTbl, CcWitnessHdr.unpack]; assumption
      rw [hQCell] at hRepQ
      refine ⟨fun v hvGe hvLt => ?_, congrArg BitVec.toNat hRepQ⟩
      have hvEq : v = r0.arg0.toNat := by omega
      subst hvEq; exact hValidU

/-- **Master Theorem 4A (`ccBook_sound` — 0-Hash Ranked Union-Find Congruence Closure):**
Any accepted `BookSem` execution of `R_10: cc_node` starting at `u = 0` certifies `EquivRel nodes hyps s t`
in `O(1)` rows per node and `0` sponge hashes! -/
theorem ccBook_sound {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {r : SRec}
    {nodes : List CcNode} {hyps : List (Nat × Nat)} {s t : Nat}
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 10#64) (hst : r.status = 0#64) (hu0 : r.arg0 = 0#64)
    (hprob : CcProblemAt heap r.arg1 nodes hyps s t) :
    EquivRel nodes hyps s t := by
  have hHdr : r.carry.getD 0 0#64 = (heap (r.arg1 + 1#64)).1 ∧
      extractField64 0 32 (r.carry.getD 1 0#64) = (heap r.arg1).1 := by
    cases hbook with
    | mk _ calls hruns hsub =>
      obtain ⟨src, hsrc, hreg', hcl, rs, _, _, hst', hcalls, hrep⟩ := hruns
      have heqSrc : src = ccNodeSrc := (src_of_regionId hsrc).2.2.2.2.2.2.2.2.2.2.1 (hreg'.trans hreg)
      subst heqSrc
      have hlogOk : LogOk heap (fun _ => True) (evalSrc ccNodeSrc r.arg0 r.arg1 r.fuelIn r.carry rs).log :=
        logOk_of_book hrep (fun _ _ => trivial)
      exact evalSrc_wpLogC 10 "cc_node" 1 2 ccNodeProg heap (fun _ => True)
        r.arg0 r.arg1 r.fuelIn r.carry hcl rs
        (fun _ => r.carry.getD 0 0#64 = (heap (r.arg1 + 1#64)).1 ∧
          extractField64 0 32 (r.carry.getD 1 0#64) = (heap r.arg1).1)
        (fun V _ hV0 hV1 hVc => by
          dsimp only [ccNodeProg, CcWitnessHdr.unpackW]; sem_vcgen_log
          have hc0 := hVc 0 (by decide); have hc1 := hVc 1 (by decide)
          sem_elim_wires
          simp only [hu0] at *; sem_elim_wires
          exact ⟨Eq.symm (by assumption), Eq.symm (by assumption)⟩)
        (hst'.trans hst) hlogOk
  obtain ⟨hValidAll, hRepEq⟩ := ccNode_chain_sound hbook hreg hst hprob hHdr.1 hHdr.2
  have hsLt : s < nodes.length := by rw [hprob.1]; exact hprob.2.2.2.2.2.1
  have htLt : t < nodes.length := by rw [hprob.1]; exact hprob.2.2.2.2.2.2
  exact cc_rep_eq_implies_equiv nodes hyps _ _
    (fun v hv => hValidAll v (by rw [hu0]; exact Nat.zero_le v) hv) hsLt htLt hRepEq

/-- An accepted congruence-closure run over a typed DAG (`CcTyping`), with hypotheses that are
kernel equations, gives the kernel equation of the queried nodes, at their common type. -/
theorem ccBook_defEq_sound {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {r : SRec}
    {nodes : List CcNode} {hyps : List (Nat × Nat)} {s t : Nat}
    (T : PanZk.ZkLean.TCtx) (Γ : PanZk.ZkLean.LCtx) (interp ty : Nat → PanZk.ZkLean.Expr)
    (htyped : CcTyping T Γ nodes interp ty)
    (hhyps : ∀ p ∈ hyps, ty p.1 = ty p.2 ∧
      PanZk.ZkLean.DefEq T Γ (interp p.1) (interp p.2) (ty p.1))
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 10#64) (hst : r.status = 0#64) (hu0 : r.arg0 = 0#64)
    (hprob : CcProblemAt heap r.arg1 nodes hyps s t) :
    ty s = ty t ∧ PanZk.ZkLean.DefEq T Γ (interp s) (interp t) (ty s) :=
  equivRel_implies_defEq T Γ nodes hyps interp ty htyped hhyps (ccBook_sound hbook hreg hst hu0 hprob)

/-- **Negative Falsifiability Tooth 4A (`tooth_cc_unrelated_terms_refuted`):**
With `nodes = [atom 0, atom 1, atom 2]` and `hyps = [(0, 1)]`, query `(0, 2)` CANNOT be accepted
by `R_10: cc_node` under ANY heap, Union-Find witness, or sponge! -/
theorem tooth_cc_unrelated_terms_refuted (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop) (r : SRec)
    (hprob : CcProblemAt heap r.arg1 [.atom 0, .atom 1, .atom 2] [(0, 1)] 0 2)
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 10#64) (hu0 : r.arg0 = 0#64) :
    r.status ≠ 0#64 := by
  intro hok
  have heq := ccBook_sound hbook hreg hok hu0 hprob
  let val : Nat → Bool := fun n => decide (n ≤ 1)
  have hpres : ∀ u v, EquivRel [.atom 0, .atom 1, .atom 2] [(0, 1)] u v → val u = val v := by
    intro u v h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | hyp hm =>
      simp only [List.mem_singleton] at hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm; rfl
    | @congApp u0 _ _ _ _ _ hu _ _ _ _ _ =>
      rcases u0 with _ | _ | _ | k
      · cases hu
      · cases hu
      · cases hu
      · rw [List.getElem?_eq_none (by show 3 ≤ k + 3; omega)] at hu; cases hu
  have h02 := hpres 0 2 heq
  exact absurd h02 (by decide)

/-- **Negative Witness-Cycle Tooth 4B (`tooth_cc_cyclic_rank_traps`):**
Direct `Fable T1` cycle-impossibility tooth: if node `0` claims a `HYP` justification pointing to
node `1` with `rank[1] ≥ rank[0]` (e.g. a 2-cycle `rank[0] = rank[1] = 1`), `R_10: cc_node`
CANNOT accept `u = 0` (`r.status ≠ 0#64`)! -/
theorem tooth_cc_cyclic_rank_traps (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop) (r : SRec)
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 10#64) (hu0 : r.arg0 = 0#64)
    (hprob : CcProblemAt heap r.arg1 [.atom 0, .atom 1] [(0, 1)] 0 1)
    (hwhy0 : (CcWitnessHdr.unpack (heap (extractField64 32 32 (r.carry.getD 1 0#64) + 0#64)).1).whyKind = 1#64)
    (harg0 : (heap (extractField64 32 32 (r.carry.getD 1 0#64) + 0#64)).2 = 0#64)
    (hrankGe : (CcWitnessHdr.unpack (heap (extractField64 32 32 (r.carry.getD 1 0#64) + 0#64)).1).rank.toNat ≤
      (CcWitnessHdr.unpack (heap (extractField64 32 32 (r.carry.getD 1 0#64) + 1#64)).1).rank.toNat) :
    r.status ≠ 0#64 := by
  intro hok
  cases hbook with
  | mk _ calls hruns hsub =>
    obtain ⟨src, hsrc, hreg', hcl, rs, _, _, hst', hcalls, hrep⟩ := hruns
    have heqSrc : src = ccNodeSrc := (src_of_regionId hsrc).2.2.2.2.2.2.2.2.2.2.1 (hreg'.trans hreg)
    subst heqSrc
    have hlogOk : LogOk heap (fun _ => True) (evalSrc ccNodeSrc r.arg0 r.arg1 r.fuelIn r.carry rs).log :=
      logOk_of_book hrep (fun _ _ => trivial)
    exact evalSrc_wpLogC 10 "cc_node" 1 2 ccNodeProg heap (fun _ => True)
      r.arg0 r.arg1 r.fuelIn r.carry hcl rs (fun _ => False)
      (fun V _ hV0 hV1 hVc => by
        dsimp only [ccNodeProg, CcWitnessHdr.unpackW]; sem_vcgen_log
        have hc0 := hVc 0 (by decide); have hc1 := hVc 1 (by decide)
        sem_elim_wires
        simp only [hu0] at *; sem_elim_wires
        have hhdrBase : (heap r.arg1).1 = extractField64 0 32 (r.carry.getD 1 0#64) := by assumption
        have hhdrNH : (heap (r.arg1 + 1#64)).1 = r.carry.getD 0 0#64 := by assumption
        dsimp only [CcWitnessHdr.unpack] at hwhy0 hrankGe
        simp only [hwhy0, harg0, show (1#64 : BitVec 64) ≠ 0#64 by decide,
          show (1#64 : BitVec 64) ≠ 2#64 by decide,
          show (0#64 : BitVec 64) >>> 1 = 0#64 by decide,
          show (0#64 : BitVec 64) &&& 1#64 = 0#64 by decide,
          show (0#64 : BitVec 64) ≠ 1#64 by decide] at *
        sem_elim_wires
        have hHyp0 := hprob.2.2.2.1 0 (by have h1 : (extractField64 32 32 (heap (r.arg1 + 1#64)).1).toNat = 1 := hprob.2.1.symm; omega)
        have hN2 : (extractField64 0 32 (heap (r.arg1 + 1#64)).1).toNat = 2 := hprob.1.symm
        have hN2bv : extractField64 0 32 (r.carry.getD 0 0#64) = 2#64 := by
          rw [← hhdrNH]; exact BitVec.eq_of_toNat_eq (by simpa using hN2)
        have hcell0 : (heap ((heap r.arg1).1 + 2#64 + 0#64)).2 = 1#64 := by
          have h1 : (heap ((heap r.arg1).1 + BitVec.ofNat 64 2 + BitVec.ofNat 64 0)).2.toNat = 1 := by
            rw [hN2] at hHyp0; injection hHyp0 with hpair; exact (Prod.mk.inj hpair).2.symm
          exact BitVec.eq_of_toNat_eq (by simpa using h1)
        have hhdrBaseSave := hhdrBase
        have hN2bvSave := hN2bv
        have hcell0Save := hcell0
        simp only [← hhdrBaseSave, hN2bvSave, hcell0Save] at *
        have hlt : (extractField64 24 24 (heap (extractField64 32 32 (r.carry.getD 1 0#64) + 1#64)).1).toNat <
            (extractField64 24 24 (heap (extractField64 32 32 (r.carry.getD 1 0#64) + 0#64)).1).toNat := by assumption
        omega)
      (hst'.trans hok) hlogOk

/-! ### 4.7 `.zolean` `DRGLINK/BUS/v1` Bridge Theorem (`reflective_zolean_bus_bridge_sound`) & `#assert_std_axioms` -/

/-- Finite list of sponge blocks queried by the two `busPortCommit256` calls and the two
`exprHash` ASTs in `reflective_zolean_bus_bridge_sound`. -/
def reflectiveZoleanBusBridgeBlocks (H : PanZk.ZkLean.SemVmBook.Sponge64)
    (env : PanZk.ZkLean.Env) (schema : BitVec 64)
    (ReflPredImp ReflPredHyp : PanZk.ZkLean.Expr)
    (salt₁ salt₂ : PanZk.ZkLean.SemVmBook.Hash256) : List PanZk.ZkLean.SemVmBook.Block64 :=
  PanZk.ZkLean.SemVmBook.busPortCommit256Blocks H schema
    (PanZk.ZkLean.SemVmBook.exprHash H env ReflPredImp) salt₁ ++
  PanZk.ZkLean.SemVmBook.busPortCommit256Blocks H schema
    (PanZk.ZkLean.SemVmBook.exprHash H env ReflPredHyp) salt₂ ++
  PanZk.ZkLean.SemVmBookSound.exprHashBlocks H env ReflPredImp ++
  PanZk.ZkLean.SemVmBookSound.exprHashBlocks H env ReflPredHyp

/-- **Trace-Scoped Reflective Tactic ↔ `.zolean` `DRGLINK/BUS/v1` Bridge (`reflective_zolean_bus_bridge_sound_on`):**
Assuming `SpongeInjOn H Q` on a finite query set `Q` containing the `busPortCommit256` blocks and
`exprHashBlocks` of `ReflPredImp` and `ReflPredHyp`, the reflective tactic proof establishes
`DomainProp`, authenticates `ReflPredImp = ReflPredHyp`, and yields a closed Lean 4 kernel
derivation `∃ pfGoal, PanZk.ZkLean.HasType ⟨env, []⟩ [] pfGoal GoalExpr`. -/
theorem reflective_zolean_bus_bridge_sound_on
    {DomainProp : Prop}
    {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {r : SRec}
    (hReflBook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hReflSound : BookSem reflectiveTacticsSemBook heap sponge r → DomainProp)
    {H : PanZk.ZkLean.SemVmBook.Sponge64} {Q : PanZk.ZkLean.SemVmBook.Block64 → Prop}
    (hInj : PanZk.ZkLean.SemVmBook.SpongeInjOn H Q)
    (env : PanZk.ZkLean.Env) (schema : BitVec 64)
    (ReflPredImp ReflPredHyp GoalExpr pfMeta pfRefl : PanZk.ZkLean.Expr)
    (salt₁ salt₂ : PanZk.ZkLean.SemVmBook.Hash256)
    (hQBus₁ : Q (let sh := H (PanZk.ZkLean.SemVmBook.domDrgLinkA, PanZk.ZkLean.SemVmBook.domDrgLinkB,
        schema, salt₁.1, salt₁.2.1, salt₁.2.2.1, salt₁.2.2.2, 4#64)
      let p := PanZk.ZkLean.SemVmBook.exprHash H env ReflPredImp
      (sh.1, sh.2.1, sh.2.2.1, sh.2.2.2, p.1, p.2.1, p.2.2.1, p.2.2.2)))
    (hQBus₂ : Q (let sh := H (PanZk.ZkLean.SemVmBook.domDrgLinkA, PanZk.ZkLean.SemVmBook.domDrgLinkB,
        schema, salt₂.1, salt₂.2.1, salt₂.2.2.1, salt₂.2.2.2, 4#64)
      let p := PanZk.ZkLean.SemVmBook.exprHash H env ReflPredHyp
      (sh.1, sh.2.1, sh.2.2.1, sh.2.2.2, p.1, p.2.1, p.2.2.1, p.2.2.2)))
    (hQE₁ : ∀ b ∈ PanZk.ZkLean.SemVmBookSound.exprHashBlocks H env ReflPredImp, Q b)
    (hQE₂ : ∀ b ∈ PanZk.ZkLean.SemVmBookSound.exprHashBlocks H env ReflPredHyp, Q b)
    (hb1 : PanZk.ZkLean.SemVmBook.exprBounded64 ReflPredImp)
    (hb2 : PanZk.ZkLean.SemVmBook.exprBounded64 ReflPredHyp)
    (hClosedGoal : GoalExpr.bvarRange = 0)
    (hMetaCert : PanZk.ZkLean.HasType ⟨env, []⟩ [] pfMeta (.forallE ReflPredImp GoalExpr))
    (hReflCert : PanZk.ZkLean.HasType ⟨env, []⟩ [] pfRefl ReflPredHyp)
    (hBusLink :
      PanZk.ZkLean.SemVmBook.busPortCommit256 H schema (PanZk.ZkLean.SemVmBook.exprHash H env ReflPredImp) salt₁ =
      PanZk.ZkLean.SemVmBook.busPortCommit256 H schema (PanZk.ZkLean.SemVmBook.exprHash H env ReflPredHyp) salt₂) :
    DomainProp ∧ ReflPredImp = ReflPredHyp ∧
      ∃ pfGoal, PanZk.ZkLean.HasType ⟨env, []⟩ [] pfGoal GoalExpr := by
  have hDom : DomainProp := hReflSound hReflBook
  unfold PanZk.ZkLean.SemVmBook.busPortCommit256 at hBusLink
  obtain ⟨_, _, _, _, e0, e1, e2, e3⟩ :=
    PanZk.ZkLean.SemVmBook.block64_eq (hInj _ _ hQBus₁ hQBus₂ hBusLink)
  have hHashEq : PanZk.ZkLean.SemVmBook.exprHash H env ReflPredImp =
      PanZk.ZkLean.SemVmBook.exprHash H env ReflPredHyp :=
    PanZk.ZkLean.SemVmBookSound.hash256_of_words e0 e1 e2 e3
  have hEq : ReflPredImp = ReflPredHyp :=
    PanZk.ZkLean.SemVmBookSound.exprHash_inj_on hInj env hQE₁ hQE₂ hb1 hb2 hHashEq
  subst hEq
  have hApp := PanZk.ZkLean.HasType.app hMetaCert hReflCert
  have hInst : PanZk.ZkLean.Expr.inst1 GoalExpr pfRefl = GoalExpr :=
    PanZk.ZkLean.Expr.instAt_of_range_le GoalExpr 0 pfRefl (by omega)
  rw [hInst] at hApp
  exact ⟨hDom, rfl, ⟨.app pfMeta pfRefl, hApp⟩⟩

/-- **End-to-End Reflective Tactic ↔ `.zolean` `DRGLINK/BUS/v1` Bridge (`reflective_zolean_bus_bridge_sound`):**
Composes ANY verified reflective tactic execution (`LRAT`, `Farkas`, `PAC/Gröbner`, or `Union-Find CC`)
with a one-time `.zolean` meta-implication `ReflCert(stmtDigest) → Goal` linked across a salted
`DRGLINK/BUS/v1` bus port, yielding:
1. The domain mathematical theorem `DomainProp` (with zero `native_decide` compiler trust); AND
2. Either a located collision among the finite sponge blocks in `reflectiveZoleanBusBridgeBlocks`,
   or `ReflPredImp = ReflPredHyp` and closed Lean 4 kernel inhabitation
   `∃ pfGoal, PanZk.ZkLean.HasType ⟨env, []⟩ [] pfGoal GoalExpr`! -/
theorem reflective_zolean_bus_bridge_sound
    {DomainProp : Prop}
    {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {r : SRec}
    (hReflBook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hReflSound : BookSem reflectiveTacticsSemBook heap sponge r → DomainProp)
    {H : PanZk.ZkLean.SemVmBook.Sponge64}
    (env : PanZk.ZkLean.Env) (schema : BitVec 64)
    (ReflPredImp ReflPredHyp GoalExpr pfMeta pfRefl : PanZk.ZkLean.Expr)
    (salt₁ salt₂ : PanZk.ZkLean.SemVmBook.Hash256)
    (hb1 : PanZk.ZkLean.SemVmBook.exprBounded64 ReflPredImp)
    (hb2 : PanZk.ZkLean.SemVmBook.exprBounded64 ReflPredHyp)
    (hClosedGoal : GoalExpr.bvarRange = 0)
    (hMetaCert : PanZk.ZkLean.HasType ⟨env, []⟩ [] pfMeta (.forallE ReflPredImp GoalExpr))
    (hReflCert : PanZk.ZkLean.HasType ⟨env, []⟩ [] pfRefl ReflPredHyp)
    (hBusLink :
      PanZk.ZkLean.SemVmBook.busPortCommit256 H schema (PanZk.ZkLean.SemVmBook.exprHash H env ReflPredImp) salt₁ =
      PanZk.ZkLean.SemVmBook.busPortCommit256 H schema (PanZk.ZkLean.SemVmBook.exprHash H env ReflPredHyp) salt₂) :
    DomainProp ∧
      (PanZk.ZkLean.SemVmBook.CollisionAmong H
        (· ∈ reflectiveZoleanBusBridgeBlocks H env schema ReflPredImp ReflPredHyp salt₁ salt₂) ∨
      (ReflPredImp = ReflPredHyp ∧
        ∃ pfGoal, PanZk.ZkLean.HasType ⟨env, []⟩ [] pfGoal GoalExpr)) := by
  refine ⟨hReflSound hReflBook, ?_⟩
  rcases PanZk.ZkLean.SemVmBook.collisionAmong_or_injOn H
      (· ∈ reflectiveZoleanBusBridgeBlocks H env schema ReflPredImp ReflPredHyp salt₁ salt₂) with hCol | hInj
  · exact Or.inl hCol
  · refine Or.inr ?_
    obtain ⟨_, hEq, hGoal⟩ :=
      reflective_zolean_bus_bridge_sound_on hReflBook hReflSound hInj env schema
        ReflPredImp ReflPredHyp GoalExpr pfMeta pfRefl salt₁ salt₂
        (by simp [reflectiveZoleanBusBridgeBlocks, PanZk.ZkLean.SemVmBook.busPortCommit256Blocks,
                  PanZk.ZkLean.SemVmBook.hashPairBlock])
        (by simp [reflectiveZoleanBusBridgeBlocks, PanZk.ZkLean.SemVmBook.busPortCommit256Blocks,
                  PanZk.ZkLean.SemVmBook.hashPairBlock])
        (fun b hb => by simp [reflectiveZoleanBusBridgeBlocks, hb])
        (fun b hb => by simp [reflectiveZoleanBusBridgeBlocks, hb])
        hb1 hb2 hClosedGoal hMetaCert hReflCert hBusLink
    exact ⟨hEq, hGoal⟩

#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.pacMerge_sound
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.pacMergeDriver_sound
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.pacMergeBook_sound
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.pacCrt4Horner_sound
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.pacCrt4Sum_sound
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.pacCrt4Book_sound
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.tooth_pac_two_x_ne_zero_merge
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.tooth_pac_two_x_ne_zero_crt4
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.tooth_pac_nonmember_rejected
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.ccNode_chain_sound
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.ccBook_sound
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.ccBook_defEq_sound
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.tooth_cc_unrelated_terms_refuted
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.tooth_cc_cyclic_rank_traps
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.reflective_zolean_bus_bridge_sound
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.reflective_zolean_bus_bridge_sound_on

end PanZk.ZkLean.ReflectiveTacticBooks
