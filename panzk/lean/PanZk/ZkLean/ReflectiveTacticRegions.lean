import PanZk.ZkLean.ReflectiveTacticSpecs

/-!
# `PanZk.ZkLean.ReflectiveTacticRegions`: 16-Region `reflectiveTacticsSemBook`, `sem_vcgen_log`, & Emitter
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

/-! ## 3. Pre-Verified Reflective `SemDsl` Regions (`R_0 .. R_15`) & `reflectiveTacticsSemBook` -/

def domDrglinkA   : BitVec 64 := 0x2F4B_4E49_4C47_5244#64 -- "DRGLINK/"
def domDrglinkB   : BitVec 64 := 0x0000_3176_2F53_5542#64 -- "BUS/v1\0\0"
def domLvlNode    : BitVec 64 := 0x5A4C_4C56_4C4E_4431#64 -- "ZLLVLND1"
def domExprNode   : BitVec 64 := 0x5A4C_4558_504E_4431#64 -- "ZLEXPND1"
def domReflStmt   : BitVec 64 := 0x5245_464C_5354_4D54#64 -- "REFLSTMT"
def domReflSettle : BitVec 64 := 0x5245_464C_5345_5431#64 -- "REFLSET1"

/-- Guarded pseudo-Mersenne modular multiplication for `p = 2^61 - δ` (`δ ≤ 229`). -/
def mulMod61W (pW deltaW a b : W .u64) : SemM (W .u64) := do
  let m61 ← constW 0x1FFF_FFFF_FFFF_FFFF#64
  requireLtW a pW
  requireLtW b pW
  let (lo, hi) ← mulW a b
  let low61 ← andW lo m61
  let hiSh ← shlW hi 3
  let loSh ← shrW lo 61
  let high61 ← orW hiSh loSh
  let (dLo, dHi) ← mulW high61 deltaW
  let dLow61 ← andW dLo m61
  let dHiSh ← shlW dHi 3
  let dLoSh ← shrW dLo 61
  let dHigh61 ← orW dHiSh dLoSh
  let (eLo, _) ← mulW dHigh61 deltaW
  let s0a ← addW low61 dLow61
  let s0 ← addW s0a eLo
  let ge1 ← (pW <=w s0)
  let s0Sub ← subW s0 pW
  let s1 ← muxW ge1 s0Sub s0
  let ge2 ← (pW <=w s1)
  let s1Sub ← subW s1 pW
  muxW ge2 s1Sub s1

/-- Guarded signed-coefficient modular addition `(acc + val(sc)) mod p` (`sc.mag < 2^31 < p`). -/
def addSignedMod61W (pW acc : W .u64) (sc : SignedCoeffW) : SemM (W .u64) := do
  let z ← constW 0#64
  let isPos ← isZeroW sc.sign
  let isMagZero ← isZeroW sc.mag
  let pMinusMag ← subW pW sc.mag
  let negMod ← muxW isMagZero z pMinusMag
  let cMod ← muxW isPos sc.mag negMod
  let sum ← addW acc cMod
  let ge ← (pW <=w sum)
  let sumSub ← subW sum pW
  muxW ge sumSub sum

/-- **`R_3: rup_clause_scan`** (`cost = 1`, `ncarry = 3`). -/
def rupClauseScanProg : SemM (W .u64) := do
  let litPtr     ← arg0W .consPtr
  let targetLit  ← arg1W .u64
  let c0         ← carryInW 0
  let c1         ← carryInW 1
  let c2         ← carryInW 2
  let z          ← constW 0#64
  let one        ← constW 1#64
  let selfId     ← constW 3#64
  let (scanMode, curRowIdx)  ← split32W c0
  let (stepId, foundFlag)    ← split32W c1
  let (witPtrRaw, assignTbl) ← split32W c2
  let isNil ← isZeroW litPtr
  sem_when isNil do
    requireEqW foundFlag one
  let notNil ← ~w isNil
  sem_when notNil do
    let (lit, nextLitPtr) ← consReadW litPtr
    let isMatch ← (lit === targetLit)
    let nextFound ← muxW isMatch one foundFlag
    let isUnit ← (scanMode === one)
    let witPtr : W .consPtr := ⟨witPtrRaw.id⟩
    let (wIdx, nextWitPtr) ← sem_if isUnit then consReadW witPtr else pure (z, z)
    let notMatch ← ~w isMatch
    let needFals ← isUnit &&w notMatch
    sem_when needFals do
      requireLtW z wIdx
      requireLtW wIdx curRowIdx
      let wIdxM1 ← subW wIdx one
      let wOff ← shlW wIdxM1 1
      let wCell ← addW assignTbl wOff
      let (wMetaWord, _) ← consReadW ⟨wCell.id⟩
      let wm ← RupAssignMeta.unpackW wMetaWord
      requireEqW wm.stepId stepId
      let litVar ← shrW lit 1
      let litPol ← andW lit one
      let expSign ← xorW litPol one
      requireEqW wm.varId litVar
      requireEqW wm.sign expSign
    let nextC1 ← pack32W stepId nextFound
    let nextC2 ← pack32W nextWitPtr assignTbl
    let r ← callNextW selfId nextLitPtr targetLit [c0, nextC1, nextC2]
    requireEqW r one
  return one

def rupClauseScanSrc : SemSrc := SemM.regionC 3 "rup_clause_scan" 1 3 rupClauseScanProg

/-- **`R_2: rup_assign`** (`cost = 1`, `ncarry = 2`, 0 hashes, 0 Twist RAM). -/
def rupAssignProg : SemM (W .u64) := do
  let keyStepVar ← arg0W .u64
  let keySign    ← arg1W .u64
  let c0         ← carryInW 0
  let tacticPtr  ← carryInW 1
  let z          ← constW 0#64
  let one        ← constW 1#64
  let selfId     ← constW 2#64
  let scanId     ← constW 3#64
  let (rowIdx, totalRows) ← split32W c0
  requireLeW rowIdx totalRows
  let (stmtBase, _) ← consReadW ⟨tacticPtr.id⟩
  let tp1 ← addKW tacticPtr 1#64
  let (mnWord, otWord) ← consReadW ⟨tp1.id⟩
  let tp2 ← addKW tacticPtr 2#64
  let (assignTbl, _) ← consReadW ⟨tp2.id⟩
  let (mOrig, nSteps) ← split32W mnWord
  let (origLitCount, _) ← split32W otWord
  let clauseTbl ← addW stmtBase origLitCount
  let isRow0 ← isZeroW rowIdx
  let notRow0 ← ~w isRow0
  sem_when notRow0 do
    let idxM1 ← subW rowIdx one
    let off ← shlW idxM1 1
    let entryPtr ← addW assignTbl off
    let (metaWord, hintCid) ← consReadW ⟨entryPtr.id⟩
    let entryPtr1 ← addKW entryPtr 1#64
    let (hintWitPtr, _) ← consReadW ⟨entryPtr1.id⟩
    let rm ← RupAssignMeta.unpackW metaWord
    let expKey0 ← pack32W rm.stepId rm.varId
    requireEqW keyStepVar expKey0
    requireEqW keySign rm.sign
    requireLtW z rm.stepId
    requireLeW rm.stepId nSteps
    let varSh ← shlW rm.varId 1
    let targetLit ← orW varSh rm.sign
    let stepM1 ← subW rm.stepId one
    let activeLimit ← addW mOrig stepM1
    sem_match_tag rm.justKind with
    | 0#64 => do
        let tgtCell ← addW clauseTbl activeLimit
        let (tgtLitPtr, _) ← consReadW ⟨tgtCell.id⟩
        let negLit ← xorW targetLit one
        let r ← callW scanId tgtLitPtr negLit [z, z, z]
        requireEqW r one
    | 1#64 => do
        requireLtW hintCid activeLimit
        let hCell ← addW clauseTbl hintCid
        let (hintLitPtr, _) ← consReadW ⟨hCell.id⟩
        let sc0 ← pack32W one rowIdx
        let sc1 ← pack32W rm.stepId z
        let sc2 ← pack32W hintWitPtr assignTbl
        let r ← callW scanId hintLitPtr targetLit [sc0, sc1, sc2]
        requireEqW r one
    | 2#64 => do
        requireLtW z hintCid
        requireLtW hintCid rowIdx
        let pM1 ← subW hintCid one
        let pOff ← shlW pM1 1
        let pCell ← addW assignTbl pOff
        let (pMetaWord, _) ← consReadW ⟨pCell.id⟩
        let pm ← RupAssignMeta.unpackW pMetaWord
        requireEqW pm.stepId rm.stepId
        requireEqW pm.varId rm.varId
        requireEqW pm.sign rm.sign
  let hasMore ← (rowIdx <w totalRows)
  sem_when hasMore do
    let nextIdx ← addW rowIdx one
    let nOff ← shlW rowIdx 1
    let nCell ← addW assignTbl nOff
    let (nMetaWord, _) ← consReadW ⟨nCell.id⟩
    let nm ← RupAssignMeta.unpackW nMetaWord
    let nKey0 ← pack32W nm.stepId nm.varId
    let nextC0 ← pack32W nextIdx totalRows
    let r ← callNextW selfId nKey0 nm.sign [nextC0, tacticPtr]
    requireEqW r one
  return one

def rupAssignSrc : SemSrc := SemM.regionC 2 "rup_assign" 1 2 rupAssignProg

/-- **`R_4: lrat_rup`** (`cost = 1`, `ncarry = 3`, 0 hashes, 0 Twist RAM, keyed `SP.look`). -/
def lratRupProg : SemM (W .u64) := do
  let uTotal    ← arg0W .u64
  let tacticPtr ← arg1W .u64
  let c0        ← carryInW 0
  let c1        ← carryInW 1
  let c2        ← carryInW 2
  let z         ← constW 0#64
  let one       ← constW 1#64
  let selfId    ← constW 4#64
  let (u, totalRows)           ← split32W uTotal
  let (curStep, curLitPtr)     ← split32W c0
  let (mOrig, nSteps)          ← split32W c1
  let (clauseTbl, conflictTbl) ← split32W c2
  requireLtW u totalRows
  let tp3 ← addKW tacticPtr 3#64
  let (rupPlanTbl, _) ← consReadW ⟨tp3.id⟩
  let planCell ← addW rupPlanTbl u
  let (planMode, _) ← consReadW ⟨planCell.id⟩
  let u1 ← addW u one
  let lookC0 ← pack32W u1 totalRows
  let (nextStep, nextLitPtr) ← sem_match_tag planMode with
    | 0#64 => pure (curStep, curLitPtr)
    | 1#64 => do
        requireLtW z curStep
        requireLeW curStep nSteps
        let isZeroLit ← isZeroW curLitPtr
        let notZeroLit ← ~w isZeroLit
        requireW notZeroLit
        let (lit, tailPtr) ← consReadW ⟨curLitPtr.id⟩
        let varId ← shrW lit 1
        let litPol ← andW lit one
        let falsSign ← xorW litPol one
        let key0 ← pack32W curStep varId
        let lookRes ← lookW 2 (.shift 1) key0 falsSign [lookC0, tacticPtr]
        let lookRet := lookRes.2.1
        let lookSt  := lookRes.2.2.2
        requireEqW lookSt z
        requireEqW lookRet one
        let finishedClause ← isZeroW tailPtr
        sem_if finishedClause then do
          let stepNext ← addW curStep one
          let moreSteps ← (stepNext <=w nSteps)
          let loadedLit ← sem_if moreSteps then do
            let confCell ← addW conflictTbl curStep
            let (nextCid, _) ← consReadW ⟨confCell.id⟩
            let activeLim ← addW mOrig curStep
            requireLtW nextCid activeLim
            let clCell ← addW clauseTbl nextCid
            let (clPtr, _) ← consReadW ⟨clCell.id⟩
            return clPtr
          else pure z
          return (stepNext, loadedLit)
        else pure (curStep, tailPtr)
    | 2#64 => do
        requireLtW z curStep
        requireLeW curStep nSteps
        requireEqW curLitPtr z
        let stepNext ← addW curStep one
        let moreSteps ← (stepNext <=w nSteps)
        let loadedLit ← sem_if moreSteps then do
          let confCell ← addW conflictTbl curStep
          let (nextCid, _) ← consReadW ⟨confCell.id⟩
          let activeLim ← addW mOrig curStep
          requireLtW nextCid activeLim
          let clCell ← addW clauseTbl nextCid
          let (clPtr, _) ← consReadW ⟨clCell.id⟩
          return clPtr
        else pure z
        return (stepNext, loadedLit)
  let hasMore ← (u1 <w totalRows)
  sem_when hasMore do
    let nextArg0 ← pack32W u1 totalRows
    let nextC0 ← pack32W nextStep nextLitPtr
    let r ← callNextW selfId nextArg0 tacticPtr [nextC0, c1, c2]
    requireEqW r one
  let noMore ← ~w hasMore
  sem_when noMore do
    let expDoneStep ← addW nSteps one
    requireEqW nextStep expDoneStep
    requireEqW nextLitPtr z
    let nM1 ← subW nSteps one
    let finalCid ← addW mOrig nM1
    let finalCell ← addW clauseTbl finalCid
    let (finalLitPtr, _) ← consReadW ⟨finalCell.id⟩
    requireEqW finalLitPtr z
  return one

def lratRupSrc : SemSrc := SemM.regionC 4 "lrat_rup" 1 3 lratRupProg

/-- **`R_1: lrat_root`** (`cost = 1`, `ncarry = 0`). -/
def lratRootProg : SemM (W .u64) := do
  let tacticPtr ← arg0W .u64
  let z   ← constW 0#64
  let one ← constW 1#64
  let (stmtBase, stmtCells) ← consReadW ⟨tacticPtr.id⟩
  let tp1 ← addKW tacticPtr 1#64
  let (mnWord, otWord) ← consReadW ⟨tp1.id⟩
  let tp2 ← addKW tacticPtr 2#64
  let (_, conflictTbl) ← consReadW ⟨tp2.id⟩
  let (mOrig, nSteps) ← split32W mnWord
  let (origLitCount, totalRows) ← split32W otWord
  let expStmtCells ← addW origLitCount mOrig
  requireEqW stmtCells expStmtCells
  requireLtW z nSteps
  requireLtW z totalRows
  let clauseTbl ← addW stmtBase origLitCount
  let assignC0 ← pack32W z totalRows
  let r1 ← callRow0W 2 z z [assignC0, tacticPtr]
  requireEqW r1 one
  let (cCid0, _) ← consReadW ⟨conflictTbl.id⟩
  requireLtW cCid0 mOrig
  let c0Cell ← addW clauseTbl cCid0
  let (cLitPtr0, _) ← consReadW ⟨c0Cell.id⟩
  let rupArg0 ← pack32W z totalRows
  let rupC0 ← pack32W one cLitPtr0
  let rupC2 ← pack32W clauseTbl conflictTbl
  let r2 ← callRow0W 4 rupArg0 tacticPtr [rupC0, mnWord, rupC2]
  requireEqW r2 one
  return one

def lratRootSrc : SemSrc := SemM.region 1 "lrat_root" 1 lratRootProg

/-- **`R_6: farkas_col`** (`cost = 1`, `ncarry = 3`, 0 hashes, 1 `IntMulCo` row). -/
def farkasColProg : SemM (W .u64) := do
  let ikWord ← arg0W .u64
  let colPtr ← arg1W .u64
  let c0     ← carryInW 0
  let posSum ← carryInW 1
  let negSum ← carryInW 2
  let z      ← constW 0#64
  let one    ← constW 1#64
  let selfId ← constW 6#64
  let lamLim ← constW 0x4000_0000#64
  let (i, kIneqs) ← split32W ikWord
  let (lamTbl, isRhs) ← split32W c0
  requireLtW i kIneqs
  let lamCell ← addW lamTbl i
  let (lam, _) ← consReadW ⟨lamCell.id⟩
  requireLtW lam lamLim
  let coeffCell ← addW colPtr i
  let (coeffWord, _) ← consReadW ⟨coeffCell.id⟩
  let sc ← SignedCoeff.unpackW coeffWord
  let (prodLo, prodHi) ← mulW lam sc.mag
  requireEqW prodHi z
  let isNeg ← (sc.sign === one)
  let posCand ← addW posSum prodLo
  let negCand ← addW negSum prodLo
  let posNext ← muxW isNeg posSum posCand
  let negNext ← muxW isNeg negCand negSum
  requireLeW posSum posNext
  requireLeW negSum negNext
  let i1 ← addW i one
  let hasMore ← (i1 <w kIneqs)
  sem_when hasMore do
    let nextArg0 ← pack32W i1 kIneqs
    let r ← callNextW selfId nextArg0 colPtr [c0, posNext, negNext]
    requireEqW r one
  let noMore ← ~w hasMore
  sem_when noMore do
    let rhsFlag ← (isRhs === one)
    sem_when rhsFlag do
      requireLtW posNext negNext
    let notRhsFlag ← ~w rhsFlag
    sem_when notRhsFlag do
      requireEqW posNext negNext
  return one

def farkasColSrc : SemSrc := SemM.regionC 6 "farkas_col" 1 3 farkasColProg

/-- **`R_5: farkas_lia`** (`cost = 1`, `ncarry = 2`, 0 hashes, 0 `IntMul`). -/
def farkasLiaProg : SemM (W .u64) := do
  let colIdx    ← arg0W .u64
  let tacticPtr ← arg1W .u64
  let colOffset ← carryInW 0
  let nkWord    ← carryInW 1
  let z         ← constW 0#64
  let one       ← constW 1#64
  let selfId    ← constW 5#64
  let colId     ← constW 6#64
  let (stmtBase, stmtCells) ← consReadW ⟨tacticPtr.id⟩
  let tp1 ← addKW tacticPtr 1#64
  let (nkHdr, lamTbl) ← consReadW ⟨tp1.id⟩
  requireEqW nkWord nkHdr
  let (nVars, kIneqs) ← split32W nkWord
  requireLtW z kIneqs
  requireLeW colIdx nVars
  let isCol0 ← isZeroW colIdx
  sem_when isCol0 do
    requireEqW colOffset z
  let isRhsMask ← (colIdx === nVars)
  let isRhsBit ← muxW isRhsMask one z
  let colPtr ← addW stmtBase colOffset
  let colArg0 ← pack32W z kIneqs
  let colC0 ← pack32W lamTbl isRhsBit
  let r ← callW colId colArg0 colPtr [colC0, z, z]
  requireEqW r one
  let nextOffset ← addW colOffset kIneqs
  sem_when isRhsMask do
    requireEqW nextOffset stmtCells
  let notRhsMask ← ~w isRhsMask
  sem_when notRhsMask do
    let nextCol ← addW colIdx one
    let r2 ← callNextW selfId nextCol tacticPtr [nextOffset, nkWord]
    requireEqW r2 one
  return one

def farkasLiaSrc : SemSrc := SemM.regionC 5 "farkas_lia" 1 2 farkasLiaProg

/-- **`R_8: pac_merge`** (`cost = 1`, `ncarry = 4`, 0 hashes, 1 `IntMul`, 0 char-2 ops). -/
def pacMergeProg : SemM (W .u64) := do
  let abWord      ← arg0W .u64
  let opWord      ← arg1W .u64
  let mergeCfgPtr ← carryInW 0
  let prevOutMon  ← carryInW 1
  let stepPlanPtr ← carryInW 2
  let stepIdx     ← carryInW 3
  let z           ← constW 0#64
  let one         ← constW 1#64
  let selfId      ← constW 8#64
  let laneMask    ← constW 0x8000_8000_8000_8000#64
  let magLim      ← constW 0x8000_0000#64
  let (iA, iB)      ← split32W abWord
  let (iO, hasPrev) ← split32W opWord
  let (ptrA, lenA) ← consReadW ⟨mergeCfgPtr.id⟩
  let cfg1 ← addKW mergeCfgPtr 1#64
  let (ptrB, lenB) ← consReadW ⟨cfg1.id⟩
  let cfg2 ← addKW mergeCfgPtr 2#64
  let (ptrO, lenO) ← consReadW ⟨cfg2.id⟩
  let cfg3 ← addKW mergeCfgPtr 3#64
  let (tMon, tCoeffWord) ← consReadW ⟨cfg3.id⟩
  let tMonBad ← andW tMon laneMask
  requireEqW tMonBad z
  let tCoeff ← SignedCoeff.unpackW tCoeffWord
  let doneA ← (iA === lenA)
  let doneB ← (iB === lenB)
  let bothDone ← doneA &&w doneB
  sem_when bothDone do
    requireEqW iO lenO
  let notBothDone ← ~w bothDone
  sem_when notBothDone do
    let planCell ← addW stepPlanPtr stepIdx
    let (act, _) ← consReadW ⟨planCell.id⟩
    let hasA ← (iA <w lenA)
    let hasB ← (iB <w lenB)
    let hasO ← (iO <w lenO)
    let aCell ← addW ptrA iA
    let (aMon, aCoeffWord) ← sem_if hasA then consReadW ⟨aCell.id⟩ else pure (z, z)
    let bCell ← addW ptrB iB
    let (rawBMon, rawBCoeffWord) ← sem_if hasB then consReadW ⟨bCell.id⟩ else pure (z, z)
    let oCell ← addW ptrO iO
    let (oMon, oCoeffWord) ← sem_if hasO then consReadW ⟨oCell.id⟩ else pure (z, z)
    let aCoeff ← SignedCoeff.unpackW aCoeffWord
    let rawBCoeff ← SignedCoeff.unpackW rawBCoeffWord
    let oCoeff ← SignedCoeff.unpackW oCoeffWord
    let rawBBad ← andW rawBMon laneMask
    sem_when hasB do
      requireEqW rawBBad z
    let bMon ← addW rawBMon tMon
    let (bMagLo, bMagHi) ← mulW tCoeff.mag rawBCoeff.mag
    let bSign ← xorW tCoeff.sign rawBCoeff.sign
    sem_when hasB do
      requireEqW bMagHi z
      requireLtW bMagLo magLim
    let prevOn ← (hasPrev === one)
    let ((nIA, nIB), (nIO, (nHasPrev, nPrevMon))) ← sem_match_tag act with
      | 0#64 => do
          requireW hasA
          requireW hasO
          sem_when hasB do
            requireLtW aMon bMon
          requireLtW z aCoeff.mag
          requireEqW oMon aMon
          requireEqW oCoeffWord aCoeffWord
          sem_when prevOn do
            requireLtW prevOutMon aMon
          let iA1 ← addW iA one
          let iO1 ← addW iO one
          return ((iA1, iB), (iO1, (one, aMon)))
      | 1#64 => do
          requireW hasB
          requireW hasO
          sem_when hasA do
            requireLtW bMon aMon
          requireLtW z bMagLo
          requireEqW oMon bMon
          requireEqW oCoeff.sign bSign
          requireEqW oCoeff.mag bMagLo
          sem_when prevOn do
            requireLtW prevOutMon bMon
          let iB1 ← addW iB one
          let iO1 ← addW iO one
          return ((iA, iB1), (iO1, (one, bMon)))
      | 2#64 => do
          requireW hasA
          requireW hasB
          requireW hasO
          requireEqW aMon bMon
          requireEqW oMon aMon
          requireLtW z oCoeff.mag
          let aPos ← isZeroW aCoeff.sign
          let bPos ← isZeroW bSign
          let oPos ← isZeroW oCoeff.sign
          let pA ← muxW aPos aCoeff.mag z
          let nA ← muxW aPos z aCoeff.mag
          let pB ← muxW bPos bMagLo z
          let nB ← muxW bPos z bMagLo
          let pO ← muxW oPos z oCoeff.mag
          let nO ← muxW oPos oCoeff.mag z
          let posSum ← addW (← addW pA pB) pO
          let negSum ← addW (← addW nA nB) nO
          requireEqW posSum negSum
          sem_when prevOn do
            requireLtW prevOutMon aMon
          let iA1 ← addW iA one
          let iB1 ← addW iB one
          let iO1 ← addW iO one
          return ((iA1, iB1), (iO1, (one, aMon)))
      | 3#64 => do
          requireW hasA
          requireW hasB
          requireEqW aMon bMon
          let diffSign ← xorW aCoeff.sign bSign
          requireEqW diffSign one
          requireEqW aCoeff.mag bMagLo
          let iA1 ← addW iA one
          let iB1 ← addW iB one
          return ((iA1, iB1), (iO, (hasPrev, prevOutMon)))
    let nextAB ← pack32W nIA nIB
    let nextOP ← pack32W nIO nHasPrev
    let nextStep ← addW stepIdx one
    let r ← callNextW selfId nextAB nextOP [mergeCfgPtr, nPrevMon, stepPlanPtr, nextStep]
    requireEqW r one
  return one

def pacMergeSrc : SemSrc := SemM.regionC 8 "pac_merge" 1 4 pacMergeProg

/-- **`R_13: pac_merge_driver`** (`cost = 1`, `ncarry = 2`, 0 hashes, 0 `IntMul`). -/
def pacMergeDriverProg : SemM (W .u64) := do
  let stepIdx   ← arg0W .u64
  let tacticPtr ← arg1W .u64
  let accPtr    ← carryInW 0
  let accLen    ← carryInW 1
  let z         ← constW 0#64
  let one       ← constW 1#64
  let selfId    ← constW 13#64
  let mergeId   ← constW 8#64
  let (stmtBase, _) ← consReadW ⟨tacticPtr.id⟩
  let tp1 ← addKW tacticPtr 1#64
  let (ngWord, gnWord) ← consReadW ⟨tp1.id⟩
  let tp2 ← addKW tacticPtr 2#64
  let (stepsPtr, _) ← consReadW ⟨tp2.id⟩
  let (numGens, goalPolyPtr) ← split32W ngWord
  let (goalPolyLen, numSteps) ← split32W gnWord
  let isStep0 ← isZeroW stepIdx
  sem_when isStep0 do
    requireEqW accPtr z
    requireEqW accLen z
  let isFinal ← (stepIdx === numSteps)
  sem_when isFinal do
    let off ← shlW stepIdx 1
    let fCell ← addW stepsPtr off
    let (finalCfgPtr, finalPlanPtr) ← consReadW ⟨fCell.id⟩
    let (cPtrA, cLenA) ← consReadW ⟨finalCfgPtr.id⟩
    requireEqW cPtrA accPtr
    requireEqW cLenA accLen
    let fCfg1 ← addKW finalCfgPtr 1#64
    let (cPtrB, cLenB) ← consReadW ⟨fCfg1.id⟩
    requireEqW cPtrB goalPolyPtr
    requireEqW cLenB goalPolyLen
    let fCfg2 ← addKW finalCfgPtr 2#64
    let (_, cLenO) ← consReadW ⟨fCfg2.id⟩
    requireEqW cLenO z
    let fCfg3 ← addKW finalCfgPtr 3#64
    let (cTMon, cTCoeff) ← consReadW ⟨fCfg3.id⟩
    requireEqW cTMon z
    let negOneCoeff ← constW 0x0000_0003#64
    requireEqW cTCoeff negOneCoeff
    let r ← callW mergeId z z [finalCfgPtr, z, finalPlanPtr, z]
    requireEqW r one
  let notFinal ← ~w isFinal
  sem_when notFinal do
    requireLtW stepIdx numSteps
    let off ← shlW stepIdx 1
    let sCell ← addW stepsPtr off
    let (genIdx, mergeCfgPtr) ← consReadW ⟨sCell.id⟩
    let sCell1 ← addKW sCell 1#64
    let (stepPlanPtr, _) ← consReadW ⟨sCell1.id⟩
    requireLtW genIdx numGens
    let gDescCell ← addW stmtBase genIdx
    let (genPtr, genLen) ← consReadW ⟨gDescCell.id⟩
    let (cPtrA, cLenA) ← consReadW ⟨mergeCfgPtr.id⟩
    requireEqW cPtrA accPtr
    requireEqW cLenA accLen
    let mCfg1 ← addKW mergeCfgPtr 1#64
    let (cPtrB, cLenB) ← consReadW ⟨mCfg1.id⟩
    requireEqW cPtrB genPtr
    requireEqW cLenB genLen
    let mCfg2 ← addKW mergeCfgPtr 2#64
    let (nextAccPtr, nextAccLen) ← consReadW ⟨mCfg2.id⟩
    let r ← callW mergeId z z [mergeCfgPtr, z, stepPlanPtr, z]
    requireEqW r one
    let nextStep ← addW stepIdx one
    let r2 ← callNextW selfId nextStep tacticPtr [nextAccPtr, nextAccLen]
    requireEqW r2 one
  return one

def pacMergeDriverSrc : SemSrc := SemM.regionC 13 "pac_merge_driver" 1 2 pacMergeDriverProg

/-- **`R_9: pac_crt4_horner`** (`cost = 1`, `ncarry = 3`, 0 hashes, 4 `IntMul`, 0 char-2 ops). -/
def pacCrt4HornerProg : SemM (W .u64) := do
  let ilWord  ← arg0W .u64
  let polyPtr ← arg1W .u64
  let c0      ← carryInW 0
  let modAcc  ← carryInW 1
  let l1Acc   ← carryInW 2
  let z       ← constW 0#64
  let one     ← constW 1#64
  let selfId  ← constW 9#64
  let rLim    ← constW 0x8000#64
  let l1Lim   ← constW 0x0001_0000_0000_0000#64
  let (idx, len) ← split32W ilWord
  let (primeIdx, evalR) ← split32W c0
  requireLtW evalR rLim
  let (pW, deltaW) ← sem_match_tag primeIdx with
    | 0#64 => do return (← constW 0x1FFF_FFFF_FFFF_FFFF#64, ← constW 1#64)
    | 1#64 => do return (← constW 0x1FFF_FFFF_FFFF_FFE1#64, ← constW 31#64)
    | 2#64 => do return (← constW 0x1FFF_FFFF_FFFF_FFD3#64, ← constW 45#64)
    | 3#64 => do return (← constW 0x1FFF_FFFF_FFFF_FF1B#64, ← constW 229#64)
  requireLtW modAcc pW
  requireLtW l1Acc l1Lim
  let isEmpty ← isZeroW len
  sem_if isEmpty then do
    let outPtr ← consAllocW modAcc l1Acc
    return ⟨outPtr.id⟩
  else do
    requireLtW idx len
    let cell ← addW polyPtr idx
    let (coeffWord, _) ← consReadW ⟨cell.id⟩
    let sc ← SignedCoeff.unpackW coeffWord
    let prodMod ← mulMod61W pW deltaW modAcc evalR
    let nextMod ← addSignedMod61W pW prodMod sc
    let (l1ProdLo, l1ProdHi) ← mulW l1Acc evalR
    requireEqW l1ProdHi z
    let nextL1 ← addW l1ProdLo sc.mag
    requireLeW l1ProdLo nextL1
    requireLtW nextL1 l1Lim
    let idx1 ← addW idx one
    let hasMore ← (idx1 <w len)
    sem_if hasMore then do
      let nextArg0 ← pack32W idx1 len
      callNextW selfId nextArg0 polyPtr [c0, nextMod, nextL1]
    else do
      let outPtr ← consAllocW nextMod nextL1
      return ⟨outPtr.id⟩

def pacCrt4HornerSrc : SemSrc := SemM.regionC 9 "pac_crt4_horner" 1 3 pacCrt4HornerProg

/-- **`R_14: pac_crt4_sum`** (`cost = 1`, `ncarry = 4`, 0 hashes, 4 `IntMul`, 0 char-2 ops). -/
def pacCrt4SumProg : SemM (W .u64) := do
  let jWord   ← arg0W .u64
  let crt4Ptr ← arg1W .u64
  let c0      ← carryInW 0
  let sumMod  ← carryInW 1
  let sumL1   ← carryInW 2
  let _unused ← carryInW 3
  let z       ← constW 0#64
  let one     ← constW 1#64
  let selfId  ← constW 14#64
  let hornerId ← constW 9#64
  let l1TotalLim ← constW 0x4000_0000_0000_0000#64
  let (primeIdx, evalR) ← split32W c0
  let (pW, deltaW) ← sem_match_tag primeIdx with
    | 0#64 => do return (← constW 0x1FFF_FFFF_FFFF_FFFF#64, ← constW 1#64)
    | 1#64 => do return (← constW 0x1FFF_FFFF_FFFF_FFE1#64, ← constW 31#64)
    | 2#64 => do return (← constW 0x1FFF_FFFF_FFFF_FFD3#64, ← constW 45#64)
    | 3#64 => do return (← constW 0x1FFF_FFFF_FFFF_FF1B#64, ← constW 229#64)
  requireLtW sumMod pW
  let (hdrR, ngWord) ← consReadW ⟨crt4Ptr.id⟩
  requireEqW evalR hdrR
  let (numGens, goalLen) ← split32W ngWord
  let crt1 ← addKW crt4Ptr 1#64
  let (stmtBase, goalPolyPtr) ← consReadW ⟨crt1.id⟩
  let crt2 ← addKW crt4Ptr 2#64
  let (cofTblPtr, _) ← consReadW ⟨crt2.id⟩
  let isDone ← (jWord === numGens)
  sem_when isDone do
    let gArg0 ← pack32W z goalLen
    let gOutPtr ← callW hornerId gArg0 goalPolyPtr [c0, z, z]
    let (gMod, gL1) ← consReadW ⟨gOutPtr.id⟩
    let totL1 ← addW sumL1 gL1
    requireLeW sumL1 totL1
    requireLtW totL1 l1TotalLim
    requireEqW sumMod gMod
  let notDone ← ~w isDone
  sem_when notDone do
    requireLtW jWord numGens
    let cofCell ← addW cofTblPtr jWord
    let (cofPtr, cofLen) ← consReadW ⟨cofCell.id⟩
    let genCell ← addW stmtBase jWord
    let (genPtr, genLen) ← consReadW ⟨genCell.id⟩
    let cArg0 ← pack32W z cofLen
    let cOutPtr ← callW hornerId cArg0 cofPtr [c0, z, z]
    let (cMod, cL1) ← consReadW ⟨cOutPtr.id⟩
    let pArg0 ← pack32W z genLen
    let pOutPtr ← callW hornerId pArg0 genPtr [c0, z, z]
    let (pMod, pL1) ← consReadW ⟨pOutPtr.id⟩
    let termMod ← mulMod61W pW deltaW cMod pMod
    let sumCand ← addW sumMod termMod
    let ge ← (pW <=w sumCand)
    let sumSub ← subW sumCand pW
    let nextSumMod ← muxW ge sumSub sumCand
    let (termL1Lo, termL1Hi) ← mulW cL1 pL1
    requireEqW termL1Hi z
    let nextSumL1 ← addW sumL1 termL1Lo
    requireLeW sumL1 nextSumL1
    requireLtW nextSumL1 l1TotalLim
    let j1 ← addW jWord one
    let r ← callNextW selfId j1 crt4Ptr [c0, nextSumMod, nextSumL1, z]
    requireEqW r one
  return one

def pacCrt4SumSrc : SemSrc := SemM.regionC 14 "pac_crt4_sum" 1 4 pacCrt4SumProg

/-- **`R_7: pac_grobner`** (`cost = 1`, `ncarry = 0`, 0 hashes, 0 char-2 ops). -/
def pacGrobnerProg : SemM (W .u64) := do
  let subMode   ← arg0W .u64
  let tacticPtr ← arg1W .u64
  let z         ← constW 0#64
  let one       ← constW 1#64
  let drvId     ← constW 13#64
  let crtSumId  ← constW 14#64
  sem_match_tag subMode with
  | 0#64 => do
      let r ← callW drvId z tacticPtr [z, z]
      requireEqW r one
      return one
  | 1#64 => do
      let (stmtBase, _) ← consReadW ⟨tacticPtr.id⟩
      let tp1 ← addKW tacticPtr 1#64
      let (ngWord, gnWord) ← consReadW ⟨tp1.id⟩
      let (numGens, goalPolyPtr) ← split32W ngWord
      let (goalPolyLen, _) ← split32W gnWord
      let tp2 ← addKW tacticPtr 2#64
      let (_, crt4Ptr) ← consReadW ⟨tp2.id⟩
      let (evalR, cNgWord) ← consReadW ⟨crt4Ptr.id⟩
      let (cNumGens, cGoalLen) ← split32W cNgWord
      requireEqW cNumGens numGens
      requireEqW cGoalLen goalPolyLen
      let crt1 ← addKW crt4Ptr 1#64
      let (cStmtBase, cGoalPtr) ← consReadW ⟨crt1.id⟩
      requireEqW cStmtBase stmtBase
      requireEqW cGoalPtr goalPolyPtr
      let c0 ← pack32W z evalR
      let r0 ← callW crtSumId z crt4Ptr [c0, z, z, z]
      requireEqW r0 one
      let c1 ← pack32W one evalR
      let r1 ← callW crtSumId z crt4Ptr [c1, z, z, z]
      requireEqW r1 one
      let two ← constW 2#64
      let c2 ← pack32W two evalR
      let r2 ← callW crtSumId z crt4Ptr [c2, z, z, z]
      requireEqW r2 one
      let three ← constW 3#64
      let c3 ← pack32W three evalR
      let r3 ← callW crtSumId z crt4Ptr [c3, z, z, z]
      requireEqW r3 one
      return one

def pacGrobnerSrc : SemSrc := SemM.region 7 "pac_grobner" 1 pacGrobnerProg

/-- **`R_10: cc_node`** (`cost = 1`, `ncarry = 2`, 0 hashes, 0 `IntMul`). -/
def ccNodeProg : SemM (W .u64) := do
  let u         ← arg0W .u64
  let tacticPtr ← arg1W .u64
  let nhWord    ← carryInW 0
  let scWord    ← carryInW 1
  let one       ← constW 1#64
  let selfId    ← constW 10#64
  let (numNodes, numHyps) ← split32W nhWord
  let (stmtBase, ccTbl)   ← split32W scWord
  requireLtW u numNodes
  let isU0 ← isZeroW u
  sem_when isU0 do
    let (hdrBase, stmtCells) ← consReadW ⟨tacticPtr.id⟩
    let tp1 ← addKW tacticPtr 1#64
    let (hdrNH, hdrCc) ← consReadW ⟨tp1.id⟩
    requireEqW hdrBase stmtBase
    requireEqW hdrNH nhWord
    requireEqW hdrCc ccTbl
    let expCells ← addW (← addW numNodes numHyps) one
    requireEqW stmtCells expCells
  let hypTbl ← addW stmtBase numNodes
  let uCell ← addW ccTbl u
  let (uHdrWord, whyArg) ← consReadW ⟨uCell.id⟩
  let uHdr ← CcWitnessHdr.unpackW uHdrWord
  requireLtW uHdr.rep numNodes
  sem_match_tag uHdr.whyKind with
  | 0#64 => do
      requireEqW uHdr.rep u
  | 1#64 => do
      let hIdx ← shrW whyArg 1
      let dir ← andW whyArg one
      requireLtW hIdx numHyps
      let hCell ← addW hypTbl hIdx
      let (lhs, rhs) ← consReadW ⟨hCell.id⟩
      let isRev ← (dir === one)
      let matchEnd ← muxW isRev rhs lhs
      let otherEnd ← muxW isRev lhs rhs
      requireEqW matchEnd u
      requireLtW otherEnd numNodes
      let vCell ← addW ccTbl otherEnd
      let (vHdrWord, _) ← consReadW ⟨vCell.id⟩
      let vHdr ← CcWitnessHdr.unpackW vHdrWord
      requireEqW vHdr.rep uHdr.rep
      requireLtW vHdr.rank uHdr.rank
  | 2#64 => do
      let target := whyArg
      requireLtW target numNodes
      let nodeUCell ← addW stmtBase u
      let (tagFWord, aIdx) ← consReadW ⟨nodeUCell.id⟩
      let (tagU, fIdx) ← split32W tagFWord
      requireEqW tagU one
      requireLtW fIdx numNodes
      requireLtW aIdx numNodes
      let nodeTCell ← addW stmtBase target
      let (tagF'Word, a'Idx) ← consReadW ⟨nodeTCell.id⟩
      let (tagT, f'Idx) ← split32W tagF'Word
      requireEqW tagT one
      requireLtW f'Idx numNodes
      requireLtW a'Idx numNodes
      let (fW, _)  ← consReadW ⟨(← addW ccTbl fIdx).id⟩
      let (f'W, _) ← consReadW ⟨(← addW ccTbl f'Idx).id⟩
      let (aW, _)  ← consReadW ⟨(← addW ccTbl aIdx).id⟩
      let (a'W, _) ← consReadW ⟨(← addW ccTbl a'Idx).id⟩
      let (tW, _)  ← consReadW ⟨(← addW ccTbl target).id⟩
      let hf  ← CcWitnessHdr.unpackW fW
      let hf' ← CcWitnessHdr.unpackW f'W
      let ha  ← CcWitnessHdr.unpackW aW
      let ha' ← CcWitnessHdr.unpackW a'W
      let ht  ← CcWitnessHdr.unpackW tW
      requireEqW hf.rep hf'.rep
      requireEqW ha.rep ha'.rep
      requireEqW ht.rep uHdr.rep
      requireLtW hf.rank uHdr.rank
      requireLtW hf'.rank uHdr.rank
      requireLtW ha.rank uHdr.rank
      requireLtW ha'.rank uHdr.rank
      requireLtW ht.rank uHdr.rank
  let u1 ← addW u one
  let hasMore ← (u1 <w numNodes)
  sem_when hasMore do
    let r ← callNextW selfId u1 tacticPtr [nhWord, scWord]
    requireEqW r one
  let noMore ← ~w hasMore
  sem_when noMore do
    let qCell ← addW hypTbl numHyps
    let (qS, qT) ← consReadW ⟨qCell.id⟩
    requireLtW qS numNodes
    requireLtW qT numNodes
    let (sW, _) ← consReadW ⟨(← addW ccTbl qS).id⟩
    let (tW, _) ← consReadW ⟨(← addW ccTbl qT).id⟩
    let hs ← CcWitnessHdr.unpackW sW
    let ht ← CcWitnessHdr.unpackW tW
    requireEqW hs.rep ht.rep
  return one

def ccNodeSrc : SemSrc := SemM.regionC 10 "cc_node" 1 2 ccNodeProg

/-- **`R_12: stmt_fold`** (`cost = 1`, `ncarry = 4`). -/
def stmtFoldProg : SemM (W .u64) := do
  let idx    ← arg0W .u64
  let bcWord ← arg1W .u64
  let a0     ← carryInW 0
  let a1     ← carryInW 1
  let a2     ← carryInW 2
  let a3     ← carryInW 3
  let one    ← constW 1#64
  let selfId ← constW 12#64
  let (stmtBase, stmtCells) ← split32W bcWord
  let cell ← addW stmtBase idx
  let (fst, snd) ← consReadW ⟨cell.id⟩
  let (n0, n1, n2, n3) ← hash8W a0 a1 a2 a3 fst snd idx stmtCells
  let idx1 ← addW idx one
  let hasMore ← (idx1 <w stmtCells)
  sem_if hasMore then
    callNextW selfId idx1 bcWord [n0, n1, n2, n3]
  else do
    let hp ← hashAllocW n0 n1 n2 n3
    return ⟨hp.id⟩

def stmtFoldSrc : SemSrc := SemM.regionC 12 "stmt_fold" 1 4 stmtFoldProg

/-- **`R_15: stmt_digest`** (`cost = 1`, `ncarry = 4`): the digest of the problem a run is about.

The first block is `(REFLSTMT, mode, subMode, stmtCells, h0, h1, h2, h3)`; `R_12` then absorbs the
statement cells `2 .. 2 + stmtCells`. `h0..h3` are the header words that say how the checking region
reads those cells (`R_0` takes them from the cells the checker takes them from). The base cell is
fixed at `2`, so a pointer inside the statement is an offset into the statement. -/
def stmtDigestProg : SemM (W .u64) := do
  let msWord    ← arg0W .u64
  let tacticPtr ← arg1W .u64
  let h0        ← carryInW 0
  let h1        ← carryInW 1
  let h2        ← carryInW 2
  let h3        ← carryInW 3
  let z         ← constW 0#64
  let two       ← constW 2#64
  let foldId    ← constW 12#64
  let (mode, subMode) ← split32W msWord
  let (stmtBase, stmtCells) ← consReadW ⟨tacticPtr.id⟩
  requireEqW stmtBase two
  requireLtW z stmtCells
  let dStmt ← constW domReflStmt
  let (i0, i1, i2, i3) ← hash8W dStmt mode subMode stmtCells h0 h1 h2 h3
  let bcWord ← pack32W stmtBase stmtCells
  callW foldId z bcWord [i0, i1, i2, i3]

def stmtDigestSrc : SemSrc := SemM.regionC 15 "stmt_digest" 1 4 stmtDigestProg

/-- **`R_11: bus_export`** (`cost = 1`, `ncarry = 0`): the salted `DRGLINK/BUS/v1` commitment to
`App⁴(Const(predConstId, []), Lit d0, Lit d1, Lit d2, Lit d3)` for the digest `d` stored at
`digPtr`. -/
def busExportProg : SemM (W .u64) := do
  let msWord ← arg0W .u64
  let dbWord ← arg1W .u64
  let z      ← constW 0#64
  let three  ← constW 3#64
  let four   ← constW 4#64
  let five   ← constW 5#64
  let six    ← constW 6#64
  let eight  ← constW 8#64
  let (mode, subMode)     ← split32W msWord
  let (digPtr, busPtr)    ← split32W dbWord
  let (d0, d1, d2, d3) ← hashReadW ⟨digPtr.id⟩
  let (schema, predConstId) ← consReadW ⟨busPtr.id⟩
  let bp1 ← addKW busPtr 1#64
  let (s0, s1) ← consReadW ⟨bp1.id⟩
  let bp2 ← addKW busPtr 2#64
  let (s2, s3) ← consReadW ⟨bp2.id⟩
  let dLvl  ← constW domLvlNode
  let dExpr ← constW domExprNode
  let (nl0, nl1, nl2, nl3) ← hash8W dLvl five z z z z z z
  let (e0, e1, e2, e3) ← hash8W dExpr three predConstId z nl0 nl1 nl2 nl3
  let appLit (acc : W .u64 × W .u64 × W .u64 × W .u64) (d : W .u64) :
      SemM (W .u64 × W .u64 × W .u64 × W .u64) := do
    let (l0, l1, l2, l3) ← hash8W dExpr eight d z z z z z
    let (p0, p1, p2, p3) ← hash8W acc.1 acc.2.1 acc.2.2.1 acc.2.2.2 l0 l1 l2 l3
    hash8W dExpr four p0 p1 p2 p3 z z
  let ea1 ← appLit (e0, e1, e2, e3) d0
  let ea2 ← appLit ea1 d1
  let ea3 ← appLit ea2 d2
  let (eh0, eh1, eh2, eh3) ← appLit ea3 d3
  let dBusA  ← constW domDrglinkA
  let dBusA1 ← constW (domDrglinkA ^^^ 1#64)
  let dBusB  ← constW domDrglinkB
  let (sh0, sh1, sh2, sh3) ← hash8W dBusA dBusB schema s0 s1 s2 s3 six
  let (cl0, cl1, cl2, cl3) ← hash8W sh0 sh1 sh2 sh3 eh0 eh1 eh2 eh3
  let ws0 ← xorW eh0 s0
  let ws1 ← xorW eh1 s1
  let ws2 ← xorW eh2 s2
  let ws3 ← xorW eh3 s3
  let (ch0, ch1, _, _) ← hash8W dBusA1 schema ws0 ws1 ws2 ws3 cl0 cl1
  let dSet ← constW domReflSettle
  let subSh ← shlW subMode 8
  let modeTag ← orW mode subSh
  let (st0, st1, st2, st3) ← hash8W dSet modeTag cl0 cl1 cl2 cl3 ch0 ch1
  let outPtr ← hashAllocW st0 st1 st2 st3
  return ⟨outPtr.id⟩

def busExportSrc : SemSrc := SemM.region 11 "bus_export" 1 busExportProg

/-- **`R_0: reflective_root`** (`cost = 1`, `ncarry = 0`).

Runs the checker of `mode`, then `R_15` on the same tactic header. With `useBus = 0` the settled
root is the problem digest; with `useBus = 1` it is the root `R_11` settles for the exported port.

Header words bound by the digest: LRAT `(mOrig, origLitCount, 0, 0)`, Farkas `(nVars, kIneqs, 0, 0)`,
PAC `(numGens, goalPolyPtr - 2, goalPolyLen, evalR)` with `evalR = 0` in the sparse mode, congruence
closure `(numNodes, numHyps, 0, 0)`. -/
def reflectiveRootProg : SemM (W .u64) := do
  let reqPtr    ← arg0W .consPtr
  let packedHdr ← arg1W .u64
  let z         ← constW 0#64
  let one       ← constW 1#64
  let two       ← constW 2#64
  let lratId    ← constW 1#64
  let farkasId  ← constW 5#64
  let pacId     ← constW 7#64
  let ccId      ← constW 10#64
  let busId     ← constW 11#64
  let digId     ← constW 15#64
  let hdr ← ReflReqHdr.unpackW packedHdr
  let (tacticPtr, busPtr) ← consReadW reqPtr
  let tp1 ← addKW tacticPtr 1#64
  let (hdrFst, hdrSnd) ← consReadW ⟨tp1.id⟩
  let (fstLo, fstHi) ← split32W hdrFst
  let (sndLo, _)     ← split32W hdrSnd
  let ((h0, h1), (h2, h3)) ← sem_match_tag hdr.mode with
  | 0#64 => do
      requireEqW hdr.subMode z
      let r ← callW lratId tacticPtr z []
      requireEqW r one
      return ((fstLo, sndLo), (z, z))
  | 1#64 => do
      requireEqW hdr.subMode z
      let r ← callW farkasId z tacticPtr [z, hdrFst]
      requireEqW r one
      return ((fstLo, fstHi), (z, z))
  | 2#64 => do
      let r ← callW pacId hdr.subMode tacticPtr []
      requireEqW r one
      let goalOff ← subW fstHi two
      let isCrt ← (hdr.subMode === one)
      let evalR ← sem_if isCrt then do
        let tp2 ← addKW tacticPtr 2#64
        let (_, crt4Ptr) ← consReadW ⟨tp2.id⟩
        let (r, _) ← consReadW ⟨crt4Ptr.id⟩
        return r
      else pure z
      return ((fstLo, goalOff), (sndLo, evalR))
  | 3#64 => do
      requireEqW hdr.subMode z
      let (stmtBase, _) ← consReadW ⟨tacticPtr.id⟩
      let scWord ← pack32W stmtBase hdrSnd
      let r ← callW ccId z tacticPtr [hdrFst, scWord]
      requireEqW r one
      return ((fstLo, fstHi), (z, z))
  let msWord ← pack32W hdr.mode hdr.subMode
  let digPtr ← callW digId msWord tacticPtr [h0, h1, h2, h3]
  let useBusFlag ← (hdr.useBus === one)
  sem_if useBusFlag then do
    let dbWord ← pack32W digPtr busPtr
    callW busId msWord dbWord []
  else pure digPtr

def reflectiveRootSrc : SemSrc := SemM.region 0 "reflective_root" 1 reflectiveRootProg

/-- **The Single-Source 16-Region Reflective Tactic `SemBook` (`reflectiveTacticsSemBook`).** -/
def reflectiveTacticsSemBook : SemBook :=
  { name := "reflective_tactics"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs :=
      [ reflectiveRootSrc   -- R_0
      , lratRootSrc         -- R_1
      , rupAssignSrc        -- R_2
      , rupClauseScanSrc    -- R_3
      , lratRupSrc          -- R_4
      , farkasLiaSrc        -- R_5
      , farkasColSrc        -- R_6
      , pacGrobnerSrc       -- R_7
      , pacMergeSrc         -- R_8
      , pacCrt4HornerSrc    -- R_9
      , ccNodeSrc           -- R_10
      , busExportSrc        -- R_11
      , stmtFoldSrc         -- R_12
      , pacMergeDriverSrc   -- R_13
      , pacCrt4SumSrc       -- R_14
      , stmtDigestSrc       -- R_15
      ] }

/-- Emit `reflective_tactics.sembook` and `reflective_tactics_digest.txt` into `outDir`. -/
def emitReflectiveTacticsSemBook (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  let bytes := encodeSemBook reflectiveTacticsSemBook
  let path := s!"{outDir}/reflective_tactics.sembook"
  IO.FS.writeBinFile path bytes
  IO.println s!"SEMBOOK {path} (name={reflectiveTacticsSemBook.name}, regions={reflectiveTacticsSemBook.regions.length}, bytes={bytes.size})"
  for r in reflectiveTacticsSemBook.regions do
    IO.println s!"  region {r.src.regionId} ({r.src.name}): words={r.circuit.numWords}, andRows={r.circuit.andRows.length}, mulRows={r.circuit.mulRows.length}, hashPorts={r.hashPorts.length}, staticPorts={r.staticPorts.length}, effects={r.effects.length}"
  let dg := PanZk.Zkvm.SemVmBookDigest.bookDigest reflectiveTacticsSemBook
  let dgHex := String.join (dg.map PanZk.Zkvm.SemVmBookDigest.hexByte)
  let line := s!"reflective_tactics.sembook {dgHex}\n"
  IO.FS.writeFile s!"{outDir}/reflective_tactics_digest.txt" line
  IO.println s!"BOOKDIGEST {outDir}/reflective_tactics_digest.txt: reflective_tactics.sembook {dgHex}"

/-! ## 4. Automated `SemWPLog` Tactic (`sem_vcgen_log`) & Compositional Gadget WP Rules -/

theorem wpL_mulMod61W {heap : BitVec 64 → BitVec 64 × BitVec 64} {Pcall : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {pW deltaW a b : W .u64} (hp : pW.id < n) (hd : deltaW.id < n) (ha : a.id < n) (hb : b.id < n) :
    SemWPLog heap Pcall V g gVal n es (mulMod61W pW deltaW a b) (fun out n' _ =>
      n < n' ∧ out.id < n' ∧
      (gVal = true →
        (V a.id).toNat < (V pW.id).toNat ∧
        (V b.id).toNat < (V pW.id).toNat ∧
        ((V pW.id).toNat = 2 ^ 61 - (V deltaW.id).toNat →
         1 ≤ (V deltaW.id).toNat → (V deltaW.id).toNat ≤ 229 →
         (V out.id).toNat = ((V a.id).toNat * (V b.id).toNat) % (V pW.id).toNat ∧
         (V out.id).toNat < (V pW.id).toNat))) := by
  unfold mulMod61W
  apply (SemWPLog.ofSemWP (wp_constW 0x1FFF_FFFF_FFFF_FFFF#64)).step; intro m61 n1 _ h1 ⟨hn1, hm61, _, hvm61⟩
  apply (SemWPLog.ofSemWP (wp_requireLtW (Nat.lt_of_lt_of_le ha h1) (Nat.lt_of_lt_of_le hp h1))).step; intro _ n2 _ h2 ⟨hn2, _, hap⟩
  apply (SemWPLog.ofSemWP (wp_requireLtW (Nat.lt_of_lt_of_le hb (Nat.le_trans h1 h2)) (Nat.lt_of_lt_of_le hp (Nat.le_trans h1 h2)))).step; intro _ n3 _ h3 ⟨hn3, _, hbp⟩
  have h13 : n ≤ n3 := Nat.le_trans (Nat.le_trans h1 h2) h3
  apply (wpL_mulW (Nat.lt_of_lt_of_le ha h13) (Nat.lt_of_lt_of_le hb h13)).step; intro lh n4 _ h4 ⟨hn4, hlo, hhi, hvlo, hvhi⟩
  apply (SemWPLog.ofSemWP (wp_andW hlo (Nat.lt_of_lt_of_le hm61 (Nat.le_trans (Nat.le_trans h2 h3) h4)))).step; intro low61 n5 _ h5 ⟨hn5, hlow61, _, hvlow61⟩
  apply (SemWPLog.ofSemWP (wp_shlW (Nat.lt_of_lt_of_le hhi h5))).step; intro hiSh n6 _ h6 ⟨hn6, hhiSh, _, hvhiSh⟩
  apply (SemWPLog.ofSemWP (wp_shrW (Nat.lt_of_lt_of_le hlo (Nat.le_trans h5 h6)))).step; intro loSh n7 _ h7 ⟨hn7, hloSh, _, hvloSh⟩
  apply (SemWPLog.ofSemWP (wp_orW (Nat.lt_of_lt_of_le hhiSh h7) hloSh)).step; intro high61 n8 _ h8 ⟨hn8, hhigh61, _, hvhigh61⟩
  have h18 : n ≤ n8 := Nat.le_trans h13 (Nat.le_trans h4 (Nat.le_trans h5 (Nat.le_trans h6 (Nat.le_trans h7 h8))))
  apply (wpL_mulW hhigh61 (Nat.lt_of_lt_of_le hd h18)).step; intro dlh n9 _ h9 ⟨hn9, hdlo, hdhi, hvdlo, hvdhi⟩
  have hm9 : m61.id < n9 := Nat.lt_of_lt_of_le hm61 (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 (Nat.le_trans h5 (Nat.le_trans h6 (Nat.le_trans h7 (Nat.le_trans h8 h9)))))))
  apply (SemWPLog.ofSemWP (wp_andW hdlo hm9)).step; intro dLow61 n10 _ h10 ⟨hn10, hdLow61, _, hvdLow61⟩
  apply (SemWPLog.ofSemWP (wp_shlW (Nat.lt_of_lt_of_le hdhi h10))).step; intro dHiSh n11 _ h11 ⟨hn11, hdHiSh, _, hvdHiSh⟩
  apply (SemWPLog.ofSemWP (wp_shrW (Nat.lt_of_lt_of_le hdlo (Nat.le_trans h10 h11)))).step; intro dLoSh n12 _ h12 ⟨hn12, hdLoSh, _, hvdLoSh⟩
  apply (SemWPLog.ofSemWP (wp_orW (Nat.lt_of_lt_of_le hdHiSh h12) hdLoSh)).step; intro dHigh61 n13 _ h13' ⟨hn13, hdHigh61, _, hvdHigh61⟩
  have hd13 : deltaW.id < n13 := Nat.lt_of_lt_of_le hd (Nat.le_trans h18 (Nat.le_trans h9 (Nat.le_trans h10 (Nat.le_trans h11 (Nat.le_trans h12 h13')))))
  apply (wpL_mulW hdHigh61 hd13).step; intro elh n14 _ h14 ⟨hn14, helo, _, hvelo, _⟩
  have hlow14 : low61.id < n14 := Nat.lt_of_lt_of_le hlow61 (Nat.le_trans h6 (Nat.le_trans h7 (Nat.le_trans h8 (Nat.le_trans h9 (Nat.le_trans h10 (Nat.le_trans h11 (Nat.le_trans h12 (Nat.le_trans h13' h14))))))))
  have hdLow14 : dLow61.id < n14 := Nat.lt_of_lt_of_le hdLow61 (Nat.le_trans h11 (Nat.le_trans h12 (Nat.le_trans h13' h14)))
  apply (SemWPLog.ofSemWP (wp_addW hlow14 hdLow14)).step; intro s0a n15 _ h15 ⟨hn15, hs0a, _, hvs0a⟩
  apply (SemWPLog.ofSemWP (wp_addW hs0a (Nat.lt_of_lt_of_le helo h15))).step; intro s0 n16 _ h16 ⟨hn16, hs0, _, hvs0⟩
  have hp16 : pW.id < n16 := Nat.lt_of_lt_of_le hp (Nat.le_trans h18 (Nat.le_trans h9 (Nat.le_trans h10 (Nat.le_trans h11 (Nat.le_trans h12 (Nat.le_trans h13' (Nat.le_trans h14 (Nat.le_trans h15 h16))))))))
  apply (SemWPLog.ofSemWP (wp_leW hp16 hs0)).step; intro ge1 n17 _ h17 ⟨hn17, hge1, _, hvge1⟩
  apply (SemWPLog.ofSemWP (wp_subW (Nat.lt_of_lt_of_le hs0 h17) (Nat.lt_of_lt_of_le hp16 h17))).step; intro s0Sub n18 _ h18' ⟨hn18, hs0Sub, _, hvs0Sub⟩
  apply (SemWPLog.ofSemWP (wp_muxW (Nat.lt_of_lt_of_le hge1 h18') hs0Sub (Nat.lt_of_lt_of_le hs0 (Nat.le_trans h17 h18')))).step; intro s1 n19 _ h19 ⟨hn19, hs1, _, hvs1⟩
  have hp19 : pW.id < n19 := Nat.lt_of_lt_of_le hp16 (Nat.le_trans h17 (Nat.le_trans h18' h19))
  apply (SemWPLog.ofSemWP (wp_leW hp19 hs1)).step; intro ge2 n20 _ h20 ⟨hn20, hge2, _, hvge2⟩
  apply (SemWPLog.ofSemWP (wp_subW (Nat.lt_of_lt_of_le hs1 h20) (Nat.lt_of_lt_of_le hp19 h20))).step; intro s1Sub n21 _ h21 ⟨hn21, hs1Sub, _, hvs1Sub⟩
  refine (SemWPLog.ofSemWP (wp_muxW (Nat.lt_of_lt_of_le hge2 h21) hs1Sub (Nat.lt_of_lt_of_le hs1 (Nat.le_trans h20 h21)))).weaken
    fun out n22 _ _ ⟨hn22, hout, _, hvout⟩ => ?_
  refine ⟨by omega, hout, fun hgT => ?_⟩
  have hltA := hap hgT; have hltB := hbp hgT
  refine ⟨hltA, hltB, fun hpEq hd1 hd2 => ?_⟩
  have hsplit61 : ∀ (x : Nat), x < 2 ^ 122 →
      (BitVec.ofNat 64 x &&& 0x1FFF_FFFF_FFFF_FFFF#64).toNat = x % 2 ^ 61 ∧
      ((BitVec.ofNat 64 (x / 2 ^ 64) <<< 3) ||| (BitVec.ofNat 64 x >>> 61)).toNat = x / 2 ^ 61 := by
    intro x hx
    constructor
    · rw [BitVec.toNat_and, BitVec.toNat_ofNat]
      have hm : (0x1FFF_FFFF_FFFF_FFFF#64 : BitVec 64).toNat = 2 ^ 61 - 1 := by decide
      rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide)]
    · have hhi_lt : x / 2 ^ 64 < 2 ^ 58 := by omega
      have hsh1 : (BitVec.ofNat 64 (x / 2 ^ 64) <<< 3).toNat = (x / 2 ^ 64) * 8 := by
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
      have hsh2 : (BitVec.ofNat 64 x >>> 61).toNat = (x % 2 ^ 64) / 2 ^ 61 := by
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      have hdisj : (BitVec.ofNat 64 (x / 2 ^ 64) <<< 3) &&& (BitVec.ofNat 64 x >>> 61) = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
        by_cases h3 : i < 3
        · simp [h3]
        · have : 61 + i ≥ 64 := by omega
          rw [BitVec.getLsbD_of_ge _ _ this]; simp
      have hor := BitVec.add_eq_or_of_and_eq_zero _ _ hdisj
      rw [← hor, BitVec.toNat_add, hsh1, hsh2]
      have hpow : 2 ^ 64 = 2 ^ 61 * 8 := by decide
      have hdiv : x / 2 ^ 61 = (x / 2 ^ 64) * 8 + (x % 2 ^ 64) / 2 ^ 61 := by omega
      rw [← hdiv, Nat.mod_eq_of_lt (by omega)]
  have hprod_lt : (V a.id).toNat * (V b.id).toNat < 2 ^ 122 := by
    have : (V a.id).toNat < 2 ^ 61 := by omega
    have : (V b.id).toNat < 2 ^ 61 := by omega
    have : 2 ^ 61 * 2 ^ 61 = 2 ^ 122 := by decide
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt ‹(V a.id).toNat < 2 ^ 61› ‹(V b.id).toNat < 2 ^ 61›) (Nat.le_of_eq this)
  obtain ⟨hlow1, hhi1⟩ := hsplit61 ((V a.id).toNat * (V b.id).toNat) hprod_lt
  have hvlow1_eq : (V low61.id).toNat = ((V a.id).toNat * (V b.id).toNat) % 2 ^ 61 := by
    rw [hvlow61, hvlo, hvm61]; exact hlow1
  have hvhi1_eq : (V high61.id).toNat = ((V a.id).toNat * (V b.id).toNat) / 2 ^ 61 := by
    rw [hvhigh61, hvhiSh, hvloSh, hvhi, hvlo]; exact hhi1
  have hdprod_lt : (V high61.id).toNat * (V deltaW.id).toNat < 2 ^ 122 := by
    have : (V high61.id).toNat < 2 ^ 61 := by rw [hvhi1_eq]; omega
    have : (V deltaW.id).toNat < 2 ^ 61 := by omega
    have : 2 ^ 61 * 2 ^ 61 = 2 ^ 122 := by decide
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt ‹(V high61.id).toNat < 2 ^ 61› ‹(V deltaW.id).toNat < 2 ^ 61›) (Nat.le_of_eq this)
  obtain ⟨hlow2, hhi2⟩ := hsplit61 ((V high61.id).toNat * (V deltaW.id).toNat) hdprod_lt
  have hvdlow2_eq : (V dLow61.id).toNat = (((V a.id).toNat * (V b.id).toNat) / 2 ^ 61 * (V deltaW.id).toNat) % 2 ^ 61 := by
    rw [hvdLow61, hvdlo, hvm61, ← hvhi1_eq]; exact hlow2
  have hvdhi2_eq : (V dHigh61.id).toNat = (((V a.id).toNat * (V b.id).toNat) / 2 ^ 61 * (V deltaW.id).toNat) / 2 ^ 61 := by
    rw [hvdHigh61, hvdHiSh, hvdLoSh, hvdhi, hvdlo, ← hvhi1_eq]; exact hhi2
  have hdhi_bound : (V dHigh61.id).toNat < 229 := by
    rw [hvdhi2_eq]
    have h1 : (V a.id).toNat * (V b.id).toNat / 2 ^ 61 < 2 ^ 61 := by omega
    have h2 : (V a.id).toNat * (V b.id).toNat / 2 ^ 61 * (V deltaW.id).toNat < 2 ^ 61 * 229 := by
      have := Nat.mul_lt_mul_of_pos_right h1 (show 0 < (V deltaW.id).toNat by omega)
      have := Nat.mul_le_mul_left (2 ^ 61) hd2; omega
    omega
  have hvelo_eq : (V elh.1.id).toNat = (V dHigh61.id).toNat * (V deltaW.id).toNat := by
    rw [hvelo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have := Nat.mul_lt_mul_of_pos_right hdhi_bound (show 0 < (V deltaW.id).toNat by omega)
    have := Nat.mul_le_mul_left 229 hd2; omega
  have hvs0_eq : (V s0.id).toNat =
      ((V a.id).toNat * (V b.id).toNat) % 2 ^ 61 +
      (((V a.id).toNat * (V b.id).toNat) / 2 ^ 61 * (V deltaW.id).toNat) % 2 ^ 61 +
      (((V a.id).toNat * (V b.id).toNat) / 2 ^ 61 * (V deltaW.id).toNat) / 2 ^ 61 * (V deltaW.id).toNat := by
    have hlo1b := Nat.mod_lt ((V a.id).toNat * (V b.id).toNat) (show 0 < 2 ^ 61 by decide)
    have hlo2b := Nat.mod_lt (((V a.id).toNat * (V b.id).toNat) / 2 ^ 61 * (V deltaW.id).toNat) (show 0 < 2 ^ 61 by decide)
    have heb : (V elh.1.id).toNat < 229 * 229 := by
      rw [hvelo_eq]
      have := Nat.mul_lt_mul_of_pos_right hdhi_bound (show 0 < (V deltaW.id).toNat by omega)
      have := Nat.mul_le_mul_left 229 hd2; omega
    rw [hvs0, hvs0a, BitVec.toNat_add, BitVec.toNat_add, hvlow1_eq, hvdlow2_eq,
      Nat.mod_eq_of_lt (by omega), hvelo_eq, hvdhi2_eq, Nat.mod_eq_of_lt (by omega)]
  have hvs1_eq : (V s1.id).toNat = if (V pW.id).toNat ≤ (V s0.id).toNat then (V s0.id).toNat - (V pW.id).toNat else (V s0.id).toNat := by
    rw [hvs1, hvge1, maskOf_getLsbD_zero, hvs0Sub]
    by_cases hle : (V pW.id).toNat ≤ (V s0.id).toNat
    · rw [decide_eq_true hle]; simp only [hle, ↓reduceIte, BitVec.toNat_sub]; have := (V s0.id).isLt; omega
    · rw [decide_eq_false hle]; simp only [hle, Bool.false_eq_true, ↓reduceIte]
  have hvout_eq : (V out.id).toNat = mulMod61Pure (V pW.id).toNat (V deltaW.id).toNat (V a.id).toNat (V b.id).toNat := by
    rw [hvout, hvge2, maskOf_getLsbD_zero, hvs1Sub]
    unfold mulMod61Pure; dsimp only
    rw [← hvs0_eq, ← hvs1_eq]
    by_cases hle : (V pW.id).toNat ≤ (V s1.id).toNat
    · rw [decide_eq_true hle]; simp only [hle, ↓reduceIte, BitVec.toNat_sub]; have := (V s1.id).isLt; omega
    · rw [decide_eq_false hle]; simp only [hle, Bool.false_eq_true, ↓reduceIte]
  rw [hvout_eq]
  exact mulMod61Pure_sound hpEq hd1 hd2 hltA hltB

theorem wpL_addSignedMod61W {heap : BitVec 64 → BitVec 64 × BitVec 64} {Pcall : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {pW acc : W .u64} {sc : SignedCoeffW}
    (hp : pW.id < n) (hacc : acc.id < n) (hsign : sc.sign.id < n) (hmag : sc.mag.id < n) :
    SemWPLog heap Pcall V g gVal n es (addSignedMod61W pW acc sc) (fun out n' _ =>
      n < n' ∧ out.id < n' ∧
      ((V acc.id).toNat < (V pW.id).toNat →
       (V sc.mag.id).toNat < (V pW.id).toNat →
       (V pW.id).toNat < 2 ^ 63 →
       let cInt : Int := if V sc.sign.id = 0#64 then Int.ofNat (V sc.mag.id).toNat else -(Int.ofNat (V sc.mag.id).toNat)
       (V out.id).toNat < (V pW.id).toNat ∧
       Int.ofNat (V out.id).toNat = (Int.ofNat (V acc.id).toNat + cInt) % Int.ofNat (V pW.id).toNat)) := by
  unfold addSignedMod61W
  apply (SemWPLog.ofSemWP (wp_constW 0#64)).step; intro z n1 _ h1 ⟨hn1, hz, _, hvz⟩
  apply (SemWPLog.ofSemWP (wp_isZeroW (Nat.lt_of_lt_of_le hsign h1))).step; intro isPos n2 _ h2 ⟨hn2, hisPos, _, hvisPos⟩
  have h12 := Nat.le_trans h1 h2
  apply (SemWPLog.ofSemWP (wp_isZeroW (Nat.lt_of_lt_of_le hmag h12))).step; intro isMagZ n3 _ h3 ⟨hn3, hisMagZ, _, hvisMagZ⟩
  have h13 := Nat.le_trans h12 h3
  apply (SemWPLog.ofSemWP (wp_subW (Nat.lt_of_lt_of_le hp h13) (Nat.lt_of_lt_of_le hmag h13))).step; intro pSub n4 _ h4 ⟨hn4, hpSub, _, hvpSub⟩
  apply (SemWPLog.ofSemWP (wp_muxW (Nat.lt_of_lt_of_le hisMagZ h4) (Nat.lt_of_lt_of_le hz (Nat.le_trans (Nat.le_trans h2 h3) h4)) hpSub)).step; intro negMod n5 _ h5 ⟨hn5, hnegMod, _, hvnegMod⟩
  have h15 := Nat.le_trans h13 (Nat.le_trans h4 h5)
  apply (SemWPLog.ofSemWP (wp_muxW (Nat.lt_of_lt_of_le hisPos (Nat.le_trans (Nat.le_trans h3 h4) h5)) (Nat.lt_of_lt_of_le hmag h15) hnegMod)).step; intro cMod n6 _ h6 ⟨hn6, hcMod, _, hvcMod⟩
  have h16 := Nat.le_trans h15 h6
  apply (SemWPLog.ofSemWP (wp_addW (Nat.lt_of_lt_of_le hacc h16) hcMod)).step; intro sum n7 _ h7 ⟨hn7, hsum, _, hvsum⟩
  have hp7 := Nat.lt_of_lt_of_le hp (Nat.le_trans h16 h7)
  apply (SemWPLog.ofSemWP (wp_leW hp7 hsum)).step; intro ge n8 _ h8 ⟨hn8, hge, _, hvge⟩
  apply (SemWPLog.ofSemWP (wp_subW (Nat.lt_of_lt_of_le hsum h8) (Nat.lt_of_lt_of_le hp7 h8))).step; intro sumSub n9 _ h9 ⟨hn9, hsumSub, _, hvsumSub⟩
  refine (SemWPLog.ofSemWP (wp_muxW (Nat.lt_of_lt_of_le hge h9) hsumSub (Nat.lt_of_lt_of_le hsum (Nat.le_trans h8 h9)))).weaken
    fun out n10 _ _ ⟨hn10, hout, _, hvout⟩ => ?_
  refine ⟨by omega, hout, fun haccLt hmagLt hpLt => ?_⟩
  have hcMod_lt : (V cMod.id).toNat < (V pW.id).toNat ∧
      (Int.ofNat (V cMod.id).toNat) % Int.ofNat (V pW.id).toNat =
      (if V sc.sign.id = 0#64 then Int.ofNat (V sc.mag.id).toNat else -(Int.ofNat (V sc.mag.id).toNat)) % Int.ofNat (V pW.id).toNat := by
    rw [hvcMod, hvisPos, maskOf_getLsbD_zero]
    by_cases hs : V sc.sign.id = 0#64
    · rw [decide_eq_true hs]; simp [hs, hmagLt]
    · rw [decide_eq_false hs]
      simp only [hs, Bool.false_eq_true, ↓reduceIte, hvnegMod, hvisMagZ, maskOf_getLsbD_zero, hvz, hvpSub]
      by_cases hm : V sc.mag.id = 0#64
      · rw [decide_eq_true hm]; simp only [↓reduceIte]
        have hmz : (V sc.mag.id).toNat = 0 := by rw [hm]; rfl
        have h0lt : (0#64 : BitVec 64).toNat < (V pW.id).toNat := by change 0 < _; omega
        exact ⟨h0lt, by simp [hmz]⟩
      · rw [decide_eq_false hm]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hposM : 0 < (V sc.mag.id).toNat :=
          Nat.pos_of_ne_zero (fun h0 => hm (BitVec.eq_of_toNat_eq (by simpa using h0)))
        have hsubN : (V pW.id - V sc.mag.id).toNat = (V pW.id).toNat - (V sc.mag.id).toNat := by
          rw [BitVec.toNat_sub]; have := (V pW.id).isLt; omega
        rw [hsubN]
        refine ⟨by omega, ?_⟩
        have heqI : Int.ofNat ((V pW.id).toNat - (V sc.mag.id).toNat) =
            -(Int.ofNat (V sc.mag.id).toNat) + Int.ofNat (V pW.id).toNat := by
          have hadd : Int.ofNat ((V pW.id).toNat - (V sc.mag.id).toNat) + Int.ofNat (V sc.mag.id).toNat =
              Int.ofNat (V pW.id).toNat := by
            change Int.ofNat (((V pW.id).toNat - (V sc.mag.id).toNat) + (V sc.mag.id).toNat) = _
            rw [Nat.sub_add_cancel (Nat.le_of_lt hmagLt)]
          omega
        rw [heqI, Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
  have hsumN : (V sum.id).toNat = (V acc.id).toNat + (V cMod.id).toNat := by
    rw [hvsum, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have houtN : (V out.id).toNat = ((V acc.id).toNat + (V cMod.id).toNat) % (V pW.id).toNat ∧
      (V out.id).toNat < (V pW.id).toNat := by
    rw [hvout, hvge, maskOf_getLsbD_zero, hvsumSub]
    by_cases hle : (V pW.id).toNat ≤ (V sum.id).toNat
    · rw [decide_eq_true hle]; simp only [↓reduceIte]
      have hsub : (V sum.id - V pW.id).toNat = (V sum.id).toNat - (V pW.id).toNat := by
        rw [BitVec.toNat_sub]; have := (V sum.id).isLt; omega
      rw [hsub, hsumN]
      have hltp : (V acc.id).toNat + (V cMod.id).toNat - (V pW.id).toNat < (V pW.id).toNat := by omega
      have hmodEq : ((V acc.id).toNat + (V cMod.id).toNat) % (V pW.id).toNat =
          ((V acc.id).toNat + (V cMod.id).toNat - (V pW.id).toNat + (V pW.id).toNat) % (V pW.id).toNat := by
        congr 1; omega
      rw [hmodEq, Nat.add_mod_right, Nat.mod_eq_of_lt hltp]
      exact ⟨rfl, hltp⟩
    · rw [decide_eq_false hle]; simp only [Bool.false_eq_true, ↓reduceIte, hsumN]
      have hltp : (V acc.id).toNat + (V cMod.id).toNat < (V pW.id).toNat := by omega
      exact ⟨(Nat.mod_eq_of_lt hltp).symm, hltp⟩
  refine ⟨houtN.2, ?_⟩
  have h1 : Int.ofNat (V out.id).toNat = (Int.ofNat (V acc.id).toNat + Int.ofNat (V cMod.id).toNat) % Int.ofNat (V pW.id).toNat := by
    rw [houtN.1]; rfl
  rw [h1, Int.add_emod, hcMod_lt.2, ← Int.add_emod]

theorem forall_mem_nil_lt {n : Nat} : ∀ w ∈ ([] : List (W .u64)), w.id < n :=
  fun _ h => nomatch h

theorem forall_mem_cons_lt {n : Nat} {a : W .u64} {l : List (W .u64)}
    (ha : a.id < n) (hl : ∀ w ∈ l, w.id < n) : ∀ w ∈ a :: l, w.id < n := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | h
  · exact ha
  · exact hl w h

theorem lt_0_64_iff_true : (0 < 64) ↔ True := iff_true_intro (by decide)
theorem bv64_zero_toNat : (0#64 : BitVec 64).toNat = 0 := rfl
theorem uint8_toNat_1 : UInt8.toNat 1 = 1 := rfl

section LogVcgenElab
open Lean Meta Elab Tactic

/-- $O(N)$ graph-BFS wire-bound prover (`a.id < n_k ≤ ... ≤ n_m`): eliminates $O(N^3)$ `omega`
blowups on 90-op regions (`pacMergeProg`, `ccNodeProg`), falling back to `sem_omega` only for
initial/constant arithmetic bounds. -/
elab "sem_wire_lt" : tactic => withMainContext do
  evalTactic (← `(tactic| try dsimp only))
  let g ← getMainGoal
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  if tgt.isAppOfArity ``LT.lt 4 && (tgt.getAppArgs)[0]!.isConstOf ``Nat then
    let lhs := (tgt.getAppArgs)[2]!.consumeMData
    let rhs := (tgt.getAppArgs)[3]!.consumeMData
    let lctx ← getLCtx
    let mut edges : Array (Lean.Expr × Lean.Expr × Lean.Expr × Bool) := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      if ty.isAppOfArity ``LT.lt 4 && (ty.getAppArgs)[0]!.isConstOf ``Nat then
        let a := (ty.getAppArgs)[2]!.consumeMData
        let b := (ty.getAppArgs)[3]!.consumeMData
        if a == lhs && b == rhs then
          g.assign (Lean.Expr.fvar decl.fvarId)
          return
        edges := edges.push (a, b, Lean.Expr.fvar decl.fvarId, true)
      else if ty.isAppOfArity ``LE.le 4 && (ty.getAppArgs)[0]!.isConstOf ``Nat then
        let a := (ty.getAppArgs)[2]!.consumeMData
        let b := (ty.getAppArgs)[3]!.consumeMData
        edges := edges.push (a, b, Lean.Expr.fvar decl.fvarId, false)
      else if ty.isAppOfArity ``Eq 3 && (ty.getAppArgs)[0]!.isConstOf ``Nat then
        let a := (ty.getAppArgs)[1]!.consumeMData
        let b := (ty.getAppArgs)[2]!.consumeMData
        let p := Lean.Expr.fvar decl.fvarId
        let pLe ← mkAppM ``Nat.le_of_eq #[p]
        let pSym ← mkAppM ``Nat.le_of_eq #[← mkAppM ``Eq.symm #[p]]
        edges := edges.push (a, b, pLe, false)
        edges := edges.push (b, a, pSym, false)
    let mut queue : Array (Lean.Expr × Lean.Expr × Bool) := #[]
    let mut seenStrict : Array Lean.Expr := #[]
    let mut seenWeak : Array Lean.Expr := #[]
    for (a, b, p, st) in edges do
      if a == lhs then
        if st && b == rhs then
          g.assign p
          return
        if st then
          if !seenStrict.any (· == b) then
            seenStrict := seenStrict.push b
            queue := queue.push (b, p, true)
        else
          if !seenWeak.any (· == b) then
            seenWeak := seenWeak.push b
            queue := queue.push (b, p, false)
    let mut head := 0
    while head < queue.size do
      let (u, pu, stU) := queue[head]!
      head := head + 1
      for (a, b, p, stE) in edges do
        if a == u then
          let stNew := stU || stE
          let pNew ←
            if stU && stE then mkAppM ``Nat.lt_trans #[pu, p]
            else if stU && !stE then mkAppM ``Nat.lt_of_lt_of_le #[pu, p]
            else if !stU && stE then mkAppM ``Nat.lt_of_le_of_lt #[pu, p]
            else mkAppM ``Nat.le_trans #[pu, p]
          if stNew && b == rhs then
            g.assign pNew
            return
          if stNew then
            if !seenStrict.any (· == b) then
              seenStrict := seenStrict.push b
              queue := queue.push (b, pNew, true)
          else
            if !seenWeak.any (· == b) && !seenStrict.any (· == b) then
              seenWeak := seenWeak.push b
              queue := queue.push (b, pNew, false)
  evalTactic (← `(tactic| sem_omega))

/-- $O(1)$ syntactic-head WP symbolic-execution step for `SemWPLog`. -/
elab "sem_vcgen_log_step" : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  unless tgt.isAppOfArity ``SemWPLog 10 do
    throwError "sem_vcgen_log_step: goal is not SemWPLog"
  let m := ((tgt.getAppArgs)[8]!).consumeMData
  if m.isLet then
    evalTactic (← `(tactic| dsimp only))
  else if m.isAppOfArity ``Bind.bind 6 then
    let headOp := ((m.getAppArgs)[4]!).consumeMData
    if headOp.isLet then
      evalTactic (← `(tactic| dsimp only)); return
    match headOp.getAppFn.constName? with
    | some n =>
      if n == ``Bind.bind then
        evalTactic (← `(tactic| rw [sem_bind_assoc]))
      else if n == ``Pure.pure then
        evalTactic (← `(tactic| (rw [sem_pure_bind]; try dsimp only)))
      else if n == ``ifW then
        evalTactic (← `(tactic| dsimp only [ifW, semBranchJoin_unit, semBranchJoin_wire, semBranchJoin_prod]))
      else if n == ``SemBranchJoin.join then
        evalTactic (← `(tactic| dsimp only [semBranchJoin_unit, semBranchJoin_wire, semBranchJoin_prod]))
      else if n == ``whenW then
        evalTactic (← `(tactic| (unfold whenW; refine wpL_withGuard_bind (by sem_wire_lt) (fun _ _ _ _ _ => ?_))))
      else if n == ``withGuard then
        evalTactic (← `(tactic| refine wpL_withGuard_bind (by sem_wire_lt) (fun _ _ _ _ _ => ?_)))
      else if n == ``arg0W then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_arg0W _ (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _, _, _⟩)))
      else if n == ``arg1W then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_arg1W _ (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _, _, _⟩)))
      else if n == ``carryInW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_carryInW _ _ (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _, _, _⟩)))
      else if n == ``constW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_constW _)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``xorW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_xorW (by sem_wire_lt) (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``andW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_andW (by sem_wire_lt) (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``orW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_orW (by sem_wire_lt) (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``notW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_notW (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``shlW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_shlW (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``shrW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_shrW (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``addW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_addW (by sem_wire_lt) (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``subW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_subW (by sem_wire_lt) (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``addKW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_addKW (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``subKW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_subKW (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``isZeroW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_isZeroW (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``neZeroW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_neZeroW (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``eqW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_eqW (by sem_wire_lt) (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``ltW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_ltW (by sem_wire_lt) (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``leW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_leW (by sem_wire_lt) (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``muxW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_muxW (by sem_wire_lt) (by sem_wire_lt) (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``requireW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_requireW (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``requireEqW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_requireEqW (by sem_wire_lt) (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``requireLtW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_requireLtW (by sem_wire_lt) (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``requireLeW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_requireLeW (by sem_wire_lt) (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``extractFieldW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_extractFieldW (by sem_wire_lt) (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``requireZeroFieldW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_requireZeroFieldW (by sem_wire_lt) (by sem_wire_lt))).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``pack32W then
        evalTactic (← `(tactic| (refine (wpL_pack32W (by sem_wire_lt) (by sem_wire_lt)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``split32W then
        evalTactic (← `(tactic| (refine (wpL_split32W (by sem_wire_lt)).step ?_; intro _ _ _ _ ⟨_, _, _, _, _⟩)))
      else if n == ``mulW then
        evalTactic (← `(tactic| (refine (wpL_mulW (by sem_wire_lt) (by sem_wire_lt)).step ?_; intro _ _ _ _ ⟨_, _, _, _, _⟩)))
      else if n == ``mulMod61W then
        evalTactic (← `(tactic| (refine (wpL_mulMod61W (by sem_wire_lt) (by sem_wire_lt) (by sem_wire_lt) (by sem_wire_lt)).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``addSignedMod61W then
        evalTactic (← `(tactic| (refine (wpL_addSignedMod61W (by sem_wire_lt) (by sem_wire_lt) (by sem_wire_lt) (by sem_wire_lt)).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``consReadW then
        evalTactic (← `(tactic| (refine (wpL_consReadW (by sem_wire_lt)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``consAllocW then
        evalTactic (← `(tactic| (refine (wpL_consAllocW (by sem_wire_lt) (by sem_wire_lt)).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``callW then
        evalTactic (← `(tactic| (refine (wpL_call_generic (adj := false) (by sem_wire_lt) (by sem_wire_lt) (by sem_wire_lt) (by repeat (first | exact forall_mem_nil_lt | refine forall_mem_cons_lt (by sem_wire_lt) ?_))).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``callNextW then
        evalTactic (← `(tactic| (refine (wpL_call_generic (adj := true) (by sem_wire_lt) (by sem_wire_lt) (by sem_wire_lt) (by repeat (first | exact forall_mem_nil_lt | refine forall_mem_cons_lt (by sem_wire_lt) ?_))).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``callRow0W then
        evalTactic (← `(tactic| (refine (wpL_callRow0W (by sem_wire_lt) (by sem_wire_lt) (by repeat (first | exact forall_mem_nil_lt | refine forall_mem_cons_lt (by sem_wire_lt) ?_))).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``lookW then
        evalTactic (← `(tactic| (refine (wpL_lookW (by sem_wire_lt) (by sem_wire_lt) (by repeat (first | exact forall_mem_nil_lt | refine forall_mem_cons_lt (by sem_wire_lt) ?_))).step ?_; intro _ _ _ _ ⟨_, _, _, _, _, _⟩)))
      else
        throwError s!"sem_vcgen_log_step: unhandled head op '{n}'"
    | none => throwError "sem_vcgen_log_step: non-constant head op"
  else
    match m.getAppFn.constName? with
    | some n =>
      if n == ``Pure.pure then
        evalTactic (← `(tactic| (refine SemWPLog.pure (fun _ _ _ => ?_); try intro _)))
      else if n == ``ifW then
        evalTactic (← `(tactic| dsimp only [ifW, semBranchJoin_unit, semBranchJoin_wire, semBranchJoin_prod]))
      else if n == ``SemBranchJoin.join then
        evalTactic (← `(tactic| dsimp only [semBranchJoin_unit, semBranchJoin_wire, semBranchJoin_prod]))
      else if n == ``whenW then
        evalTactic (← `(tactic| (unfold whenW; refine wpL_withGuard_tail (by sem_wire_lt) (fun _ _ _ _ _ => ?_))))
      else if n == ``withGuard then
        evalTactic (← `(tactic| refine wpL_withGuard_tail (by sem_wire_lt) (fun _ _ _ _ _ => ?_)))
      else if n == ``muxW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_muxW (by sem_wire_lt) (by sem_wire_lt) (by sem_wire_lt))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_); try intro _)))
      else if n == ``consReadW then
        evalTactic (← `(tactic| (refine (wpL_consReadW (by sem_wire_lt)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_); try intro _)))
      else if n == ``consAllocW then
        evalTactic (← `(tactic| (refine (wpL_consAllocW (by sem_wire_lt) (by sem_wire_lt)).weaken (fun _ _ _ _ ⟨_, _, _⟩ => ?_); try intro _)))
      else if n == ``callW then
        evalTactic (← `(tactic| (refine (wpL_call_generic (adj := false) (by sem_wire_lt) (by sem_wire_lt) (by sem_wire_lt) (by repeat (first | exact forall_mem_nil_lt | refine forall_mem_cons_lt (by sem_wire_lt) ?_))).weaken (fun _ _ _ _ ⟨_, _, _⟩ => ?_); try intro _)))
      else if n == ``callNextW then
        evalTactic (← `(tactic| (refine (wpL_call_generic (adj := true) (by sem_wire_lt) (by sem_wire_lt) (by sem_wire_lt) (by repeat (first | exact forall_mem_nil_lt | refine forall_mem_cons_lt (by sem_wire_lt) ?_))).weaken (fun _ _ _ _ ⟨_, _, _⟩ => ?_); try intro _)))
      else if n == ``callRow0W then
        evalTactic (← `(tactic| (refine (wpL_callRow0W (by sem_wire_lt) (by sem_wire_lt) (by repeat (first | exact forall_mem_nil_lt | refine forall_mem_cons_lt (by sem_wire_lt) ?_))).weaken (fun _ _ _ _ ⟨_, _, _⟩ => ?_); try intro _)))
      else if n == ``requireEqW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_requireEqW (by sem_wire_lt) (by sem_wire_lt))).weaken (fun _ _ _ _ ⟨_, _, _⟩ => ?_); try intro _)))
      else if n == ``requireLtW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_requireLtW (by sem_wire_lt) (by sem_wire_lt))).weaken (fun _ _ _ _ ⟨_, _, _⟩ => ?_); try intro _)))
      else if n == ``requireLeW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_requireLeW (by sem_wire_lt) (by sem_wire_lt))).weaken (fun _ _ _ _ ⟨_, _, _⟩ => ?_); try intro _)))
      else if n == ``requireW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_requireW (by sem_wire_lt))).weaken (fun _ _ _ _ ⟨_, _, _⟩ => ?_); try intro _)))
      else if n == ``requireZeroFieldW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_requireZeroFieldW (by sem_wire_lt) (by sem_wire_lt))).weaken (fun _ _ _ _ ⟨_, _, _⟩ => ?_); try intro _)))
      else if n == ``addW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_addW (by sem_wire_lt) (by sem_wire_lt))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_); try intro _)))
      else if n == ``subW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_subW (by sem_wire_lt) (by sem_wire_lt))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_); try intro _)))
      else if n == ``orW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_orW (by sem_wire_lt) (by sem_wire_lt))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_); try intro _)))
      else if n == ``andW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_andW (by sem_wire_lt) (by sem_wire_lt))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_); try intro _)))
      else if n == ``xorW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_xorW (by sem_wire_lt) (by sem_wire_lt))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_); try intro _)))
      else if n == ``notW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_notW (by sem_wire_lt))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_); try intro _)))
      else if n == ``shlW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_shlW (by sem_wire_lt))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_); try intro _)))
      else if n == ``shrW then
        evalTactic (← `(tactic| (refine (SemWPLog.ofSemWP (wp_shrW (by sem_wire_lt))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_); try intro _)))
      else if n == ``pack32W then
        evalTactic (← `(tactic| (refine (wpL_pack32W (by sem_wire_lt) (by sem_wire_lt)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_); try intro _)))
      else if n == ``split32W then
        evalTactic (← `(tactic| (refine (wpL_split32W (by sem_wire_lt)).weaken (fun _ _ _ _ ⟨_, _, _, _, _⟩ => ?_); try intro _)))
      else if n == ``mulMod61W then
        evalTactic (← `(tactic| (refine (wpL_mulMod61W (by sem_wire_lt) (by sem_wire_lt) (by sem_wire_lt) (by sem_wire_lt)).weaken (fun _ _ _ _ ⟨_, _, _⟩ => ?_); try intro _)))
      else if n == ``addSignedMod61W then
        evalTactic (← `(tactic| (refine (wpL_addSignedMod61W (by sem_wire_lt) (by sem_wire_lt) (by sem_wire_lt) (by sem_wire_lt)).weaken (fun _ _ _ _ ⟨_, _, _⟩ => ?_); try intro _)))
      else
        throwError s!"sem_vcgen_log_step: unhandled tail op '{n}'"
    | none => throwError "sem_vcgen_log_step: non-constant tail op"

elab "sem_vcgen_log_assert_done" : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  if tgt.isAppOfArity ``SemWPLog 10 then
    evalTactic (← `(tactic| sem_vcgen_log_step))

/-- Acyclic one-pass wire eliminator: substitutes every `V w = rhs` equality throughout all
remaining hypotheses and drops wire-bound `Nat` noise so downstream proofs run in milliseconds. -/
elab "sem_elim_wires_once" : tactic => withMainContext do
  let lctx ← getLCtx
  let mut vFVar? : Option FVarId := none
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if ty.isForall && ty.bindingDomain!.isConstOf ``Nat && ty.bindingBody!.isAppOf ``BitVec then
      vFVar? := some decl.fvarId
  let some vId := vFVar? | throwError "sem_elim_wires: no `V : Nat → BitVec 64` in context"
  let mut thms : SimpTheorems := {}
  thms ← thms.addConst ``List.map_cons
  thms ← thms.addConst ``List.map_nil
  thms ← thms.addConst ``BitVec.getLsbD_or
  thms ← thms.addConst ``BitVec.getLsbD_and
  thms ← thms.addConst ``BitVec.getLsbD_not
  thms ← thms.addConst ``maskOf_getLsbD_zero
  thms ← thms.addConst ``Bool.true_and
  thms ← thms.addConst ``Bool.and_true
  thms ← thms.addConst ``Bool.false_and
  thms ← thms.addConst ``Bool.and_false
  thms ← thms.addConst ``Bool.or_eq_true
  thms ← thms.addConst ``Bool.and_eq_true
  thms ← thms.addConst ``Bool.not_eq_true'
  thms ← thms.addConst ``decide_eq_true_eq
  thms ← thms.addConst ``decide_eq_false_iff_not
  thms ← thms.addConst ``true_implies
  thms ← thms.addConst ``false_implies
  thms ← thms.addConst ``and_true
  thms ← thms.addConst ``true_and
  thms ← thms.addConst ``not_true_eq_false
  thms ← thms.addConst ``not_false_eq_true
  thms ← thms.addConst ``ite_true
  thms ← thms.addConst ``ite_false
  let mut deadIds : Array FVarId := #[]
  let mut keepIds : Array FVarId := #[]
  let mut seenWireLHS : Array Lean.Expr := #[]
  for decl in lctx do
    if decl.isImplementationDetail then continue
    if decl.fvarId == vId then continue
    let ty ← instantiateMVars decl.type
    let isVEq :=
      if ty.isAppOfArity ``Eq 3 then
        let lhs := (ty.getAppArgs)[1]!.consumeMData
        lhs.isApp && lhs.getAppFn == Lean.Expr.fvar vId && !seenWireLHS.any (· == lhs)
      else false
    let isVEqPair :=
      if ty.isAppOfArity ``And 2 then
        let a := (ty.getAppArgs)[0]!.consumeMData
        let b := (ty.getAppArgs)[1]!.consumeMData
        a.isAppOfArity ``Eq 3 && ((a.getAppArgs)[1]!.consumeMData).getAppFn == Lean.Expr.fvar vId &&
        b.isAppOfArity ``Eq 3 && ((b.getAppArgs)[1]!.consumeMData).getAppFn == Lean.Expr.fvar vId &&
        !seenWireLHS.any (· == (a.getAppArgs)[1]!.consumeMData) &&
        !seenWireLHS.any (· == (b.getAppArgs)[1]!.consumeMData)
      else false
    let isIdEq :=
      if ty.isAppOfArity ``Eq 3 then
        let lhs := (ty.getAppArgs)[1]!.consumeMData
        lhs.isAppOf ``W.id
      else false
    let isDeadEq :=
      if ty.isAppOfArity ``Eq 3 then
        let lhs := (ty.getAppArgs)[1]!.consumeMData
        let ty0 := (ty.getAppArgs)[0]!.consumeMData
        ty0.isConstOf ``ESt || lhs.isAppOf ``ESt.log ||
        (decl.userName.hasMacroScopes && ty0.isConstOf ``Nat)
      else false
    let isEvalNoise :=
      !decl.isLet &&
      (ty.find? (fun e =>
        e.isConstOf ``evalSrc || e.isConstOf ``SemBook.srcs || e.isConstOf ``SemSrc.ncarry ||
        e.isConstOf ``SemSrc.regionId || e.isConstOf ``LogOk || e.isConstOf ``ReplyOk ||
        e.isConstOf ``Agree || e.isConstOf ``ESt.vals || e.isConstOf ``ESt.status)).isSome
    let isWireBound :=
      decl.userName.hasMacroScopes &&
      (ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``LE.le 4) &&
      (ty.getAppArgs)[0]!.isConstOf ``Nat &&
      (ty.find? (fun e => e.isConstOf ``BitVec.toNat || e.isConstOf ``List.length)).isNone
    if isVEq then
      seenWireLHS := seenWireLHS.push (ty.getAppArgs)[1]!.consumeMData
      thms ← thms.add (.fvar decl.fvarId) #[] (Lean.Expr.fvar decl.fvarId)
      deadIds := deadIds.push decl.fvarId
    else if isIdEq then
      thms ← thms.add (.fvar decl.fvarId) #[] (Lean.Expr.fvar decl.fvarId)
      deadIds := deadIds.push decl.fvarId
    else if isVEqPair then
      let f := Lean.Expr.fvar decl.fvarId
      let a := (ty.getAppArgs)[0]!.consumeMData
      let b := (ty.getAppArgs)[1]!.consumeMData
      seenWireLHS := seenWireLHS.push (a.getAppArgs)[1]!.consumeMData
      seenWireLHS := seenWireLHS.push (b.getAppArgs)[1]!.consumeMData
      thms ← thms.add (.fvar decl.fvarId) #[] (mkApp3 (mkConst ``And.left) a b f)
      thms ← thms.add (.fvar decl.fvarId) #[] (mkApp3 (mkConst ``And.right) a b f)
      deadIds := deadIds.push decl.fvarId
    else if isWireBound || isDeadEq || isEvalNoise then
      deadIds := deadIds.push decl.fvarId
    else if !decl.isLet && decl.userName.hasMacroScopes then
      if ty.containsFVar vId && ty.isForall && ty.bindingDomain!.isConstOf ``Nat then
        deadIds := deadIds.push decl.fvarId
      else if ty.containsFVar vId ||
          (ty.find? (fun e => e.isConstOf ``maskOf || e.isConstOf ``True || e.isConstOf ``False || e.isConstOf ``ite)).isSome then
        keepIds := keepIds.push decl.fvarId
    else if !decl.isLet && ty.containsFVar vId then
      if ty.isForall && ty.bindingDomain!.isConstOf ``Nat then
        deadIds := deadIds.push decl.fvarId
      else
        keepIds := keepIds.push decl.fvarId
  let mut g ← getMainGoal
  let tgt ← instantiateMVars (← getMainTarget)
  let simpTgt := tgt.containsFVar vId
  if !keepIds.isEmpty || simpTgt then
    thms ← thms.addConst ``lt_0_64_iff_true
    thms ← thms.addConst ``bv64_zero_toNat
    thms ← thms.addConst ``uint8_toNat_1
    let ctx ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[thms])
    let (res?, _) ← simpGoal g ctx (simplifyTarget := simpTgt) (fvarIdsToSimp := keepIds)
    match res? with
    | none => replaceMainGoal []; return
    | some (_, g') => g := g'
  for fid in deadIds.reverse do
    try
      g ← g.clear fid
    catch _ => pure ()
  replaceMainGoal [g]

macro "sem_elim_wires" : tactic =>
  `(tactic| (sem_elim_wires_once; sem_elim_wires_once; sem_elim_wires_once))

end LogVcgenElab

macro "sem_vcgen_log" : tactic => `(tactic| (
  try dsimp only [ifW, whenW, semBranchJoin_unit, semBranchJoin_wire, semBranchJoin_prod]
  repeat sem_vcgen_log_step
  sem_vcgen_log_assert_done
  try simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    maskOf_getLsbD_zero, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, true_implies] at *
))

/-! ### 4.1 Structural Book Theorems -/

/-- Every region of `reflectiveTacticsSemBook` pays `1 ≤ cost < 2^64`. -/
theorem reflectiveTacticsSemBook_costs :
    ∀ s ∈ reflectiveTacticsSemBook.srcs, 1 ≤ s.cost ∧ s.cost < 2 ^ 64 := by
  intro s hs
  simp only [reflectiveTacticsSemBook, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [reflectiveRootSrc, SemM.region, (semRegionC_no_slots 0 "reflective_root" 1 0 reflectiveRootProg).1]; exact ⟨Nat.le_refl 1, by decide⟩
  · rw [lratRootSrc, SemM.region, (semRegionC_no_slots 1 "lrat_root" 1 0 lratRootProg).1]; exact ⟨Nat.le_refl 1, by decide⟩
  · rw [rupAssignSrc, (semRegionC_no_slots 2 "rup_assign" 1 2 rupAssignProg).1]; exact ⟨Nat.le_refl 1, by decide⟩
  · rw [rupClauseScanSrc, (semRegionC_no_slots 3 "rup_clause_scan" 1 3 rupClauseScanProg).1]; exact ⟨Nat.le_refl 1, by decide⟩
  · rw [lratRupSrc, (semRegionC_no_slots 4 "lrat_rup" 1 3 lratRupProg).1]; exact ⟨Nat.le_refl 1, by decide⟩
  · rw [farkasLiaSrc, (semRegionC_no_slots 5 "farkas_lia" 1 2 farkasLiaProg).1]; exact ⟨Nat.le_refl 1, by decide⟩
  · rw [farkasColSrc, (semRegionC_no_slots 6 "farkas_col" 1 3 farkasColProg).1]; exact ⟨Nat.le_refl 1, by decide⟩
  · rw [pacGrobnerSrc, SemM.region, (semRegionC_no_slots 7 "pac_grobner" 1 0 pacGrobnerProg).1]; exact ⟨Nat.le_refl 1, by decide⟩
  · rw [pacMergeSrc, (semRegionC_no_slots 8 "pac_merge" 1 4 pacMergeProg).1]; exact ⟨Nat.le_refl 1, by decide⟩
  · rw [pacCrt4HornerSrc, (semRegionC_no_slots 9 "pac_crt4_horner" 1 3 pacCrt4HornerProg).1]; exact ⟨Nat.le_refl 1, by decide⟩
  · rw [ccNodeSrc, (semRegionC_no_slots 10 "cc_node" 1 2 ccNodeProg).1]; exact ⟨Nat.le_refl 1, by decide⟩
  · rw [busExportSrc, SemM.region, (semRegionC_no_slots 11 "bus_export" 1 0 busExportProg).1]; exact ⟨Nat.le_refl 1, by decide⟩
  · rw [stmtFoldSrc, (semRegionC_no_slots 12 "stmt_fold" 1 4 stmtFoldProg).1]; exact ⟨Nat.le_refl 1, by decide⟩
  · rw [pacMergeDriverSrc, (semRegionC_no_slots 13 "pac_merge_driver" 1 2 pacMergeDriverProg).1]; exact ⟨Nat.le_refl 1, by decide⟩
  · rw [pacCrt4SumSrc, (semRegionC_no_slots 14 "pac_crt4_sum" 1 4 pacCrt4SumProg).1]; exact ⟨Nat.le_refl 1, by decide⟩
  · rw [stmtDigestSrc, (semRegionC_no_slots 15 "stmt_digest" 1 4 stmtDigestProg).1]; exact ⟨Nat.le_refl 1, by decide⟩

/-- **Characteristic-2 Impossibility Structural Guarantee:**
ZERO operations in ANY region of `reflectiveTacticsSemBook` touch `GF(2^320)` (`op.noField = true`). -/
theorem reflectiveTacticsSemBook_zero_char2_field_ops :
    ∀ s ∈ reflectiveTacticsSemBook.srcs, ∀ op ∈ s.ops, op.noField = true := by
  intro s hs
  simp only [reflectiveTacticsSemBook, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [reflectiveRootSrc, SemM.region, (semRegionC_no_slots 0 "reflective_root" 1 0 reflectiveRootProg).1]; exact (semRegionC_no_slots 0 "reflective_root" 1 0 reflectiveRootProg).2.1
  · rw [lratRootSrc, SemM.region, (semRegionC_no_slots 1 "lrat_root" 1 0 lratRootProg).1]; exact (semRegionC_no_slots 1 "lrat_root" 1 0 lratRootProg).2.1
  · rw [rupAssignSrc, (semRegionC_no_slots 2 "rup_assign" 1 2 rupAssignProg).1]; exact (semRegionC_no_slots 2 "rup_assign" 1 2 rupAssignProg).2.1
  · rw [rupClauseScanSrc, (semRegionC_no_slots 3 "rup_clause_scan" 1 3 rupClauseScanProg).1]; exact (semRegionC_no_slots 3 "rup_clause_scan" 1 3 rupClauseScanProg).2.1
  · rw [lratRupSrc, (semRegionC_no_slots 4 "lrat_rup" 1 3 lratRupProg).1]; exact (semRegionC_no_slots 4 "lrat_rup" 1 3 lratRupProg).2.1
  · rw [farkasLiaSrc, (semRegionC_no_slots 5 "farkas_lia" 1 2 farkasLiaProg).1]; exact (semRegionC_no_slots 5 "farkas_lia" 1 2 farkasLiaProg).2.1
  · rw [farkasColSrc, (semRegionC_no_slots 6 "farkas_col" 1 3 farkasColProg).1]; exact (semRegionC_no_slots 6 "farkas_col" 1 3 farkasColProg).2.1
  · rw [pacGrobnerSrc, SemM.region, (semRegionC_no_slots 7 "pac_grobner" 1 0 pacGrobnerProg).1]; exact (semRegionC_no_slots 7 "pac_grobner" 1 0 pacGrobnerProg).2.1
  · rw [pacMergeSrc, (semRegionC_no_slots 8 "pac_merge" 1 4 pacMergeProg).1]; exact (semRegionC_no_slots 8 "pac_merge" 1 4 pacMergeProg).2.1
  · rw [pacCrt4HornerSrc, (semRegionC_no_slots 9 "pac_crt4_horner" 1 3 pacCrt4HornerProg).1]; exact (semRegionC_no_slots 9 "pac_crt4_horner" 1 3 pacCrt4HornerProg).2.1
  · rw [ccNodeSrc, (semRegionC_no_slots 10 "cc_node" 1 2 ccNodeProg).1]; exact (semRegionC_no_slots 10 "cc_node" 1 2 ccNodeProg).2.1
  · rw [busExportSrc, SemM.region, (semRegionC_no_slots 11 "bus_export" 1 0 busExportProg).1]; exact (semRegionC_no_slots 11 "bus_export" 1 0 busExportProg).2.1
  · rw [stmtFoldSrc, (semRegionC_no_slots 12 "stmt_fold" 1 4 stmtFoldProg).1]; exact (semRegionC_no_slots 12 "stmt_fold" 1 4 stmtFoldProg).2.1
  · rw [pacMergeDriverSrc, (semRegionC_no_slots 13 "pac_merge_driver" 1 2 pacMergeDriverProg).1]; exact (semRegionC_no_slots 13 "pac_merge_driver" 1 2 pacMergeDriverProg).2.1
  · rw [pacCrt4SumSrc, (semRegionC_no_slots 14 "pac_crt4_sum" 1 4 pacCrt4SumProg).1]; exact (semRegionC_no_slots 14 "pac_crt4_sum" 1 4 pacCrt4SumProg).2.1
  · rw [stmtDigestSrc, (semRegionC_no_slots 15 "stmt_digest" 1 4 stmtDigestProg).1]; exact (semRegionC_no_slots 15 "stmt_digest" 1 4 stmtDigestProg).2.1

def isNoHashOp : SOp → Bool
  | .hash _ _ => false
  | .hashAl _ _ => false
  | _ => true

def isNoMulOp : SOp → Bool
  | .mul _ _ => false
  | .block _ _ => false
  | _ => true

/-- The checking regions (`R_0 .. R_10`, `R_13`, `R_14`) contain no sponge hash instruction: only the
statement digest (`R_12`, `R_15`) and the export (`R_11`) hash. -/
theorem reflectiveTacticsSemBook_core_zero_hashes :
    ∀ s ∈ reflectiveTacticsSemBook.srcs, s.regionId ≠ 11 → s.regionId ≠ 12 → s.regionId ≠ 15 →
      s.ops.all isNoHashOp = true := by
  intro s hs h11 h12 h15
  simp only [reflectiveTacticsSemBook, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [reflectiveRootSrc, SemM.region, (semRegionC_no_slots 0 "reflective_root" 1 0 reflectiveRootProg).1]; decide +kernel
  · rw [lratRootSrc, SemM.region, (semRegionC_no_slots 1 "lrat_root" 1 0 lratRootProg).1]; decide +kernel
  · rw [rupAssignSrc, (semRegionC_no_slots 2 "rup_assign" 1 2 rupAssignProg).1]; decide +kernel
  · rw [rupClauseScanSrc, (semRegionC_no_slots 3 "rup_clause_scan" 1 3 rupClauseScanProg).1]; decide +kernel
  · rw [lratRupSrc, (semRegionC_no_slots 4 "lrat_rup" 1 3 lratRupProg).1]; decide +kernel
  · rw [farkasLiaSrc, (semRegionC_no_slots 5 "farkas_lia" 1 2 farkasLiaProg).1]; decide +kernel
  · rw [farkasColSrc, (semRegionC_no_slots 6 "farkas_col" 1 3 farkasColProg).1]; decide +kernel
  · rw [pacGrobnerSrc, SemM.region, (semRegionC_no_slots 7 "pac_grobner" 1 0 pacGrobnerProg).1]; decide +kernel
  · rw [pacMergeSrc, (semRegionC_no_slots 8 "pac_merge" 1 4 pacMergeProg).1]; decide +kernel
  · rw [pacCrt4HornerSrc, (semRegionC_no_slots 9 "pac_crt4_horner" 1 3 pacCrt4HornerProg).1]; decide +kernel
  · rw [ccNodeSrc, (semRegionC_no_slots 10 "cc_node" 1 2 ccNodeProg).1]; decide +kernel
  · rw [busExportSrc, SemM.region, (semRegionC_no_slots 11 "bus_export" 1 0 busExportProg).1] at h11; exact absurd rfl h11
  · rw [stmtFoldSrc, (semRegionC_no_slots 12 "stmt_fold" 1 4 stmtFoldProg).1] at h12; exact absurd rfl h12
  · rw [pacMergeDriverSrc, (semRegionC_no_slots 13 "pac_merge_driver" 1 2 pacMergeDriverProg).1]; decide +kernel
  · rw [pacCrt4SumSrc, (semRegionC_no_slots 14 "pac_crt4_sum" 1 4 pacCrt4SumProg).1]; decide +kernel
  · rw [stmtDigestSrc, (semRegionC_no_slots 15 "stmt_digest" 1 4 stmtDigestProg).1] at h15; exact absurd rfl h15

/-- **`IntMul` Isolation Theorem (`reflectiveTacticsSemBook_mul_isolation`):**
Only `R_6`, `R_8`, `R_9`, and `R_14` emit `IntMulCo` rows; `R_lrat_rup` and `R_cc_node` emit `0`. -/
theorem reflectiveTacticsSemBook_mul_isolation :
    ∀ s ∈ reflectiveTacticsSemBook.srcs,
      s.regionId ≠ 6 → s.regionId ≠ 8 → s.regionId ≠ 9 → s.regionId ≠ 14 →
      s.ops.all isNoMulOp = true := by
  intro s hs h6 h8 h9 h14
  simp only [reflectiveTacticsSemBook, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [reflectiveRootSrc, SemM.region, (semRegionC_no_slots 0 "reflective_root" 1 0 reflectiveRootProg).1]; decide +kernel
  · rw [lratRootSrc, SemM.region, (semRegionC_no_slots 1 "lrat_root" 1 0 lratRootProg).1]; decide +kernel
  · rw [rupAssignSrc, (semRegionC_no_slots 2 "rup_assign" 1 2 rupAssignProg).1]; decide +kernel
  · rw [rupClauseScanSrc, (semRegionC_no_slots 3 "rup_clause_scan" 1 3 rupClauseScanProg).1]; decide +kernel
  · rw [lratRupSrc, (semRegionC_no_slots 4 "lrat_rup" 1 3 lratRupProg).1]; decide +kernel
  · rw [farkasLiaSrc, (semRegionC_no_slots 5 "farkas_lia" 1 2 farkasLiaProg).1]; decide +kernel
  · rw [farkasColSrc, (semRegionC_no_slots 6 "farkas_col" 1 3 farkasColProg).1] at h6; exact absurd rfl h6
  · rw [pacGrobnerSrc, SemM.region, (semRegionC_no_slots 7 "pac_grobner" 1 0 pacGrobnerProg).1]; decide +kernel
  · rw [pacMergeSrc, (semRegionC_no_slots 8 "pac_merge" 1 4 pacMergeProg).1] at h8; exact absurd rfl h8
  · rw [pacCrt4HornerSrc, (semRegionC_no_slots 9 "pac_crt4_horner" 1 3 pacCrt4HornerProg).1] at h9; exact absurd rfl h9
  · rw [ccNodeSrc, (semRegionC_no_slots 10 "cc_node" 1 2 ccNodeProg).1]; decide +kernel
  · rw [busExportSrc, SemM.region, (semRegionC_no_slots 11 "bus_export" 1 0 busExportProg).1]; decide +kernel
  · rw [stmtFoldSrc, (semRegionC_no_slots 12 "stmt_fold" 1 4 stmtFoldProg).1]; decide +kernel
  · rw [pacMergeDriverSrc, (semRegionC_no_slots 13 "pac_merge_driver" 1 2 pacMergeDriverProg).1]; decide +kernel
  · rw [pacCrt4SumSrc, (semRegionC_no_slots 14 "pac_crt4_sum" 1 4 pacCrt4SumProg).1] at h14; exact absurd rfl h14
  · rw [stmtDigestSrc, (semRegionC_no_slots 15 "stmt_digest" 1 4 stmtDigestProg).1]; decide +kernel

/-- **`SP.look` Presence Witness (`lratRup_has_static_look`):**
`R_4: lrat_rup` contains a keyed static read (`SOp.look`) targeting `R_2: rup_assign` at `.shift 1`. -/
theorem lratRup_has_static_look :
    lratRupSrc.ops.any (fun op => match op with
      | .look _ 2 (.shift 1) _ _ _ => true
      | _ => false) = true := by
  rw [lratRupSrc, (semRegionC_no_slots 4 "lrat_rup" 1 3 lratRupProg).1]
  decide +kernel

/-! ### 4.2 Shared `BookSem` & BitVec Helpers for Soundness Proofs -/

theorem regionId_eq_of_semM {α : SemTy} (rid : Nat) (name : String) (cost ncarry : Nat)
    (prog : SemM (W α)) :
    (SemM.regionC rid name cost ncarry prog).regionId = rid := by
  rw [(semRegionC_no_slots rid name cost ncarry prog).1]

theorem src_of_regionId {src : SemSrc} (hmem : src ∈ reflectiveTacticsSemBook.srcs) :
    (BitVec.ofNat 64 src.regionId = 0#64 → src = reflectiveRootSrc) ∧
    (BitVec.ofNat 64 src.regionId = 1#64 → src = lratRootSrc) ∧
    (BitVec.ofNat 64 src.regionId = 2#64 → src = rupAssignSrc) ∧
    (BitVec.ofNat 64 src.regionId = 3#64 → src = rupClauseScanSrc) ∧
    (BitVec.ofNat 64 src.regionId = 4#64 → src = lratRupSrc) ∧
    (BitVec.ofNat 64 src.regionId = 5#64 → src = farkasLiaSrc) ∧
    (BitVec.ofNat 64 src.regionId = 6#64 → src = farkasColSrc) ∧
    (BitVec.ofNat 64 src.regionId = 7#64 → src = pacGrobnerSrc) ∧
    (BitVec.ofNat 64 src.regionId = 8#64 → src = pacMergeSrc) ∧
    (BitVec.ofNat 64 src.regionId = 9#64 → src = pacCrt4HornerSrc) ∧
    (BitVec.ofNat 64 src.regionId = 10#64 → src = ccNodeSrc) ∧
    (BitVec.ofNat 64 src.regionId = 11#64 → src = busExportSrc) ∧
    (BitVec.ofNat 64 src.regionId = 12#64 → src = stmtFoldSrc) ∧
    (BitVec.ofNat 64 src.regionId = 13#64 → src = pacMergeDriverSrc) ∧
    (BitVec.ofNat 64 src.regionId = 14#64 → src = pacCrt4SumSrc) ∧
    (BitVec.ofNat 64 src.regionId = 15#64 → src = stmtDigestSrc) := by
  simp only [reflectiveTacticsSemBook, List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hr0 : reflectiveRootSrc.regionId = 0 := regionId_eq_of_semM 0 _ _ _ _
  have hr1 : lratRootSrc.regionId = 1 := regionId_eq_of_semM 1 _ _ _ _
  have hr2 : rupAssignSrc.regionId = 2 := regionId_eq_of_semM 2 _ _ _ _
  have hr3 : rupClauseScanSrc.regionId = 3 := regionId_eq_of_semM 3 _ _ _ _
  have hr4 : lratRupSrc.regionId = 4 := regionId_eq_of_semM 4 _ _ _ _
  have hr5 : farkasLiaSrc.regionId = 5 := regionId_eq_of_semM 5 _ _ _ _
  have hr6 : farkasColSrc.regionId = 6 := regionId_eq_of_semM 6 _ _ _ _
  have hr7 : pacGrobnerSrc.regionId = 7 := regionId_eq_of_semM 7 _ _ _ _
  have hr8 : pacMergeSrc.regionId = 8 := regionId_eq_of_semM 8 _ _ _ _
  have hr9 : pacCrt4HornerSrc.regionId = 9 := regionId_eq_of_semM 9 _ _ _ _
  have hr10 : ccNodeSrc.regionId = 10 := regionId_eq_of_semM 10 _ _ _ _
  have hr11 : busExportSrc.regionId = 11 := regionId_eq_of_semM 11 _ _ _ _
  have hr12 : stmtFoldSrc.regionId = 12 := regionId_eq_of_semM 12 _ _ _ _
  have hr13 : pacMergeDriverSrc.regionId = 13 := regionId_eq_of_semM 13 _ _ _ _
  have hr14 : pacCrt4SumSrc.regionId = 14 := regionId_eq_of_semM 14 _ _ _ _
  have hr15 : stmtDigestSrc.regionId = 15 := regionId_eq_of_semM 15 _ _ _ _
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun _ => rfl,
      fun h => by rw [hr0] at h; exact absurd h (by decide),
      fun h => by rw [hr0] at h; exact absurd h (by decide),
      fun h => by rw [hr0] at h; exact absurd h (by decide),
      fun h => by rw [hr0] at h; exact absurd h (by decide),
      fun h => by rw [hr0] at h; exact absurd h (by decide),
      fun h => by rw [hr0] at h; exact absurd h (by decide),
      fun h => by rw [hr0] at h; exact absurd h (by decide),
      fun h => by rw [hr0] at h; exact absurd h (by decide),
      fun h => by rw [hr0] at h; exact absurd h (by decide),
      fun h => by rw [hr0] at h; exact absurd h (by decide),
      fun h => by rw [hr0] at h; exact absurd h (by decide),
      fun h => by rw [hr0] at h; exact absurd h (by decide),
      fun h => by rw [hr0] at h; exact absurd h (by decide),
      fun h => by rw [hr0] at h; exact absurd h (by decide),
      fun h => by rw [hr0] at h; exact absurd h (by decide)⟩
  · exact ⟨fun h => by rw [hr1] at h; exact absurd h (by decide),
      fun _ => rfl,
      fun h => by rw [hr1] at h; exact absurd h (by decide),
      fun h => by rw [hr1] at h; exact absurd h (by decide),
      fun h => by rw [hr1] at h; exact absurd h (by decide),
      fun h => by rw [hr1] at h; exact absurd h (by decide),
      fun h => by rw [hr1] at h; exact absurd h (by decide),
      fun h => by rw [hr1] at h; exact absurd h (by decide),
      fun h => by rw [hr1] at h; exact absurd h (by decide),
      fun h => by rw [hr1] at h; exact absurd h (by decide),
      fun h => by rw [hr1] at h; exact absurd h (by decide),
      fun h => by rw [hr1] at h; exact absurd h (by decide),
      fun h => by rw [hr1] at h; exact absurd h (by decide),
      fun h => by rw [hr1] at h; exact absurd h (by decide),
      fun h => by rw [hr1] at h; exact absurd h (by decide),
      fun h => by rw [hr1] at h; exact absurd h (by decide)⟩
  · exact ⟨fun h => by rw [hr2] at h; exact absurd h (by decide),
      fun h => by rw [hr2] at h; exact absurd h (by decide),
      fun _ => rfl,
      fun h => by rw [hr2] at h; exact absurd h (by decide),
      fun h => by rw [hr2] at h; exact absurd h (by decide),
      fun h => by rw [hr2] at h; exact absurd h (by decide),
      fun h => by rw [hr2] at h; exact absurd h (by decide),
      fun h => by rw [hr2] at h; exact absurd h (by decide),
      fun h => by rw [hr2] at h; exact absurd h (by decide),
      fun h => by rw [hr2] at h; exact absurd h (by decide),
      fun h => by rw [hr2] at h; exact absurd h (by decide),
      fun h => by rw [hr2] at h; exact absurd h (by decide),
      fun h => by rw [hr2] at h; exact absurd h (by decide),
      fun h => by rw [hr2] at h; exact absurd h (by decide),
      fun h => by rw [hr2] at h; exact absurd h (by decide),
      fun h => by rw [hr2] at h; exact absurd h (by decide)⟩
  · exact ⟨fun h => by rw [hr3] at h; exact absurd h (by decide),
      fun h => by rw [hr3] at h; exact absurd h (by decide),
      fun h => by rw [hr3] at h; exact absurd h (by decide),
      fun _ => rfl,
      fun h => by rw [hr3] at h; exact absurd h (by decide),
      fun h => by rw [hr3] at h; exact absurd h (by decide),
      fun h => by rw [hr3] at h; exact absurd h (by decide),
      fun h => by rw [hr3] at h; exact absurd h (by decide),
      fun h => by rw [hr3] at h; exact absurd h (by decide),
      fun h => by rw [hr3] at h; exact absurd h (by decide),
      fun h => by rw [hr3] at h; exact absurd h (by decide),
      fun h => by rw [hr3] at h; exact absurd h (by decide),
      fun h => by rw [hr3] at h; exact absurd h (by decide),
      fun h => by rw [hr3] at h; exact absurd h (by decide),
      fun h => by rw [hr3] at h; exact absurd h (by decide),
      fun h => by rw [hr3] at h; exact absurd h (by decide)⟩
  · exact ⟨fun h => by rw [hr4] at h; exact absurd h (by decide),
      fun h => by rw [hr4] at h; exact absurd h (by decide),
      fun h => by rw [hr4] at h; exact absurd h (by decide),
      fun h => by rw [hr4] at h; exact absurd h (by decide),
      fun _ => rfl,
      fun h => by rw [hr4] at h; exact absurd h (by decide),
      fun h => by rw [hr4] at h; exact absurd h (by decide),
      fun h => by rw [hr4] at h; exact absurd h (by decide),
      fun h => by rw [hr4] at h; exact absurd h (by decide),
      fun h => by rw [hr4] at h; exact absurd h (by decide),
      fun h => by rw [hr4] at h; exact absurd h (by decide),
      fun h => by rw [hr4] at h; exact absurd h (by decide),
      fun h => by rw [hr4] at h; exact absurd h (by decide),
      fun h => by rw [hr4] at h; exact absurd h (by decide),
      fun h => by rw [hr4] at h; exact absurd h (by decide),
      fun h => by rw [hr4] at h; exact absurd h (by decide)⟩
  · exact ⟨fun h => by rw [hr5] at h; exact absurd h (by decide),
      fun h => by rw [hr5] at h; exact absurd h (by decide),
      fun h => by rw [hr5] at h; exact absurd h (by decide),
      fun h => by rw [hr5] at h; exact absurd h (by decide),
      fun h => by rw [hr5] at h; exact absurd h (by decide),
      fun _ => rfl,
      fun h => by rw [hr5] at h; exact absurd h (by decide),
      fun h => by rw [hr5] at h; exact absurd h (by decide),
      fun h => by rw [hr5] at h; exact absurd h (by decide),
      fun h => by rw [hr5] at h; exact absurd h (by decide),
      fun h => by rw [hr5] at h; exact absurd h (by decide),
      fun h => by rw [hr5] at h; exact absurd h (by decide),
      fun h => by rw [hr5] at h; exact absurd h (by decide),
      fun h => by rw [hr5] at h; exact absurd h (by decide),
      fun h => by rw [hr5] at h; exact absurd h (by decide),
      fun h => by rw [hr5] at h; exact absurd h (by decide)⟩
  · exact ⟨fun h => by rw [hr6] at h; exact absurd h (by decide),
      fun h => by rw [hr6] at h; exact absurd h (by decide),
      fun h => by rw [hr6] at h; exact absurd h (by decide),
      fun h => by rw [hr6] at h; exact absurd h (by decide),
      fun h => by rw [hr6] at h; exact absurd h (by decide),
      fun h => by rw [hr6] at h; exact absurd h (by decide),
      fun _ => rfl,
      fun h => by rw [hr6] at h; exact absurd h (by decide),
      fun h => by rw [hr6] at h; exact absurd h (by decide),
      fun h => by rw [hr6] at h; exact absurd h (by decide),
      fun h => by rw [hr6] at h; exact absurd h (by decide),
      fun h => by rw [hr6] at h; exact absurd h (by decide),
      fun h => by rw [hr6] at h; exact absurd h (by decide),
      fun h => by rw [hr6] at h; exact absurd h (by decide),
      fun h => by rw [hr6] at h; exact absurd h (by decide),
      fun h => by rw [hr6] at h; exact absurd h (by decide)⟩
  · exact ⟨fun h => by rw [hr7] at h; exact absurd h (by decide),
      fun h => by rw [hr7] at h; exact absurd h (by decide),
      fun h => by rw [hr7] at h; exact absurd h (by decide),
      fun h => by rw [hr7] at h; exact absurd h (by decide),
      fun h => by rw [hr7] at h; exact absurd h (by decide),
      fun h => by rw [hr7] at h; exact absurd h (by decide),
      fun h => by rw [hr7] at h; exact absurd h (by decide),
      fun _ => rfl,
      fun h => by rw [hr7] at h; exact absurd h (by decide),
      fun h => by rw [hr7] at h; exact absurd h (by decide),
      fun h => by rw [hr7] at h; exact absurd h (by decide),
      fun h => by rw [hr7] at h; exact absurd h (by decide),
      fun h => by rw [hr7] at h; exact absurd h (by decide),
      fun h => by rw [hr7] at h; exact absurd h (by decide),
      fun h => by rw [hr7] at h; exact absurd h (by decide),
      fun h => by rw [hr7] at h; exact absurd h (by decide)⟩
  · exact ⟨fun h => by rw [hr8] at h; exact absurd h (by decide),
      fun h => by rw [hr8] at h; exact absurd h (by decide),
      fun h => by rw [hr8] at h; exact absurd h (by decide),
      fun h => by rw [hr8] at h; exact absurd h (by decide),
      fun h => by rw [hr8] at h; exact absurd h (by decide),
      fun h => by rw [hr8] at h; exact absurd h (by decide),
      fun h => by rw [hr8] at h; exact absurd h (by decide),
      fun h => by rw [hr8] at h; exact absurd h (by decide),
      fun _ => rfl,
      fun h => by rw [hr8] at h; exact absurd h (by decide),
      fun h => by rw [hr8] at h; exact absurd h (by decide),
      fun h => by rw [hr8] at h; exact absurd h (by decide),
      fun h => by rw [hr8] at h; exact absurd h (by decide),
      fun h => by rw [hr8] at h; exact absurd h (by decide),
      fun h => by rw [hr8] at h; exact absurd h (by decide),
      fun h => by rw [hr8] at h; exact absurd h (by decide)⟩
  · exact ⟨fun h => by rw [hr9] at h; exact absurd h (by decide),
      fun h => by rw [hr9] at h; exact absurd h (by decide),
      fun h => by rw [hr9] at h; exact absurd h (by decide),
      fun h => by rw [hr9] at h; exact absurd h (by decide),
      fun h => by rw [hr9] at h; exact absurd h (by decide),
      fun h => by rw [hr9] at h; exact absurd h (by decide),
      fun h => by rw [hr9] at h; exact absurd h (by decide),
      fun h => by rw [hr9] at h; exact absurd h (by decide),
      fun h => by rw [hr9] at h; exact absurd h (by decide),
      fun _ => rfl,
      fun h => by rw [hr9] at h; exact absurd h (by decide),
      fun h => by rw [hr9] at h; exact absurd h (by decide),
      fun h => by rw [hr9] at h; exact absurd h (by decide),
      fun h => by rw [hr9] at h; exact absurd h (by decide),
      fun h => by rw [hr9] at h; exact absurd h (by decide),
      fun h => by rw [hr9] at h; exact absurd h (by decide)⟩
  · exact ⟨fun h => by rw [hr10] at h; exact absurd h (by decide),
      fun h => by rw [hr10] at h; exact absurd h (by decide),
      fun h => by rw [hr10] at h; exact absurd h (by decide),
      fun h => by rw [hr10] at h; exact absurd h (by decide),
      fun h => by rw [hr10] at h; exact absurd h (by decide),
      fun h => by rw [hr10] at h; exact absurd h (by decide),
      fun h => by rw [hr10] at h; exact absurd h (by decide),
      fun h => by rw [hr10] at h; exact absurd h (by decide),
      fun h => by rw [hr10] at h; exact absurd h (by decide),
      fun h => by rw [hr10] at h; exact absurd h (by decide),
      fun _ => rfl,
      fun h => by rw [hr10] at h; exact absurd h (by decide),
      fun h => by rw [hr10] at h; exact absurd h (by decide),
      fun h => by rw [hr10] at h; exact absurd h (by decide),
      fun h => by rw [hr10] at h; exact absurd h (by decide),
      fun h => by rw [hr10] at h; exact absurd h (by decide)⟩
  · exact ⟨fun h => by rw [hr11] at h; exact absurd h (by decide),
      fun h => by rw [hr11] at h; exact absurd h (by decide),
      fun h => by rw [hr11] at h; exact absurd h (by decide),
      fun h => by rw [hr11] at h; exact absurd h (by decide),
      fun h => by rw [hr11] at h; exact absurd h (by decide),
      fun h => by rw [hr11] at h; exact absurd h (by decide),
      fun h => by rw [hr11] at h; exact absurd h (by decide),
      fun h => by rw [hr11] at h; exact absurd h (by decide),
      fun h => by rw [hr11] at h; exact absurd h (by decide),
      fun h => by rw [hr11] at h; exact absurd h (by decide),
      fun h => by rw [hr11] at h; exact absurd h (by decide),
      fun _ => rfl,
      fun h => by rw [hr11] at h; exact absurd h (by decide),
      fun h => by rw [hr11] at h; exact absurd h (by decide),
      fun h => by rw [hr11] at h; exact absurd h (by decide),
      fun h => by rw [hr11] at h; exact absurd h (by decide)⟩
  · exact ⟨fun h => by rw [hr12] at h; exact absurd h (by decide),
      fun h => by rw [hr12] at h; exact absurd h (by decide),
      fun h => by rw [hr12] at h; exact absurd h (by decide),
      fun h => by rw [hr12] at h; exact absurd h (by decide),
      fun h => by rw [hr12] at h; exact absurd h (by decide),
      fun h => by rw [hr12] at h; exact absurd h (by decide),
      fun h => by rw [hr12] at h; exact absurd h (by decide),
      fun h => by rw [hr12] at h; exact absurd h (by decide),
      fun h => by rw [hr12] at h; exact absurd h (by decide),
      fun h => by rw [hr12] at h; exact absurd h (by decide),
      fun h => by rw [hr12] at h; exact absurd h (by decide),
      fun h => by rw [hr12] at h; exact absurd h (by decide),
      fun _ => rfl,
      fun h => by rw [hr12] at h; exact absurd h (by decide),
      fun h => by rw [hr12] at h; exact absurd h (by decide),
      fun h => by rw [hr12] at h; exact absurd h (by decide)⟩
  · exact ⟨fun h => by rw [hr13] at h; exact absurd h (by decide),
      fun h => by rw [hr13] at h; exact absurd h (by decide),
      fun h => by rw [hr13] at h; exact absurd h (by decide),
      fun h => by rw [hr13] at h; exact absurd h (by decide),
      fun h => by rw [hr13] at h; exact absurd h (by decide),
      fun h => by rw [hr13] at h; exact absurd h (by decide),
      fun h => by rw [hr13] at h; exact absurd h (by decide),
      fun h => by rw [hr13] at h; exact absurd h (by decide),
      fun h => by rw [hr13] at h; exact absurd h (by decide),
      fun h => by rw [hr13] at h; exact absurd h (by decide),
      fun h => by rw [hr13] at h; exact absurd h (by decide),
      fun h => by rw [hr13] at h; exact absurd h (by decide),
      fun h => by rw [hr13] at h; exact absurd h (by decide),
      fun _ => rfl,
      fun h => by rw [hr13] at h; exact absurd h (by decide),
      fun h => by rw [hr13] at h; exact absurd h (by decide)⟩
  · exact ⟨fun h => by rw [hr14] at h; exact absurd h (by decide),
      fun h => by rw [hr14] at h; exact absurd h (by decide),
      fun h => by rw [hr14] at h; exact absurd h (by decide),
      fun h => by rw [hr14] at h; exact absurd h (by decide),
      fun h => by rw [hr14] at h; exact absurd h (by decide),
      fun h => by rw [hr14] at h; exact absurd h (by decide),
      fun h => by rw [hr14] at h; exact absurd h (by decide),
      fun h => by rw [hr14] at h; exact absurd h (by decide),
      fun h => by rw [hr14] at h; exact absurd h (by decide),
      fun h => by rw [hr14] at h; exact absurd h (by decide),
      fun h => by rw [hr14] at h; exact absurd h (by decide),
      fun h => by rw [hr14] at h; exact absurd h (by decide),
      fun h => by rw [hr14] at h; exact absurd h (by decide),
      fun h => by rw [hr14] at h; exact absurd h (by decide),
      fun _ => rfl,
      fun h => by rw [hr14] at h; exact absurd h (by decide)⟩
  · exact ⟨fun h => by rw [hr15] at h; exact absurd h (by decide),
      fun h => by rw [hr15] at h; exact absurd h (by decide),
      fun h => by rw [hr15] at h; exact absurd h (by decide),
      fun h => by rw [hr15] at h; exact absurd h (by decide),
      fun h => by rw [hr15] at h; exact absurd h (by decide),
      fun h => by rw [hr15] at h; exact absurd h (by decide),
      fun h => by rw [hr15] at h; exact absurd h (by decide),
      fun h => by rw [hr15] at h; exact absurd h (by decide),
      fun h => by rw [hr15] at h; exact absurd h (by decide),
      fun h => by rw [hr15] at h; exact absurd h (by decide),
      fun h => by rw [hr15] at h; exact absurd h (by decide),
      fun h => by rw [hr15] at h; exact absurd h (by decide),
      fun h => by rw [hr15] at h; exact absurd h (by decide),
      fun h => by rw [hr15] at h; exact absurd h (by decide),
      fun h => by rw [hr15] at h; exact absurd h (by decide),
      fun _ => rfl⟩

theorem bv64_pack32_lo {a b : BitVec 64} (ha : a.toNat < 2 ^ 32) :
    extractField64 0 32 (a ||| (b <<< 32)) = a := by
  have h1 : extractField64 0 32 (placeField64 0 32 a ||| placeField64 32 32 b) = a &&& bitMask64 32 := by
    rw [extractField64_or 0 32 _ _ (by decide), extractField64_place_same 0 32 a (by decide),
      extractField64_place_disjoint 0 32 32 32 b (by decide) (by decide) (Or.inl (by decide)), BitVec.or_zero]
  have hp0 : placeField64 0 32 a = a := by
    unfold placeField64; simp only [↓reduceIte, show (32 : Nat) ≠ 64 by decide]
    exact and_bitMask64_of_lt (by decide) ha
  have hp32 : placeField64 32 32 b = b <<< 32 := by
    unfold placeField64; simp only [show (32 : Nat) ≠ 0 by decide, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
    by_cases hlt : i < 32
    · simp [hlt]
    · rw [decide_eq_false hlt, Bool.not_false, Bool.true_and, bitMask64_getLsbD 32 (i - 32) (by decide) (by omega)]
      simp [show i - 32 < 32 by omega]
  rw [hp0, hp32] at h1; rw [h1, and_bitMask64_of_lt (by decide) ha]

theorem bv64_pack32_hi {a b : BitVec 64} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    extractField64 32 32 (a ||| (b <<< 32)) = b := by
  have h1 : extractField64 32 32 (placeField64 0 32 a ||| placeField64 32 32 b) = b &&& bitMask64 32 := by
    rw [extractField64_or 32 32 _ _ (by decide),
      extractField64_place_disjoint 32 32 0 32 a (by decide) (by decide) (Or.inr (by decide)),
      extractField64_place_same 32 32 b (by decide), BitVec.zero_or]
  have hp0 : placeField64 0 32 a = a := by
    unfold placeField64; simp only [↓reduceIte, show (32 : Nat) ≠ 64 by decide]
    exact and_bitMask64_of_lt (by decide) ha
  have hp32 : placeField64 32 32 b = b <<< 32 := by
    unfold placeField64; simp only [show (32 : Nat) ≠ 0 by decide, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
    by_cases hlt : i < 32
    · simp [hlt]
    · rw [decide_eq_false hlt, Bool.not_false, Bool.true_and, bitMask64_getLsbD 32 (i - 32) (by decide) (by omega)]
      simp [show i - 32 < 32 by omega]
  rw [hp0, hp32] at h1; rw [h1, and_bitMask64_of_lt (by decide) hb]

theorem bv64_pack32_inj {a b a' b' : BitVec 64}
    (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32)
    (ha' : a'.toNat < 2 ^ 32) (hb' : b'.toNat < 2 ^ 32)
    (heq : (a ||| (b <<< 32)) = (a' ||| (b' <<< 32))) : a = a' ∧ b = b' :=
  ⟨by have := congrArg (extractField64 0 32) heq; rwa [bv64_pack32_lo ha, bv64_pack32_lo ha'] at this,
   by have := congrArg (extractField64 32 32) heq; rwa [bv64_pack32_hi ha hb, bv64_pack32_hi ha' hb'] at this⟩

theorem bv64_lit_pack_val (v s : BitVec 64) (hv : v.toNat < 2 ^ 24) (hs : s.toNat < 2) :
    ((v <<< 1) ||| s).toNat = 2 * v.toNat + s.toNat := by
  have hvsh : (v <<< 1).toNat = 2 * v.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega)]; omega
  have hdisj : (v <<< 1) &&& s = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_shiftLeft]
    by_cases h0 : i = 0
    · subst h0; simp
    · have hs1 : s.toNat < 2 ^ 1 := by omega
      have hlt : s.toNat < 2 ^ i := Nat.lt_of_lt_of_le hs1 (Nat.pow_le_pow_right (show 0 < 2 by decide) (by omega))
      have hs0 : s.getLsbD i = false := by simp [BitVec.getLsbD, Nat.testBit_lt_two_pow hlt]
      simp [hs0]
  have hor := BitVec.add_eq_or_of_and_eq_zero (v <<< 1) s hdisj
  rw [← hor, BitVec.toNat_add, hvsh, Nat.mod_eq_of_lt (by omega)]

theorem bv64_lit_unpack (lit : BitVec 64) :
    (lit >>> 1).toNat = lit.toNat / 2 ∧
    ((lit &&& 1#64) ^^^ 1#64).toNat = 1 - lit.toNat % 2 ∧
    (lit ^^^ 1#64).toNat = lit.toNat ^^^ 1 := by
  refine ⟨by simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow], ?_, by simp⟩
  have h1 : (lit &&& 1#64).toNat = lit.toNat % 2 := by
    rw [BitVec.toNat_and]; simp [Nat.and_one_is_mod]
  have h01 : lit.toNat % 2 = 0 ∨ lit.toNat % 2 = 1 := by omega
  rcases h01 with h | h
  · have hz : (lit &&& 1#64) = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h)
    rw [hz, h]; decide
  · have ho : (lit &&& 1#64) = 1#64 := BitVec.eq_of_toNat_eq (by simpa using h)
    rw [ho, h]; decide

theorem bv64_add_ofNat_step (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 i + 1#64 = base + BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

theorem bv64_sub1_shl1 {w : BitVec 64} (hw0 : 0 < w.toNat) (hwlt : w.toNat < 2 ^ 32) :
    ((w - 1#64) <<< 1) = BitVec.ofNat 64 (2 * (w.toNat - 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub]
  have hsub : (2 ^ 64 - 1 + w.toNat) % 2 ^ 64 = w.toNat - 1 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64), hsub, Nat.shiftLeft_eq]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (w.toNat - 1) * 2 ^ 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * (w.toNat - 1) < 2 ^ 64)]; omega


#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.reflectiveTacticsSemBook_costs
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.reflectiveTacticsSemBook_zero_char2_field_ops
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.reflectiveTacticsSemBook_core_zero_hashes
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.reflectiveTacticsSemBook_mul_isolation
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.lratRup_has_static_look

end PanZk.ZkLean.ReflectiveTacticBooks
