-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Crank.Upload
import SolanaLift.Crank.Openings
import SolanaLift.Vault.Emitted
import SolanaLift.Asm.TableCheck

/-!
# The check's instructions, for a table

`Vault.NodeProgram` has them. `parts` has each function of the check beside the number that it is called by, which are those after the vault's own. The program they are in has `tables` from address zero on, and is written when the
tables of the products are what `Asm.Tower` asks of them and the two maps are each other's inverse (`tablesTested`).
-/

namespace SolanaLift.Crank
open SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

def handlers : List (Nat × Stm) := [(45, open_), (46, write), (47, crank)]

/-- The operations, by their numbers. -/
def opFns : List Fn := [
  .stm endH, .asm (ended absorbedH), .asm (ended drawnH), .asm (ended sumH), .asm (ended selectH), .asm (ended wordH), .asm (ended sameH), .stm ringH, .stm frobH, .asm (ended grindH), .asm (ended mulH), .asm (ended addH), .asm (ended mulAddH),
  .stm tableH, .stm halveH, .stm roundsH, .stm quadsH, .stm constantsH, .stm rowsH, .asm (ended copyH), .asm (ended callH), .asm (ended retH), .asm (ended moveH), .asm (ended prodH), .asm (ended dotH), .asm (ended bitsH), .asm (ended gatherH), .asm (ended layH),
  .stm indexH, .stm selectorsH, .stm tilingH, .stm hornerH, .stm scaleH, .stm innerH, .stm runsH, .stm laidH, .asm (ended writtenH)]

def parts : List (Nat × Fn) := [
  (fCook, .asm cookF), (fMul, .asm mulF), (fProd, .asm prodF), (fProdAcc, .asm prodAccF), (fMulM, .asm mulMF), (fMulAccM, .asm mulAccMF), (fScaleM, .asm scaleMF), (fScaleAccM, .asm scaleAccMF),
  (fToM, .asm toMF), (fFromM, .asm fromMF), (fToW, .asm toWF), (fTotal, .asm totalF), (fOpndM, .asm opndMF), (fBits, .asm bitsF), (fSumAt, .asm sumAtF), (fBitSum, .asm bitSumF), (fMarks, .asm marksF),
  (fHeader, .asm headerF), (fTurn, .stm turnF), (fReach, .asm reachF), (fReachM, .asm reachMF), (fRead, .asm readF), (fLay, .asm layF), (fCookM, .asm cookMF), (fTranspose, .asm transposeF),
  (fSound, .stm soundF), (fLoop, .asm loopF), (fSort, .asm sortF)] ++ opFns.zipIdx.map (fun (f, i) => (fOps + i, f)) ++ [
  (fTableRun, .asm tableRun), (fHalveRun, .asm halveRun), (fHornerRun, .asm hornerRun), (fScaleRun, .asm scaleRun), (fInnerRun, .asm innerRun), (fIndexRun, .asm indexRun), (fCovers, .stm coversF),
  (fPrefixes, .stm prefixesF), (fEntry, .stm entryF), (fProgram, .stm programF), (fFactors, .stm factorsF), (fLeaves, .stm leavesF), (fLeaf, .stm leafF), (fTree, .stm treeF), (fFinal, .stm finalF),
  (fEvaluate, .stm evaluateF), (fPoint, .stm pointF), (fFrobPiece, .stm frobPieceF), (fPhases, .stm phasesF), (fSquareM, .asm squareMF), (fRingStep, .asm ringStepF)]

/-- Every function has the number that it is called by. -/
example : fCook = fHandlers ∧ parts.map (·.1) = List.range' fCook parts.length := by decide

/-- What is tested of the tables before they are written. -/
def tablesTested : Bool := Tower.tablesCheck Tower.tables && mapsCheck

end SolanaLift.Crank
