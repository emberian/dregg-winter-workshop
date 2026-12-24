-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Crank.Upload
import SolanaLift.Crank.Openings
import SolanaLift.Vault.Emitted
import SolanaLift.Asm.TableCheck

/-!
# The check's instructions, for the vault's table

`build` is the vault with these three: its functions, then those of the check, then the instructions of both. `parts` has each function of the check beside its number. The file is written when the tables
of the products are what `Asm.Tower` asks of them, the two maps are each other's inverse, and every expression and jump fits.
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

/-- The functions of the vault that its instructions call by number. -/
def before : List Stm := [roundF, permuteF fRound, absorbF fPermute, createF, enqueueF] ++ Vault.parts

def all : List (Nat × Stm) := Vault.handlers ++ handlers
def fAllHandlers : Nat := 1 + before.length + parts.length

def main : Stm := .all <| [accounts, must 7 (ne ixl 0), put tagAt (w1 ixd)] ++
  (all.zipIdx.map fun ((op, _), i) => .unless (ne (at_ tagAt) (lit op)) (.call (fAllHandlers + i))) ++
  [need 8 (all.map fun (op, _) => eq (at_ tagAt) (lit op))]

def functions : List Fn := (main :: before).map .stm ++ parts.map (·.2) ++ all.map (.stm ·.2)

/-- Every function has the number that it is called by, and no instruction has another's. -/
example : (1 + before.length = fCook) ∧ (parts.map (·.1) = List.range' fCook parts.length) ∧ (all.map (·.1)).Nodup := by decide

def codes : List Code := functions.mapIdx Fn.code

/-- What is tested of the program and its tables before they are written. -/
def tested : Bool := Tower.tablesCheck Tower.tables && mapsCheck && functions.all Fn.ok && codes.all fun c => c.size < 32767

def build : Except String Assembled := if tested then assemble codes tables else .error "a table is not what it must be, or an expression or a jump does not fit"

end SolanaLift.Crank
