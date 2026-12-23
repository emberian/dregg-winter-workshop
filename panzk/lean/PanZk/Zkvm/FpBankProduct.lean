import PanZk.Zkvm.FpRaggedCore

/-!
Single-entry WordAnd and ClaimBatch mask bank differential fixture.

Both plain entry circuits have `entryRun.outerRounds` cubic rounds, three final
sends, `entryRun.innerRounds` quadratic rounds and one segment send. Their first
two zero checks are the outer and inner final equations. The rows without a
product enter the inner one alone, by the public wiring and constant evaluations
the fixture is given. The product contributes the next two
queries with weights λ², λ³. A product only exposes these *contributions*:
the first two zero checks and the batch can touch some of the same slots.
-/

namespace PanZk.Zkvm.FpBank

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmQueryPhase

set_option autoImplicit false

/-- The fixture's run is `WordAndCo::bound` over a plain entry circuit alone.
The run index and segment number consume two words before the first send. -/
def entryProduct (runPtr sealPtr lambdaPtr : Nat) : SP (List Nat) := do
  let one ← SP.const 1#64
  let readExt := fun ptr => do SP.extFromWords (← arenaWordsDyn one ptr 5)
  let e ← readExt sealPtr
  let l ← readExt lambdaPtr
  let l2 ← SP.extMul l l
  let (o, s) := (3 * entryRun.outerRounds, entryRun.sends)
  productContribution
    (← readExt (← addC runPtr (2 + 5 * o)))
    (← readExt (← addC runPtr (2 + 5 * (o + 1))))
    (← readExt (← addC runPtr (2 + 5 * s)))
    (← readExt (← addC runPtr (2 + 5 * (s + 1))))
    (← readExt (← addC runPtr (2 + 5 * (s + 2))))
    e l2 (← SP.extMul l2 l)

/-- Independent fixture rows expose each public message and the native
slot coefficient at that position. The same quadratic walk handles both
ClaimBatch and the WordAnd inner reduction. -/
def padRow (id : Nat) (cubic : Bool) : SemSrc :=
    SP.regionC id (if cubic then "fp_outer_pad" else "fp_quadratic_pad") 1 10 do
  let one ← SP.const 1#64
  let ptr ← SP.arg0
  let left ← SP.arg1
  let scale ← SP.extFromWords (← (List.range 5).mapM SP.carryIn)
  let acc ← SP.extFromWords (← (List.range 5).mapM fun k => SP.carryIn (5 + k))
  let degree := if cubic then 3 else 2
  let cells := 3 + 5 * degree
  let row ← readCells one ptr cells
  let rho ← SP.extFromWords (row.take 5)
  let (coeffs, prev) ← if cubic then cubicPadCoefficients scale rho else do
    let (c0,c2,prev) ← batchPadCoefficients scale rho
    pure ([c0,c2], prev)
  let mut sum := acc
  for (c,i) in coeffs.zipIdx do
    let m ← SP.extFromWords ((row.drop (6 + 5*i)).take 5)
    sum ← SP.extAdd sum (← SP.extMul c m)
  SP.trapIf (← neqWords (← coeffs.flatMapM SP.extToWords) (row.drop (6 + 5*degree)))
  let more ← SP.ltu one left
  let fin ← SP.isZero more
  let prevW ← SP.extToWords prev
  let sumW ← SP.extToWords sum
  let next ← SP.callNext more (← SP.const (BitVec.ofNat 64 id))
    (← SP.subK ptr (BitVec.ofNat 64 cells)) (← SP.sub left one) (prevW ++ sumW)
  let pair ← SP.consAlloc fin (← packExt5 fin prevW) (← packExt5 fin sumW)
  SP.mux more next pair

def reducePads (id ptr n scale init : Nat) : SP (Nat × Nat) := do
  let one ← SP.const 1#64
  let pair ← SP.callC one (← SP.const (BitVec.ofNat 64 id)) ptr n
    ((← SP.extToWords scale) ++ (← SP.extToWords init))
  let (coefPtr, sumPtr) ← SP.consRead one pair
  return (← SP.extFromWords (← unpackExt5 one coefPtr), ← SP.extFromWords (← unpackExt5 one sumPtr))

/-- Cells after the batch rows: the four terminal values, then the sixty words
`entryBank` reads, then a row a round of the outer and of the inner sum-check. -/
def outerRows : Nat := 40
def innerRows : Nat := outerRows + 18 * entryRun.outerRounds
def initialCell : Nat := innerRows + 13 * entryRun.innerRounds

/-- Combine direct gate, inner, product and batch terms at the seven
overlapping or non-round slots. Public gate weight and two public
matrix evaluations enter from the fixture's registered system. -/
def entryBank (tailPtr batchCoef batchResidual : Nat) (product : List Nat) : SP Unit := do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let zeroExt ← SP.extConst 0
  let l ← SP.extFromWords (← arenaWordsAt one (entryRun.sealOff + 5) 5)
  let extra ← readCells one (← addC tailPtr 10) 30
  let gate ← SP.extFromWords (extra.take 5)
  let wire ← SP.extFromWords ((extra.drop 5).take 5)
  let constTerm ← SP.extFromWords ((extra.drop 10).take 5)
  let gamma ← SP.extFromWords ((extra.drop 15).take 5)
  let (_,outer) ← reducePads 2 (← addC tailPtr (innerRows - 18))
    (← SP.const (BitVec.ofNat 64 entryRun.outerRounds)) (← SP.extConst 1) zeroExt
  let (target,inner) ← reducePads 1 (← addC tailPtr (initialCell - 13))
    (← SP.const (BitVec.ofNat 64 entryRun.innerRounds)) l zeroExt
  let b ← SP.extMul target gamma
  let c ← SP.extAdd gate (← SP.extMul b gamma)
  let v ← SP.extMul l wire
  let slots ← pure [
    ← SP.extAdd target (product.getD 1 z), ← SP.extAdd b (product.getD 2 z), c,
    ← SP.extAdd v batchCoef, ← SP.extAdd gate (product.getD 3 z),
    product.getD 4 z, product.getD 5 z]
  let mut total ← SP.extLin 0 [(outer,0),(inner,0),(product.getD 0 z,0),(batchResidual,0)]
  total ← SP.extAdd total (← SP.extMul target constTerm)
  -- The outer finals follow three coefficients a round; the inner segment's last two sends end
  -- the run's sends.
  let o := 3 * entryRun.outerRounds
  for (i,k) in [(o,target),(o+1,b),(o+2,c),(entryRun.sends-1,v),(entryRun.sends,gate)] do
    let msg ← SP.extFromWords (← arenaWordsAt one (2 + 5*i) 5)
    total ← SP.extAdd total (← SP.extMul msg k)
  SP.trapIf (← neqWords (← (slots ++ [total]).flatMapM SP.extToWords) (extra.drop 20))

/-- Differential test book. The arena's first `entryRun.words` words are the
native absorbed run; from `entryRun.sealOff` on come the seal and folding
challenges, then six expected values from the native recorder, then batch rows, terminal values and the two
entry reductions. All five equations are combined into the final residual.
The standalone fixture has one claim. A full child supplies its combined
initial scalar and the ordinal of its final batch query. -/
def entryProductFixture : SemBook :=
  { name := "fp_bank_entry_product"
    hashKind := .turboShake12
    rootMode := .retWord
    srcs := [SP.region 0 "fp_bank_entry_product" 1 do
      let z ← SP.const 0#64
      let one ← SP.const 1#64
      let result ← entryProduct z (← SP.const (BitVec.ofNat 64 entryRun.sealOff))
        (← SP.const (BitVec.ofNat 64 (entryRun.sealOff + 5)))
      let actual ← result.flatMapM SP.extToWords
      let expected ← arenaWordsAt one (entryRun.sealOff + 10) 30
      SP.trapIf (← neqWords actual expected)
      let n ← SP.arg0
      SP.trapIf (← SP.or (← SP.ltu n (← SP.const 7#64)) (← SP.ltu (← SP.const 40#64) n))
      let size ← SP.add n (← SP.add (← SP.shl n 2) (← SP.shl n 3))
      let tailPtr ← SP.addK size (BitVec.ofNat 64 ((entryRun.sealOff + 40) / 2))
      let tail ← readCells one tailPtr 10
      let value ← SP.extFromWords (tail.take 5)
      let weight ← SP.extFromWords ((tail.drop 5).take 5)
      let ordinal ← SP.arg1
      let scale ← batchPower (← SP.extFromWords (← arenaWordsAt one (entryRun.sealOff + 5) 5)) ordinal
      let init ← SP.extMul scale (← SP.extMul value weight)
      let (coef,sum) ← reducePads 1 (← SP.subK tailPtr 13#64) n scale init
      let coefW ← SP.extToWords coef
      let initW := (← readCells one (← addC tailPtr initialCell) 3).take 5
      let single ← SP.eq ordinal (← SP.const 4#64)
      SP.trapIf (← SP.and single (← neqWords initW (← arenaWordsAt one entryRun.segValOff 5)))
      let initial ← SP.extFromWords initW
      let residual ← SP.extAdd sum (← SP.extMul coef initial)
      SP.trapIf (← neqWords (coefW ++ (← SP.extToWords residual)) (tail.drop 10))
      entryBank tailPtr coef residual result
      return z, padRow 1 false, padRow 2 true] }

def emitEntryProductFixture (dir : String) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeBinFile s!"{dir}/fp_bank_entry_product.sembook" (encodeSemBook entryProductFixture)

end PanZk.Zkvm.FpBank

/-- `panzk-fp-bank-product-emit DIR` writes `fp_bank_entry_product.sembook` into `DIR`
(`panzk-zkvm/artifacts/sem_vm`, which `panzk_zkvm::fp_bank` embeds). -/
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected the output directory")
  PanZk.Zkvm.FpBank.emitEntryProductFixture dir
