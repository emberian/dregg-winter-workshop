import PanZk.Zkvm.FpBank

/-!
Single-entry WordAnd and ClaimBatch mask bank differential fixture.

Both plain entry circuits have ten cubic rounds, three final sends, eleven
quadratic rounds and one segment send. Their first two zero checks are the
outer and inner final equations. The product contributes the next two
queries with weights λ², λ³. A product only exposes these *contributions*:
the first two zero checks and the batch can touch some of the same slots.
-/

namespace PanZk.Zkvm.FpBank

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmQueryPhase

set_option autoImplicit false

/-- Return the weighted public residual followed by coefficient deltas for
A, B, product, α and cross. Neither the private masks nor their clear
factors are supplied. The caller must authenticate the send and draw views. -/
def productContribution (a b product cross opened e opensWeight tiesWeight : Nat) :
    SP (List Nat) := do
  let ca ← SP.extMul opensWeight e
  let cb ← SP.extMul tiesWeight opened
  let cp ← SP.extMul tiesWeight e
  let opens ← SP.extAdd (← SP.extMul e a) opened
  let ties ← SP.extAdd (← SP.extMul opened b) (← SP.extAdd (← SP.extMul e product) cross)
  let residual ← SP.extAdd (← SP.extMul opensWeight opens) (← SP.extMul tiesWeight ties)
  return [residual, ca, cb, cp, opensWeight, tiesWeight]

/-- The first run of each non-oblivious SemVM proof uses `WordAndCo::bound`.
The run index and segment number consume two words before the first send. -/
def entryProduct (runPtr sealPtr lambdaPtr : Nat) : SP (List Nat) := do
  let one ← SP.const 1#64
  let readExt := fun ptr => do SP.extFromWords (← arenaWordsDyn one ptr 5)
  let e ← readExt sealPtr
  let l ← readExt lambdaPtr
  let l2 ← SP.extMul l l
  productContribution
    (← readExt (← addC runPtr (2 + 5 * 30)))
    (← readExt (← addC runPtr (2 + 5 * 31)))
    (← readExt (← addC runPtr (2 + 5 * 56)))
    (← readExt (← addC runPtr (2 + 5 * 57)))
    (← readExt (← addC runPtr (2 + 5 * 58)))
    e l2 (← SP.extMul l2 l)

/-- Reverse one padded quadratic round. The λ-weighted scale at the
round output becomes the coefficient of m0. This works even at r=0,1. -/
def batchPadCoefficients (scale rho : Nat) : SP (Nat × Nat × Nat) := do
  let prev ← SP.extMul scale rho
  let c2 ← SP.extAdd prev (← SP.extMul prev rho)
  return (scale, c2, prev)

/-- The outer check interpolates at 0,1,2,3 in characteristic two.
All Lagrange denominators are 2·3. The message omits p(1), which is
claim + p(0). Thus the first weight is L₀+L₁ and carry uses L₁. -/
def cubicPadCoefficients (scale rho : Nat) : SP (List Nat × Nat) := do
  let shifted2 ← SP.extLin (Dsig.BinField.BinExt320.ofWords 2 0 0 0 0) [(rho, 0)]
  let shifted3 ← SP.extLin 1 [(shifted2, 0)]
  let x ← SP.extScale scK2 scale
  let c0 ← SP.extMul x (← SP.extMul shifted2 shifted3)
  let carry ← SP.extMul c0 rho
  let v ← SP.extMul x (← SP.extMul rho (← SP.extLin 1 [(rho, 0)]))
  let c2 ← SP.extMul v shifted3
  let c3 ← SP.extMul v shifted2
  return ([c0, c2, c3], carry)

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

/-- Combine direct gate, inner, product and batch terms at the seven
overlapping or non-round slots. Public gate weight and two public
matrix evaluations enter from the fixture's registered system. -/
def entryBank (tailPtr batchCoef batchResidual : Nat) (product : List Nat) : SP Unit := do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let zeroExt ← SP.extConst 0
  let l ← SP.extFromWords (← arenaWordsAt one 303 5)
  let extra ← readCells one (← addC tailPtr 10) 30
  let gate ← SP.extFromWords (extra.take 5)
  let wire ← SP.extFromWords ((extra.drop 5).take 5)
  let constTerm ← SP.extFromWords ((extra.drop 10).take 5)
  let gamma ← SP.extFromWords ((extra.drop 15).take 5)
  let (_,outer) ← reducePads 2 (← addC tailPtr (40 + 9*18)) (← SP.const 10#64) (← SP.extConst 1) zeroExt
  let (target,inner) ← reducePads 1 (← addC tailPtr (40 + 10*18 + 10*13)) (← SP.const 11#64) l zeroExt
  let b ← SP.extMul target gamma
  let c ← SP.extAdd gate (← SP.extMul b gamma)
  let v ← SP.extMul l wire
  let slots ← pure [
    ← SP.extAdd target (product.getD 1 z), ← SP.extAdd b (product.getD 2 z), c,
    ← SP.extAdd v batchCoef, ← SP.extAdd gate (product.getD 3 z),
    product.getD 4 z, product.getD 5 z]
  let mut total ← SP.extLin 0 [(outer,0),(inner,0),(product.getD 0 z,0),(batchResidual,0)]
  total ← SP.extAdd total (← SP.extMul target constTerm)
  for (i,k) in [(30,target),(31,b),(32,c),(55,v),(56,gate)] do
    let msg ← SP.extFromWords (← arenaWordsAt one (2 + 5*i) 5)
    total ← SP.extAdd total (← SP.extMul msg k)
  SP.trapIf (← neqWords (← (slots ++ [total]).flatMapM SP.extToWords) (extra.drop 20))

/-- The final ClaimBatch check follows all earlier sparse zero checks.
Count is a fixture input, in [4,65536). -/
def batchPower (l count : Nat) : SP Nat := do
  let z ← SP.const 0#64
  let one ← SP.const 1#64
  SP.trapIf (← SP.or (← SP.ltu count (← SP.const 4#64)) (← SP.neZero (← SP.shr count 16)))
  let mut scale ← SP.extConst 1
  let mut power := l
  for i in List.range 16 do
    let bit ← SP.shr count i.toUInt8
    let limbs ← SP.extToWords power
    let factor ← (List.range 5).mapM fun j =>
      SP.mux bit (limbs.getD j z) (if j = 0 then one else z)
    scale ← SP.extMul scale (← SP.extFromWords factor)
    power ← SP.extMul power power
  return scale

/-- Differential test book. Arena words 0..296 are the native absorbed
run, 298..307 are the seal and folding challenges, then six expected values
from the native recorder, then batch rows, terminal values and the two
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
      let result ← entryProduct z (← SP.const 298#64) (← SP.const 303#64)
      let actual ← result.flatMapM SP.extToWords
      let expected ← arenaWordsAt one 308 30
      SP.trapIf (← neqWords actual expected)
      let n ← SP.arg0
      SP.trapIf (← SP.or (← SP.ltu n (← SP.const 7#64)) (← SP.ltu (← SP.const 40#64) n))
      let size ← SP.add n (← SP.add (← SP.shl n 2) (← SP.shl n 3))
      let tailPtr ← SP.addK size 169#64
      let tail ← readCells one tailPtr 10
      let value ← SP.extFromWords (tail.take 5)
      let weight ← SP.extFromWords ((tail.drop 5).take 5)
      let ordinal ← SP.arg1
      let scale ← batchPower (← SP.extFromWords (← arenaWordsAt one 303 5)) ordinal
      let init ← SP.extMul scale (← SP.extMul value weight)
      let (coef,sum) ← reducePads 1 (← SP.subK tailPtr 13#64) n scale init
      let coefW ← SP.extToWords coef
      let initW := (← readCells one (← addC tailPtr (40 + 10*18 + 11*13)) 3).take 5
      let single ← SP.eq ordinal (← SP.const 4#64)
      SP.trapIf (← SP.and single (← neqWords initW (← arenaWordsAt one 277 5)))
      let initial ← SP.extFromWords initW
      let residual ← SP.extAdd sum (← SP.extMul coef initial)
      SP.trapIf (← neqWords (coefW ++ (← SP.extToWords residual)) (tail.drop 10))
      entryBank tailPtr coef residual result
      return z, padRow 1 false, padRow 2 true] }

def emitEntryProductFixture (dir : String) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeBinFile s!"{dir}/fp_bank_entry_product.sembook" (encodeSemBook entryProductFixture)

end PanZk.Zkvm.FpBank

/-- Regenerate from panzk/lean with
`lake env lean -j2 --run PanZk/Zkvm/FpBankProduct.lean` after building FpBank. -/
def main : IO Unit :=
  PanZk.Zkvm.FpBank.emitEntryProductFixture "../crates/panzk-zkvm/artifacts/sem_vm"
