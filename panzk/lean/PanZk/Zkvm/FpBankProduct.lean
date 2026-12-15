import PanZk.Zkvm.FpBank

/-!
Entry WordAnd product contribution to the hidden mask bank.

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

/-- One fixture row holds ρ, one alignment word, m0, m2 and both
coefficient deltas from the independent native sparse query. Accumulate
the corresponding contribution to the public residual simultaneously. -/
def batchPadRow : SemSrc := SP.regionC 1 "fp_batch_pad_row" 1 10 do
  let one ← SP.const 1#64
  let ptr ← SP.arg0
  let left ← SP.arg1
  let scale ← SP.extFromWords (← (List.range 5).mapM SP.carryIn)
  let acc ← SP.extFromWords (← (List.range 5).mapM fun k => SP.carryIn (5 + k))
  let row ← readCells one ptr 13
  let (c0,c2,prev) ← batchPadCoefficients scale (← SP.extFromWords (row.take 5))
  let m0 ← SP.extFromWords ((row.drop 6).take 5)
  let m2 ← SP.extFromWords ((row.drop 11).take 5)
  let sum ← SP.extAdd acc (← SP.extAdd (← SP.extMul c0 m0) (← SP.extMul c2 m2))
  let expected := row.drop 16
  SP.trapIf (← neqWords ((← SP.extToWords c0) ++ (← SP.extToWords c2)) expected)
  let more ← SP.ltu one left
  let fin ← SP.isZero more
  let prevW ← SP.extToWords prev
  let sumW ← SP.extToWords sum
  let next ← SP.callNext more one (← SP.subK ptr 13#64) (← SP.sub left one) (prevW ++ sumW)
  let pair ← SP.consAlloc fin (← packExt5 fin prevW) (← packExt5 fin sumW)
  SP.mux more next pair

/-- Differential test book. Arena words 0..296 are the native absorbed
run, 298..307 are the seal and folding challenges, then six expected values
from the native recorder, followed by the batch rows and four terminals.
The fixture uses one claim, whose padded constant is the entry segment send. -/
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
      let l2 := result.getD 4 z
      let l4 ← SP.extMul l2 l2
      let init ← SP.extMul l4 (← SP.extMul value weight)
      let pair ← SP.callC one one (← SP.subK tailPtr 13#64) n
        ((← SP.extToWords l4) ++ (← SP.extToWords init))
      let (coefPtr, sumPtr) ← SP.consRead one pair
      let coefW ← unpackExt5 one coefPtr
      let sum ← SP.extFromWords (← unpackExt5 one sumPtr)
      let initial ← SP.extFromWords (← arenaWordsAt one 277 5)
      let residual ← SP.extAdd sum (← SP.extMul (← SP.extFromWords coefW) initial)
      SP.trapIf (← neqWords (coefW ++ (← SP.extToWords residual)) (tail.drop 10))
      return z, batchPadRow] }

def emitEntryProductFixture (dir : String) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeBinFile s!"{dir}/fp_bank_entry_product.sembook" (encodeSemBook entryProductFixture)

end PanZk.Zkvm.FpBank

/-- Regenerate from panzk/lean with
`lake env lean -j2 --run PanZk/Zkvm/FpBankProduct.lean` after building FpBank. -/
def main : IO Unit :=
  PanZk.Zkvm.FpBank.emitEntryProductFixture "../crates/panzk-zkvm/artifacts/sem_vm"
