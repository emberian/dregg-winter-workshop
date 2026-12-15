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

/-- Differential test book. Arena words 0..296 are the native absorbed
run, 298..307 are the seal and folding challenges, then six expected values
taken from the independent Rust sparse-query recorder. -/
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
      return z] }

def emitEntryProductFixture (dir : String) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeBinFile s!"{dir}/fp_bank_entry_product.sembook" (encodeSemBook entryProductFixture)

end PanZk.Zkvm.FpBank

/-- Regenerate from panzk/lean with
`lake env lean -j2 --run PanZk/Zkvm/FpBankProduct.lean` after building FpBank. -/
def main : IO Unit :=
  PanZk.Zkvm.FpBank.emitEntryProductFixture "../crates/panzk-zkvm/artifacts/sem_vm"
