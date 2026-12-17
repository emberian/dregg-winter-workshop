import PanZk.Zkvm.SemVmRefine
import PanZk.Zkvm.FpRaggedAlgebra
import Dsig.Tactics.StdAxioms

/-! Field-aware evaluator lemmas for the quadratic part of the emitted
`fp_batch_tail` row. `SemBookWP`'s `OpsBWPEnv` is word-only, whereas
`SemVmRefine.evalSrc` executes these operations with `estepX`. -/

namespace PanZk.Zkvm.FpBatchTailFieldWP

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open Dsig.BinField

set_option autoImplicit false

/-- The emitted field operations of `batchPadCoefficients`, with the
starting scale and draw at field indices 0 and 1. -/
def quadraticOps : List SOp :=
  [.extMul 0 1, .extMul 2 1, .extLin 0 [(2, 0, 1), (3, 0, 1)]]

/-- `estepX`, the *actual* `evalSrc` field interpreter, computes the
reverse row's previous weight and its two coefficients. The word state
(including pending replies, log, fuel and status) is unchanged by these
three field operations. -/
theorem quadraticOps_refines (es : ESt) (scale rho : BinExt320) :
    let result := quadraticOps.foldl estepX (es, [scale, rho])
    result.1 = es ∧
    result.2 = [scale, rho, scale * rho, (scale * rho) * rho,
      scale * rho + (scale * rho) * rho] := by
  simp [quadraticOps, estepX, xv, PanZk.Zkvm.BinExtRecursion.frob,
    Dsig.BinField.sqIter]
  field_alg

/-- These are the field instructions emitted by the *production*
`batchPadCoefficients` builder after the two input field slots. -/
theorem quadraticOps_emitted :
    ((FpBank.batchPadCoefficients 0 1).run ⟨2, 2, []⟩).2.ops.reverse = quadraticOps := by
  decide +kernel

/-- Interpret the field instructions at every reverse row, carrying the
previous row's weight into the next row. -/
def interpretedRows (es : ESt) (scale : BinExt320) :
    List BinExt320 → List (BinExt320 × BinExt320 × BinExt320)
  | [] => []
  | rho :: rest =>
    let xs := (quadraticOps.foldl estepX (es, [scale, rho])).2
    (xs.getD 2 0, xs.getD 0 0, xs.getD 4 0) ::
      interpretedRows es (xs.getD 2 0) rest

/-- Algebraic reverse coefficient schedule. The three entries are the
weight passed to the next row, c0, and c2. -/
def coefficientRows (scale : BinExt320) :
    List BinExt320 → List (BinExt320 × BinExt320 × BinExt320)
  | [] => []
  | rho :: rest =>
    let prev := scale * rho
    (prev, scale, prev + prev * rho) :: coefficientRows prev rest

theorem interpretedRows_refines (es : ESt) (scale : BinExt320)
    (rhos : List BinExt320) :
    interpretedRows es scale rhos = coefficientRows scale rhos := by
  induction rhos generalizing scale with
  | nil => rfl
  | cons rho rest ih =>
    have h := quadraticOps_refines es scale rho
    simp only at h
    simp [interpretedRows, coefficientRows, h.2, ih]

#assert_std_axioms quadraticOps_refines
#assert_std_axioms quadraticOps_emitted interpretedRows_refines

end PanZk.Zkvm.FpBatchTailFieldWP
