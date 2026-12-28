-- SPDX-License-Identifier: AGPL-3.0-or-later
import DsigProximity.CustodyRowBridge
import Dsig.ConcreteSecurity.ShapedRows
import Dsig.Tactics.StdAxioms

/-!
# The binary opening's proximity accounting

Check both calculations independently at the selected row. The generic query
proof uses a common result for the two analyses. Neither can fall back to zero
at this row, since each must return `some`.
-/

namespace DsigProximityBridge

open Dsig.BinField (bin192)
set_option exponentiation.threshold 4096

/-- The exact custody opening row `lastWireRows[7]` (`bitVars = 26, common128, rate 2^-8,
folds = [6, 4, 4], finalVars = 6, powBits = 20, agreement = 72449, m = 643, D = 37085, q = 29`). -/
def custodyRow26 : Dsig.ConcreteSecurity.BinPcsPlan.Row :=
  Dsig.ConcreteSecurity.BinPcsPlan.lastWireRows[7]'(by decide +kernel)

theorem custodyRow26_shape_fields :
    bin192.bits = 192 ∧
    custodyRow26.shape.wordVars = 20 ∧
    custodyRow26.shape.logInvRate = 8 ∧
    custodyRow26.shape.finalVars = 6 ∧
    custodyRow26.shape.agreement = 72449 ∧
    custodyRow26.shape.mcaM = 643 ∧
    custodyRow26.shape.mcaD = 37085 ∧
    custodyRow26.shape.totalFolds = 14 ∧
    custodyRow26.shape.numFibers = 4194304 := by
  decide +kernel

theorem custodyRow26_numFibers_eq :
    custodyRow26.shape.numFibers * 2 ^ 6 = DsigProximity.pow2Mul 14 16384 := by
  rw [custodyRow26_shape_fields.2.2.2.2.2.2.2.2]
  decide +kernel

/-- The folds' numerator over the `2^192`-element field. -/
def custodyNumerator : Nat :=
  13332564085961309942388137374082037837110139466446892950475895

theorem custodyRow26_proximityAt_192 :
    custodyRow26.shape.proximityAt bin192.bits = some (76, custodyNumerator) := by
  decide +kernel

theorem custodyRow26_model :
    DsigProximity.proximityAt bin192.bits custodyRow26.shape.wordVars
      custodyRow26.shape.logInvRate custodyRow26.shape.finalVars custodyRow26.shape.agreement
      custodyRow26.shape.mcaM custodyRow26.shape.mcaD = some (76, custodyNumerator) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, _, _⟩ := custodyRow26_shape_fields
  rw [h0, h1, h2, h3, h4, h5, h6]
  exact DsigProximity.custody_row26_proximity_192.1

#assert_std_axioms custodyRow26_model custodyRow26_proximityAt_192

end DsigProximityBridge
