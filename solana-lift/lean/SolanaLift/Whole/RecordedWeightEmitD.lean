-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedWeightPlans

/-!
# Emitted closing steps and `ends` for `plan18` (with and without columns)
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open SolanaLift.LastProof.OpenSpec (threesOf)

set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 800000

theorem fastPair18 (name : List UInt64) :
    fastPair plan18 name = (fastBodySteps plan18 ++ closeBodyL plan18 (bAtOf plan18), closeN plan18 (bAtOf plan18) + 192 * threesOf plan18) := by
  kernel_rfl

theorem fastPair18c (a b : Nat) (name : List UInt64) :
    fastPair (withCols plan18 a b) name = (fastBodySteps (withCols plan18 a b) ++ closeBodyL (withCols plan18 a b) (bAtOf (withCols plan18 a b)), closeN (withCols plan18 a b) (bAtOf (withCols plan18 a b)) + 192 * threesOf (withCols plan18 a b)) := by
  kernel_rfl

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.fastPair18
  SolanaLift.LastProof.OpeningRun.Weight.fastPair18c
