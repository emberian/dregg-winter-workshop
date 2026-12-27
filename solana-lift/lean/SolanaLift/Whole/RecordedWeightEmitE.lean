-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedWeightPlans

/-!
# Emitted closing steps and `ends` for `plan19` (with and without columns)
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open SolanaLift.LastProof.OpenSpec (threesOf)

set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 800000

theorem fastPair19 (name : List UInt64) :
    fastPair plan19 name = (fastBodySteps plan19 ++ closeBodyL plan19 (bAtOf plan19), closeN plan19 (bAtOf plan19) + 192 * threesOf plan19) := by
  kernel_rfl

theorem fastPair19c (a b : Nat) (name : List UInt64) :
    fastPair (withCols plan19 a b) name = (fastBodySteps (withCols plan19 a b) ++ closeBodyL (withCols plan19 a b) (bAtOf (withCols plan19 a b)), closeN (withCols plan19 a b) (bAtOf (withCols plan19 a b)) + 192 * threesOf (withCols plan19 a b)) := by
  kernel_rfl

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.fastPair19
  SolanaLift.LastProof.OpeningRun.Weight.fastPair19c
