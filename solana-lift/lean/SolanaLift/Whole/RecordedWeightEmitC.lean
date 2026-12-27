-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedWeightPlans

/-!
# Emitted closing steps and `ends` for `plan10` and `plan17` (with and without columns)
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open SolanaLift.LastProof.OpenSpec (threesOf)

set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 800000

theorem fastPair10 (name : List UInt64) :
    fastPair plan10 name = (fastBodySteps plan10 ++ closeBodyL plan10 (bAtOf plan10), closeN plan10 (bAtOf plan10) + 192 * threesOf plan10) := by
  kernel_rfl

theorem fastPair10c (a b : Nat) (name : List UInt64) :
    fastPair (withCols plan10 a b) name = (fastBodySteps (withCols plan10 a b) ++ closeBodyL (withCols plan10 a b) (bAtOf (withCols plan10 a b)), closeN (withCols plan10 a b) (bAtOf (withCols plan10 a b)) + 192 * threesOf (withCols plan10 a b)) := by
  kernel_rfl

theorem fastPair17 (name : List UInt64) :
    fastPair plan17 name = (fastBodySteps plan17 ++ closeBodyL plan17 (bAtOf plan17), closeN plan17 (bAtOf plan17) + 192 * threesOf plan17) := by
  kernel_rfl

theorem fastPair17c (a b : Nat) (name : List UInt64) :
    fastPair (withCols plan17 a b) name = (fastBodySteps (withCols plan17 a b) ++ closeBodyL (withCols plan17 a b) (bAtOf (withCols plan17 a b)), closeN (withCols plan17 a b) (bAtOf (withCols plan17 a b)) + 192 * threesOf (withCols plan17 a b)) := by
  kernel_rfl

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.fastPair10
  SolanaLift.LastProof.OpeningRun.Weight.fastPair10c
  SolanaLift.LastProof.OpeningRun.Weight.fastPair17
  SolanaLift.LastProof.OpeningRun.Weight.fastPair17c
