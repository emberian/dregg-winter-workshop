-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedWeightPlans

/-!
# Emitted closing steps and `ends` for `plan8` and `plan9` (with and without columns)
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open SolanaLift.LastProof.OpenSpec (threesOf)

set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 800000

theorem fastPair8 (name : List UInt64) :
    fastPair plan8 name = (fastBodySteps plan8 ++ closeBodyL plan8 (bAtOf plan8), closeN plan8 (bAtOf plan8) + 192 * threesOf plan8) := by
  kernel_rfl

theorem fastPair8c (a b : Nat) (name : List UInt64) :
    fastPair (withCols plan8 a b) name = (fastBodySteps (withCols plan8 a b) ++ closeBodyL (withCols plan8 a b) (bAtOf (withCols plan8 a b)), closeN (withCols plan8 a b) (bAtOf (withCols plan8 a b)) + 192 * threesOf (withCols plan8 a b)) := by
  kernel_rfl

theorem fastPair9 (name : List UInt64) :
    fastPair plan9 name = (fastBodySteps plan9 ++ closeBodyL plan9 (bAtOf plan9), closeN plan9 (bAtOf plan9) + 192 * threesOf plan9) := by
  kernel_rfl

theorem fastPair9c (a b : Nat) (name : List UInt64) :
    fastPair (withCols plan9 a b) name = (fastBodySteps (withCols plan9 a b) ++ closeBodyL (withCols plan9 a b) (bAtOf (withCols plan9 a b)), closeN (withCols plan9 a b) (bAtOf (withCols plan9 a b)) + 192 * threesOf (withCols plan9 a b)) := by
  kernel_rfl

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.fastPair8
  SolanaLift.LastProof.OpeningRun.Weight.fastPair8c
  SolanaLift.LastProof.OpeningRun.Weight.fastPair9
  SolanaLift.LastProof.OpeningRun.Weight.fastPair9c
