-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedWeightPlans

/-!
# Emitted closing steps and `ends` for `plan6` and `plan7` (with and without columns)
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open SolanaLift.LastProof.OpenSpec (threesOf)

set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 800000

theorem fastPair6 (name : List UInt64) :
    fastPair plan6 name = (fastBodySteps plan6 ++ closeBodyL plan6 (bAtOf plan6), closeN plan6 (bAtOf plan6) + 192 * threesOf plan6) := by
  kernel_rfl

theorem fastPair6c (a b : Nat) (name : List UInt64) :
    fastPair (withCols plan6 a b) name = (fastBodySteps (withCols plan6 a b) ++ closeBodyL (withCols plan6 a b) (bAtOf (withCols plan6 a b)), closeN (withCols plan6 a b) (bAtOf (withCols plan6 a b)) + 192 * threesOf (withCols plan6 a b)) := by
  kernel_rfl

theorem fastPair7 (name : List UInt64) :
    fastPair plan7 name = (fastBodySteps plan7 ++ closeBodyL plan7 (bAtOf plan7), closeN plan7 (bAtOf plan7) + 192 * threesOf plan7) := by
  kernel_rfl

theorem fastPair7c (a b : Nat) (name : List UInt64) :
    fastPair (withCols plan7 a b) name = (fastBodySteps (withCols plan7 a b) ++ closeBodyL (withCols plan7 a b) (bAtOf (withCols plan7 a b)), closeN (withCols plan7 a b) (bAtOf (withCols plan7 a b)) + 192 * threesOf (withCols plan7 a b)) := by
  kernel_rfl

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.fastPair6
  SolanaLift.LastProof.OpeningRun.Weight.fastPair6c
  SolanaLift.LastProof.OpeningRun.Weight.fastPair7
  SolanaLift.LastProof.OpeningRun.Weight.fastPair7c
