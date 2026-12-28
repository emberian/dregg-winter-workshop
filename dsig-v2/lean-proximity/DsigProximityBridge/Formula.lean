-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.Batch
import Dsig.Tactics.StdAxioms
import DsigProximity.CustodyRowBridge

/-!
# Agreement of the two proximity calculations

The binary opening and its Mathlib analysis define their own arithmetic.
The results coincide for every width and shape, including failed checks.
-/

namespace DsigProximityBridge

set_option exponentiation.threshold 4096

open Dsig.ConcreteSecurity
open Dsig.Spine (BinPcsShape)

private theorem isqrtGo_eq (x : Nat) : ∀ fuel lo hi,
    DsigProximity.isqrtGo x fuel lo hi =
      BinPcsAffine.isqrtGo x fuel lo hi := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ k ih =>
    intro lo hi
    simp only [DsigProximity.isqrtGo, BinPcsAffine.isqrtGo, ih]

private theorem floorSqrt_eq : DsigProximity.floorSqrt = BinPcsAffine.floorSqrt :=
  funext fun x => isqrtGo_eq x 256 0 (x + 1)

private theorem ceilSqrt_eq : DsigProximity.ceilSqrt = BinPcsAffine.ceilSqrt := by
  funext x
  unfold DsigProximity.ceilSqrt BinPcsAffine.ceilSqrt
  simp only [floorSqrt_eq]

private theorem levelB_eq : DsigProximity.levelB = BinPcsAffine.levelB := by
  funext n d a
  unfold DsigProximity.levelB BinPcsAffine.levelB
  simp only [ceilSqrt_eq]

private theorem levelBound_eq : DsigProximity.levelBound = BinPcsAffine.levelBound := by
  funext n d a m bigD
  unfold DsigProximity.levelBound BinPcsAffine.levelBound
  simp only [ceilSqrt_eq, levelB_eq, show DsigProximity.IsCeilSqrt =
    BinPcsAffine.IsCeilSqrt from rfl]
  rfl

private theorem levelBoundAt_eq : DsigProximity.levelBoundAt = BinPcsAffine.levelBoundAt := by
  funext logF n d a m bigD
  unfold DsigProximity.levelBoundAt BinPcsAffine.levelBoundAt
  simp only [levelBound_eq, levelB_eq]
  rfl

-- Compare the step functions first. Splitting the accumulator and level keeps
-- conversion from normalizing the 256-step square-root search inside the fold.
private theorem mcaSum_eq : DsigProximity.mcaSum = BinPcsAffine.mcaSum := by
  funext w r f c m bigD
  unfold DsigProximity.mcaSum BinPcsAffine.mcaSum
  refine congrArg (fun step : Option Nat → Nat → Option Nat =>
    (List.range (w - f)).foldl step (some 0)) ?_
  funext acc i
  have lev : DsigProximity.level = BinPcsAffine.level := rfl
  simp only [lev]
  cases acc with
  | none => rfl
  | some x =>
    cases BinPcsAffine.level w r f c (i + 1) with
    | none => rfl
    | some triple =>
      rcases triple with ⟨n, d, a⟩
      simp only [levelBound_eq]

private theorem mcaSumAt_eq : DsigProximity.mcaSumAt = BinPcsAffine.mcaSumAt := by
  funext logF w r f c m bigD
  unfold DsigProximity.mcaSumAt BinPcsAffine.mcaSumAt
  refine congrArg (fun step : Option Nat → Nat → Option Nat =>
    (List.range (w - f)).foldl step (some 0)) ?_
  funext acc i
  have lev : DsigProximity.level = BinPcsAffine.level := rfl
  simp only [lev]
  cases acc with
  | none => rfl
  | some x =>
    cases BinPcsAffine.level w r f c (i + 1) with
    | none => rfl
    | some triple =>
      rcases triple with ⟨n, d, a⟩
      simp only [levelBoundAt_eq]

private theorem proximity_eq : DsigProximity.proximity = BinPcsAffine.proximity := by
  funext w r f c m bigD
  unfold DsigProximity.proximity BinPcsAffine.proximity
  have hlb : DsigProximity.listBound? = BinPcsAffine.listBound? := rfl
  have hab : DsigProximity.agreementBits = BinPcsAffine.agreementBits := rfl
  simp only [hab, hlb]
  split
  · rfl
  · cases BinPcsAffine.listBound? w r f c with
    | none => rfl
    | some l =>
      simp only [mcaSum_eq]
      cases BinPcsAffine.mcaSum w r f c m bigD <;> rfl

/-- The two checkers use the same accounting, including the test that can return `none`.
Compare their functions before instantiating the shape to avoid reducing the square-root
search at a large concrete input. -/
theorem proximityAt_eq_shape (p : BinPcsShape) (b : Nat) :
    DsigProximity.proximityAt b p.wordVars p.logInvRate p.finalVars p.agreement p.mcaM p.mcaD =
      p.proximityAt b := by
  unfold DsigProximity.proximityAt BinPcsShape.proximityAt BinPcsShape.proximity
  simp only [proximity_eq]
  cases BinPcsAffine.proximity p.wordVars p.logInvRate p.finalVars
      p.agreement p.mcaM p.mcaD with
  | none => rfl
  | some pair =>
    rcases pair with ⟨l, mca⟩
    simp only [mcaSumAt_eq]

#assert_std_axioms proximityAt_eq_shape

end DsigProximityBridge
