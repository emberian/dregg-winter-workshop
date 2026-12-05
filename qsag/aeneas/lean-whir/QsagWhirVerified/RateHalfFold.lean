module
public import QsagWhirVerified.Canonical
public import Qsag.Protocol.Aggregation.RateHalfFoldWeld
import Qsag.Tactic.AssuranceKit

/-!
# The extracted fold step is the fold the rate-1/2 certificate certifies

`cwyz_duet_fold_fp5_refines_foldOut` composes the extracted-code weld
`cwyz_duet_fold_fp5_refines_hemVirtualFoldOracle` with
`Qsag.RateHalfFoldWeld.hemVirtualFoldOracle_eq_foldOut`. With the canonical twiddles that
`pcs.rs::fold_fiber` passes (`1/(2x)`, `1/2`, `x²`), the extracted `cwyz_duet_fold_fp5` applied
to the parent values at `x = r y` and at `-x` returns `Qsag.RateHalfJohnson.foldOut` at `y = x²`.
-/

public section
namespace qsag_whir_verified.proofs
open Aeneas Aeneas.Std

theorem cwyz_duet_fold_fp5_refines_foldOut (v0 v1 : Fp5) (x : Qsag.Goldilocks)
    (theta alpha beta : Fp5) (w r : Qsag.QuinticGoldilocks → Qsag.QuinticGoldilocks)
    (y : Qsag.QuinticGoldilocks)
    (hr : r y = Qsag.QuinticGoldilocks.ofBase x)
    (hy : y = Qsag.QuinticGoldilocks.ofBase (Qsag.Goldilocks.mul x x))
    (ha : fp5Abs v0 = w (r y)) (hb : fp5Abs v1 = w (Qsag.CommRingOps.neg (r y))) :
    (fp5Abs <$> cwyz_duet_fold_fp5 v0 v1
      (canonicalFieldWord (Qsag.Goldilocks.mul
        (Qsag.Goldilocks.inv (Qsag.Goldilocks.ofNat 2)) (Qsag.Goldilocks.inv x)))
      (canonicalFieldWord (Qsag.Goldilocks.inv (Qsag.Goldilocks.ofNat 2)))
      (canonicalFieldWord (Qsag.Goldilocks.mul x x)) theta alpha beta) =
      .ok (Qsag.RateHalfJohnson.foldOut w r (fp5Abs theta) (fp5Abs alpha) (fp5Abs beta) y) := by
  let curOracle : Nat → Qsag.QuinticGoldilocks := fun i => if i = 0 then fp5Abs v0 else fp5Abs v1
  rw [cwyz_duet_fold_fp5_refines_hemVirtualFoldOracle v0 v1 x theta alpha beta
    [Qsag.QuinticGoldilocks.ofBase x] [Qsag.QuinticGoldilocks.ofBase (Qsag.Goldilocks.mul x x)]
    curOracle 0 rfl rfl rfl rfl]
  apply congrArg Result.ok
  exact Qsag.RateHalfFoldWeld.hemVirtualFoldOracle_eq_foldOut _ _ _ _ _ curOracle 0 w r y
    hr.symm hy.symm ha hb

#verify_constructive qsag_whir_verified.proofs.cwyz_duet_fold_fp5_refines_foldOut

end qsag_whir_verified.proofs
end
