module
public import Qsag.Protocol.Aggregation.HemRbrSoundness
public import Qsag.Coding.RateHalfJohnson
public import Qsag.Math.Tactic.CommRing
import Qsag.Tactic.AssuranceKit

/-!
# The rate-1/2 fold certificate folds what the deployed fold folds

`Qsag.RateHalfJohnson` states its fold rounds over `foldOut w r θ α β`, the output at a child
point `y` of a parent word `w` on the two square roots `r y` and `-r y`.
`hemVirtualFoldOracle` is the fold that the extracted `cwyz_duet_fold_fp5` refines
(`qsag_whir_verified.proofs.cwyz_duet_fold_fp5_refines_hemVirtualFoldOracle`, in
`aeneas/lean-whir`): it reads the parent point from `curDom` at `2 idx` and the two parent values
from `curOracle` at `2 idx` and `2 idx + 1`.

`hemVirtualFoldOracle_eq_foldOut` shows the two are the same value whenever those two oracle
entries are the parent word at `r y` and at `-r y` and the child point is `y`. Domain order does
not enter: the deployed `fold_fiber` keeps the partner of `vals[t]` at `vals[t + half]` and the Hem
model keeps it at the next index; both feed the same pair to the same formula, which
`pcs::tests::fold_fiber_pairs_antipodes_at_every_level` checks for the Rust loop.
`hemVirtualFoldOracle_ne_foldOut_of_swapped_pair` shows the identification depends on the order
within the pair: feeding `w(-r y)` first gives a different value whenever the odd half is nonzero.
-/

public section
namespace Qsag
namespace RateHalfFoldWeld
set_option autoImplicit false
open CommRingOps RateHalfJohnson

variable {F : Type} [LawfulField F]

/-- **The Hem fold oracle is `foldOut` at the antipodal pair.** -/
theorem hemVirtualFoldOracle_eq_foldOut (θ α β : F) (curDom foldDom : List F)
    (curOracle : Nat → F) (idx : Nat) (w r : F → F) (y : F)
    (hx : curDom.getD (2 * idx) one = r y) (hy : foldDom.getD idx zero = y)
    (ha : curOracle (2 * idx) = w (r y)) (hb : curOracle (2 * idx + 1) = w (neg (r y))) :
    hemVirtualFoldOracle θ α β curDom foldDom curOracle idx = foldOut w r θ α β y := by
  rw [hemVirtualFoldOracle_def, hx, hy, ha, hb]
  show _ = add (oddHalf w r y) (mul (add α (mul β y))
    (add (evenHalf w r y) (mul θ (oddHalf w r y))))
  unfold oddHalf evenHalf
  constructive_ring

/-- Swapping the two parent values negates the odd half, so the identification fails at every
    point where the odd half is nonzero and `1 + θ (α + β y) ≠ 0`. -/
theorem hemVirtualFoldOracle_ne_foldOut_of_swapped_pair [DecidableEq F] (θ α β : F)
    (curDom foldDom : List F) (curOracle : Nat → F) (idx : Nat) (w r : F → F) (y : F)
    (htwo : add (one : F) one ≠ zero)
    (hx : curDom.getD (2 * idx) one = r y) (hy : foldDom.getD idx zero = y)
    (ha : curOracle (2 * idx) = w (neg (r y))) (hb : curOracle (2 * idx + 1) = w (r y))
    (hodd : oddHalf w r y ≠ zero)
    (hmix : add one (mul θ (add α (mul β y))) ≠ zero) :
    ¬ (hemVirtualFoldOracle θ α β curDom foldDom curOracle idx = foldOut w r θ α β y) := by
  intro h
  rw [hemVirtualFoldOracle_def, hx, hy, ha, hb] at h
  change _ = add (oddHalf w r y) (mul (add α (mul β y))
    (add (evenHalf w r y) (mul θ (oddHalf w r y)))) at h
  -- With the pair swapped the oracle computes `-odd + (α + β y)(even - θ odd)`.
  have hswap : sub (add (mul (LawfulField.inv (mul (add one one) (r y)))
        (sub (w (neg (r y))) (w (r y))))
      (mul (add α (mul β y)) (add (mul (LawfulField.inv (add one one))
        (add (w (neg (r y))) (w (r y))))
        (mul θ (mul (LawfulField.inv (mul (add one one) (r y)))
          (sub (w (neg (r y))) (w (r y))))))))
      (add (oddHalf w r y) (mul (add α (mul β y))
        (add (evenHalf w r y) (mul θ (oddHalf w r y))))) =
      mul (neg (add one one)) (mul (oddHalf w r y) (add one (mul θ (add α (mul β y))))) := by
    unfold oddHalf evenHalf
    constructive_ring
  rw [h, LawfulCommRing.sub_self] at hswap
  have h2 : neg (add (one : F) one) ≠ zero := fun h0 => htwo (by
    have := congrArg neg h0
    rwa [LawfulCommRing.neg_neg, LawfulCommRing.neg_zero F] at this)
  rcases LawfulField.mul_eq_zero hswap.symm with h0 | h0
  · exact h2 h0
  · rcases LawfulField.mul_eq_zero h0 with h1 | h1
    · exact hodd h1
    · exact hmix h1

#verify_constructive Qsag.RateHalfFoldWeld.hemVirtualFoldOracle_eq_foldOut
  Qsag.RateHalfFoldWeld.hemVirtualFoldOracle_ne_foldOut_of_swapped_pair

end RateHalfFoldWeld
end Qsag
end
