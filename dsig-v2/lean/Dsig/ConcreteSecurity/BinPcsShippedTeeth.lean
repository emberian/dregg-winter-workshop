import Dsig.ConcreteSecurity.BinPcsShipped

/-!
# `BinPcs` plan rows: where they sit, and what the affine fold buys

Checks over the generated table `shippedRows`, by kernel reduction, beside
`shippedRows_meet` and `shippedRows_tight` (one query fewer misses):

* `shippedRows_inside_johnson`: every row's query agreement `theta = agreement / 2^20` is above
  `sqrt(rho)` (`agreement^2 · 2^logInvRate > 2^40`), the Johnson bound the analysis needs.
* `shippedRows_at_unique_decoding`: the rows of rate `1/2` (`13 .. 17` bits, both targets) have
  `theta` at or above the unique-decoding agreement `(1 + rho) / 2 = 3/4`: at their smallest level
  (`2^(finalVars + 1)` points) the interpolation inequality needs that much. Every other row is
  strictly below it, between the two radii.
* `shippedRows_scalar_fold_lower_bound`: `[CWYZ26]` Proposition 6.1 bounds the MCA error of a
  scalar combiner at the same threshold from below by `(1 + ⌊(n_j - A_j)/2⌋) / q` per fold (agreement
  loss `1`). Charged instead of the affine fold's `mca / q^2`, it leaves every `Classical128` row and
  the `Qrom128` rows up to `2^58` bits meeting their targets at `q = 2^320`, and fails exactly the
  `Qrom128` rows of `2^59 .. 2^64` bits. This is a lower bound for a scalar fold, not an analysis of
  one: it says which rows a scalar fold could not reach, not that the others are sound with it.
* `shippedRows_scalar_fold_fails_at_128`: over a `2^128`-element challenge field the same per-fold
  scalar lower bound alone is above every row's round-by-round level.
-/

namespace Dsig.ConcreteSecurity.BinPcsPlan

set_option exponentiation.threshold 8192

open Dsig.ConcreteSecurity.BinPcsAffine (level)

namespace Row

/-- `theta > sqrt(rho)`: `agreement^2 · 2^logInvRate > 2^40`. -/
def insideJohnson (r : Row) : Bool := decide (2 ^ 40 < r.agreement * r.agreement * 2 ^ r.logInvRate)

/-- `theta < (1 + rho) / 2`: `agreement · 2^(logInvRate + 1) < 2^20 (2^logInvRate + 1)`. -/
def belowUniqueDecoding (r : Row) : Bool :=
  decide (r.agreement * 2 ^ (r.logInvRate + 1) < 2 ^ 20 * (2 ^ r.logInvRate + 1))

/-- `sum_{j=1}^{k} (1 + ⌊(n_j - A_j) / 2⌋)`: `[CWYZ26]` Proposition 6.1's lower bound on a scalar
combiner's MCA error at level `j`'s threshold, times `q`, summed over the folds. -/
def scalarMcaNum (r : Row) : Nat :=
  ((List.range (r.wordVars - r.finalVars)).map fun i =>
    match level r.wordVars r.logInvRate r.finalVars r.agreement (i + 1) with
    | some (n, _, a) => 1 + (n - a) / 2
    | none => 0).sum

/-- The row's round-by-round error with the folds charged the scalar lower bound
`scalarMcaNum / q` in place of `mca / q^2`. -/
def rbrScalar (r : Row) : Frac :=
  let q := (Dsig.Spine.binPcsFieldSize 320)
  let l := r.shape.listBound
  Frac.max
    (Frac.max ⟨l * (maxClaims - 1), q, (Dsig.Spine.binPcsFieldSize_pos 320)⟩
      ⟨319 * l, q, (Dsig.Spine.binPcsFieldSize_pos 320)⟩)
    (Frac.max ⟨2 * l, q, (Dsig.Spine.binPcsFieldSize_pos 320)⟩
      (Dsig.Spine.binPcsQueryTerm r.shape * Frac.twoNeg r.credit +
        ⟨r.scalarMcaNum, q, (Dsig.Spine.binPcsFieldSize_pos 320)⟩))

/-- The row's level and target with the scalar lower bound charged. -/
def meetsScalar (r : Row) : Bool :=
  decide (r.rbrScalar ≤ Frac.twoNeg r.rbrBits) &&
    decide ((match r.target with
      | .classical128 => Dsig.Spine.classicalEnvelopeAt (8 * r.target.digestBytes) r.rbrScalar
      | .qrom128 | .qrom148 =>
        Dsig.Spine.qromEnvelopeAt 64 r.challengeRounds (8 * r.target.digestBytes) r.rbrScalar
      | .common128 => r.rbrScalar
      | .everyday80 => everyday80Envelope (8 * r.target.digestBytes) r.challengeRounds r.rbrScalar)
        ≤ Frac.twoNeg r.soundnessBits)

end Row

/-- Every row's agreement is above `sqrt(rho)`. -/
theorem shippedRows_inside_johnson : shippedRows.all Row.insideJohnson = true := by
  decide +kernel

/-- The rows at or above the unique-decoding agreement are exactly those of rate `1/2`. -/
theorem shippedRows_at_unique_decoding :
    (shippedRows.filter fun r => !r.belowUniqueDecoding).map (fun r => (r.bitVars, r.target, r.logInvRate)) =
      [(13, .classical128, 1), (14, .classical128, 1), (15, .classical128, 1), (16, .classical128, 1),
        (17, .classical128, 1), (13, .qrom128, 1), (14, .qrom128, 1), (15, .qrom128, 1),
        (16, .qrom128, 1), (17, .qrom128, 1)] := by
  decide +kernel

/-- Charged `[CWYZ26]` Proposition 6.1's scalar-combiner lower bound per fold at `q = 2^320`,
exactly the `Qrom128` rows of `59 .. 64` bits miss their target; every other row still meets it. -/
theorem shippedRows_scalar_fold_lower_bound :
    (shippedRows.filter fun r => !r.meetsScalar).map (fun r => (r.bitVars, r.target)) =
      [(59, .qrom128), (60, .qrom128), (61, .qrom128), (62, .qrom128), (63, .qrom128),
        (64, .qrom128)] := by
  decide +kernel

/-- Over a `2^128` field the per-fold scalar lower bound alone exceeds every row's
round-by-round level. -/
theorem shippedRows_scalar_fold_fails_at_128 :
    shippedRows.all (fun r =>
      decide (Frac.twoNeg r.rbrBits < (⟨r.scalarMcaNum, 2 ^ 128, Nat.two_pow_pos 128⟩ : Frac))) = true := by
  decide +kernel

#assert_std_axioms shippedRows_inside_johnson shippedRows_at_unique_decoding shippedRows_scalar_fold_lower_bound
  shippedRows_scalar_fold_fails_at_128

end Dsig.ConcreteSecurity.BinPcsPlan
