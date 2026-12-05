import Hfhss.ConcreteSecurity.RealLog

/-!
# Lattice attack cost models (`ConcreteSecurity/LatticeModel.lean`)

Named definitions of the three attack families the estimators evaluate
(`spikes/compact_mlwe_lwe_estimate.py`, `validation/concrete_lattice_estimator.py`), over a
`RealLog K` structure. Nothing here says an LWE instance is hard: the definitions say what a given
attack costs under a given accounting, and the theorems in `Primal.lean`, `Dual.lean`, `Hybrid.lean`
bound those costs from below for every choice of the attack's free parameters.

* **GSA root-Hermite factor** (`logDelta`): `δ(β) = ((πβ)^(1/β) · β / (2πe))^(1 / (2(β-1)))`
  (Chen 2013), used for block sizes `β ≥ 50`.
* **Primal uSVP** (`primalSucceeds`): the ADPS16 condition `σ_e √β ≤ δ(β)^(2β-d) · Vol^(1/d)` for the
  Kannan embedding with the secret rescaled by `ν = σ_e/σ_s`, `d = n + m + 1`, `Vol = q^m ν^n`
  (times `σ_e` when `kannan` is set).
* **Dual distinguisher** (`dualCost`): shortest dual vector `ℓ = δ^(d-ζ) · ((σ_s/σ_e) q)^(n/d)`,
  `τ = ℓ σ_e / q`, advantage `ε = 2^c · exp(-2π²τ²)`, `2^(0.2075β)` vectors per sieve, cost
  `s β + max(0, 2 log2(1/ε) - 0.2075 β)`.
* **Probability-ordered dual hybrid** (`hybridCost`): guess `g` coordinates with a candidate list of
  `N` vectors of total mass `P`, dual on the remaining `n - g` coordinates;
  `N_vec = max(1, ln N) / ε²`, `lattice = s β + max(0, log2 N_vec - 0.2075 β)`,
  `guess = log2 N + log2 N_vec` (`log2 N / 2` under Grover), cost `log2(2^lattice + 2^guess) - log2 P`.

`s` is the core-SVP sieving exponent (`0.292` classical, `0.265` / `0.257` quantum), stored as a
numerator over `2000`.
-/

namespace Hfhss.ConcreteSecurity

open Lean.Grind Std

attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

/-- An LWE instance as an estimator sees it: dimension, modulus, and the variances
    `σ_s² = ssNum / ssDen`, `σ_e² = seNum / seDen` of one secret and one error coordinate. -/
structure LweParams where
  n : Nat
  q : Nat
  ssNum : Nat
  ssDen : Nat
  seNum : Nat
  seDen : Nat
  deriving Repr, DecidableEq

/-- The accounting choices in which the two estimator scripts differ. -/
structure CostModel where
  /-- Sieving exponent times `2000`: `584` is `0.292`, `530` is `0.265`, `514` is `0.257`. -/
  sieveNum : Nat
  /-- `log2` of the number of vectors one sieve returns, per `β`, times `2000` (`415` is `0.2075`). -/
  vecNum : Nat
  /-- The dual vector has length `δ^(d - zeta) · Vol^(1/d)`. -/
  zeta : Nat
  /-- The distinguishing advantage is `2^epsConst · exp(-2π²τ²)`. -/
  epsConst : Nat
  /-- The primal embedding volume carries the extra factor `σ_e`. -/
  kannan : Bool
  /-- The candidate list is searched with Grover (`log2 N / 2` in the guessing term). -/
  grover : Bool
  deriving Repr, DecidableEq

section Field

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

/-- `max` on `K`. -/
noncomputable def rmax (x y : K) : K := @ite K (x ≤ y) (Classical.propDecidable _) y x

theorem le_rmax_left (x y : K) : x ≤ rmax x y := by
  unfold rmax; split
  · assumption
  · exact Std.le_refl _

theorem le_rmax_right (x y : K) : y ≤ rmax x y := by
  unfold rmax; split
  · exact Std.le_refl _
  · rename_i h; grind

namespace RealLog

variable (R : RealLog K)

theorem pi_pos : 0 < R.pi := by
  have h := R.pi_gt
  have h0 : (0 : K) ≤ ((3141592653589793 : Nat) : K) := OrderedRing.natCast_nonneg
  have h1 : (0 : K) < ((1000000000000000 : Nat) : K) := natCast_pos' (by decide)
  rcases LinearOrder.trichotomy 0 R.pi with h' | h' | h'
  · exact h'
  · rw [← h', Semiring.mul_zero] at h; grind
  · have := OrderedRing.mul_neg_of_pos_of_neg h1 h'; grind

theorem e_pos : 0 < R.e := by
  have h := R.e_gt
  have h0 : (0 : K) ≤ ((2718281828459045 : Nat) : K) := OrderedRing.natCast_nonneg
  have h1 : (0 : K) < ((1000000000000000 : Nat) : K) := natCast_pos' (by decide)
  rcases LinearOrder.trichotomy 0 R.e with h' | h' | h'
  · exact h'
  · rw [← h', Semiring.mul_zero] at h; grind
  · have := OrderedRing.mul_neg_of_pos_of_neg h1 h'; grind

theorem div_pos' {x y : K} (hx : 0 < x) (hy : 0 < y) : 0 < x / y := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos hx (Field.IsOrdered.inv_pos_iff.mpr hy)

theorem log2_div {x y : K} (hx : 0 < x) (hy : 0 < y) : R.log2 (x / y) = R.log2 x - R.log2 y := by
  have h := R.log2_mul (x / y) y (div_pos' hx hy) hy
  have hxy : x / y * y = x := by
    have : y ≠ 0 := by grind
    grind
  rw [hxy] at h
  grind

end RealLog

namespace Lattice

variable (R : RealLog K) (P : LweParams) (C : CostModel)

/-- `log2 σ_s²`. -/
def logVarS : K := R.log2 ((P.ssNum : K) / (P.ssDen : K))

/-- `log2 σ_e²`. -/
def logVarE : K := R.log2 ((P.seNum : K) / (P.seDen : K))

/-- `log2 δ(β)` for the GSA root-Hermite factor
    `δ(β) = ((πβ)^(1/β) · β / (2πe))^(1 / (2(β-1)))`. -/
def logDelta (β : Nat) : K :=
  (R.log2 (R.pi * (β : K)) / (β : K) + R.log2 ((β : K) / (2 * R.pi * R.e))) / (2 * ((β : K) - 1))

/-- Sieving cost `s · β` in bits. -/
def sieveBits (β : Nat) : K := (C.sieveNum : K) * (β : K) / 2000

/-- `log2` of the number of short vectors one sieve in dimension `β` returns. -/
def vecBits (β : Nat) : K := (C.vecNum : K) * (β : K) / 2000

/-- `log2` of the embedding-lattice volume with `m` samples. -/
def primalLogVol (m : Nat) : K :=
  (m : K) * R.log2 (P.q : K) + (P.n : K) * ((logVarE R P - logVarS R P) / 2)
    + (if C.kannan then logVarE R P / 2 else 0)

/-- BKZ-`β` recovers the unique short vector from `m` samples (ADPS16, in `log2` form):
    `log2(σ_e √β) ≤ (2β - d) log2 δ(β) + log2(Vol) / d`, `d = n + m + 1`. -/
def primalSucceeds (m β : Nat) : Prop :=
  (logVarE R P + R.log2 (β : K)) / 2
    ≤ (2 * (β : K) - ((P.n : K) + (m : K) + 1)) * logDelta R β
      + primalLogVol R P C m / ((P.n : K) + (m : K) + 1)

/-- `log2 τ`, `τ = ℓ σ_e / q`, for a dual lattice of dimension `d` over `nr` secret coordinates. -/
def dualLogTau (nr d β : Nat) : K :=
  ((d : K) - (C.zeta : K)) * logDelta R β
    + (nr : K) * (R.log2 (P.q : K) + (logVarS R P - logVarE R P) / 2) / (d : K)
    + logVarE R P / 2 - R.log2 (P.q : K)

/-- `max(log2(1/ε), 0)` for `ε = 2^epsConst · exp(-2π²τ²)`: `2π²τ² · log2 e - epsConst`. -/
noncomputable def dualAdvBits (nr d β : Nat) : K :=
  rmax (2 * R.pi ^ 2 * R.exp2 (2 * dualLogTau R P C nr d β) * R.log2 R.e - (C.epsConst : K)) 0

/-- Cost in bits of the dual distinguisher with lattice dimension `d` and block size `β`. -/
noncomputable def dualCost (d β : Nat) : K :=
  sieveBits C β + rmax 0 (2 * dualAdvBits R P C P.n d β - vecBits C β)

/-- Cost in bits of the probability-ordered dual hybrid that guesses `g` coordinates with a list of
    `N` candidates of total probability `mass`, and runs the dual in dimension `d` at block size `β`. -/
noncomputable def hybridCost (g d β N : Nat) (mass : K) : K :=
  let lnvec := 2 * dualAdvBits R P C (P.n - g) d β
    + R.log2 (rmax 1 (R.log2 (N : K) / R.log2 R.e))
  let lattice := sieveBits C β + rmax 0 (lnvec - vecBits C β)
  let guess := (if C.grover then R.log2 (N : K) / 2 else R.log2 (N : K)) + lnvec
  R.log2 (R.exp2 lattice + R.exp2 guess) - R.log2 mass

/-- The hybrid cost with an automorphism-orbit credit, as `validation/concrete_lattice_estimator.py`
    accounts it: the candidate search is charged `max(log2 N - log2 |Aut|, 0)` (after halving under
    Grover), everything else as in `hybridCost`. -/
noncomputable def hybridCostAut (aut g d β N : Nat) (mass : K) : K :=
  let lnvec := 2 * dualAdvBits R P C (P.n - g) d β
    + R.log2 (rmax 1 (R.log2 (N : K) / R.log2 R.e))
  let lattice := sieveBits C β + rmax 0 (lnvec - vecBits C β)
  let guess := rmax ((if C.grover then R.log2 (N : K) / 2 else R.log2 (N : K)) - R.log2 (aut : K)) 0 + lnvec
  R.log2 (R.exp2 lattice + R.exp2 guess) - R.log2 mass

end Lattice

end Field

end Hfhss.ConcreteSecurity
