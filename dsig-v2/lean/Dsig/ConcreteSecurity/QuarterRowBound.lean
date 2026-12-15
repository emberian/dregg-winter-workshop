import Dsig.Spine.Batch
import Dsig.Tactics.StdAxioms

/-!
# Quarter's experimental 32-row opening

Exact arithmetic for `docs/foundations/row-argument.md`. The event is acceptance
when no table agreeing with the committed columns on at least A common
positions satisfies both claims. The external inputs to the calculation are

* fixed authenticated columns over GF(2^64), distinct evaluation points and
  independent uniform challenges over GF(2^320)
* Dao–Kominers–Thaler (2026/2056), Theorem 5.12 and Corollary 7.8, giving
  the exceptional count for five multilinear folds, plus the common-column
  list bound by pairwise intersection
* per candidate, at most two roots for the mixed check (one for the separate
  word challenge), 319 for ring switching and two per sumcheck round
* the final row fixed before 58 independent uniform column draws, with
  replacement, and full authentication even for reconstructed symbols
* for the QROM statement only, a round-by-round reduction with nine bits of
  credit on sampling alone for 18 grinding bits, and the project's CDHZ25
  envelope at 2^64 oracle queries with 384-bit hashes.

The hypotheses below separate the interactive union bound from the assumed
round-by-round and QROM reductions. No reduction from a concrete verifier,
whole-spend composition or hiding theorem is established here.
-/

namespace Dsig.ConcreteSecurity.QuarterRowBound

open Dsig.Spine (binPcsFieldSize frac_mul_le_mul qromEnvelope qromEnvelope_mono)

def height : Nat := 5
def degree : Nat := 512 - 1
def columns : Nat := 512 * 2 ^ 9
def threshold : Nat := 12000
def multiplicity : Nat := 14
def credit : Nat := 18 / 2

/-- The squared version of (2m+1) sqrt(D n) ≤ 2m A. -/
def sufficient (m : Nat) : Prop :=
  (2 * m + 1)^2 * degree * columns ≤ (2 * m * threshold)^2

instance (m : Nat) : Decidable (sufficient m) := by unfold sufficient; infer_instance

def listBound : Nat :=
  columns * (threshold - degree) / (threshold^2 - columns * degree)

def exceptions : Frac :=
  Frac.ofDiv (height * (2 * multiplicity + 1)^3 * columns^2) (3 * degree)

def foldError : Frac := exceptions * Frac.twoNeg 320
def checksError : Frac := Frac.ofDiv (listBound * (2 + 319 + 2 * height)) binPcsFieldSize

/-- Below threshold the agreement count is at most A−1. -/
def sampling (a : Nat) : Frac := (Frac.ofDiv (a - 1) columns) ^ 58

def budget (bits : Nat) : Frac :=
  foldError + checksError + sampling threshold * Frac.twoNeg bits

theorem parameters :
    2^height = 32 ∧ columns = 2^18 ∧ binPcsFieldSize = 2^320 ∧
    1 ≤ degree ∧ degree + 2 ≤ columns ∧ degree + 1 ≤ threshold ∧ threshold ≤ columns ∧
    columns * degree < threshold^2 ∧ 3 ≤ multiplicity ∧
    sufficient multiplicity ∧ ¬ sufficient (multiplicity - 1) ∧
    listBound = 299 ∧ exceptions < 5466403516355 ∧ credit = 9 := by decide +kernel

set_option exponentiation.threshold 16384 in
/-- The fractional bit counts 258.06 and 130.71 are checked by raising
both sides to integer powers, avoiding logarithms and rounding. -/
theorem numerical :
    budget 0 ≤ Frac.twoNeg 258 ∧ (budget 0)^50 < Frac.twoNeg 12903 ∧
    budget credit ≤ Frac.twoNeg 267 ∧
    qromEnvelope 64 (budget credit) ≤ Frac.twoNeg 130 ∧
    (qromEnvelope 64 (budget credit))^100 < Frac.twoNeg 13071 := by decide +kernel

/-- The earlier byte screen's threshold already misses the envelope using
the sampling term alone, even at zero charged rounds. -/
theorem previous_threshold :
    Frac.twoNeg 128 < qromEnvelope 0 (sampling 12447 * Frac.twoNeg credit) := by
  decide +kernel

theorem budget_of_terms {fold checks sample : Frac}
    (hf : fold ≤ foldError) (hc : checks ≤ checksError) (hs : sample ≤ sampling threshold)
    (bits : Nat) :
    fold + checks + sample * Frac.twoNeg bits ≤ budget bits :=
  Frac.add_le_add (Frac.add_le_add hf hc) (frac_mul_le_mul hs (Frac.le_refl _))

theorem interactive_bound {fold checks sample acceptance : Frac}
    (hf : fold ≤ foldError) (hc : checks ≤ checksError) (hs : sample ≤ sampling threshold)
    (hunion : acceptance ≤ fold + checks + sample) :
    acceptance ≤ Frac.twoNeg 258 := by
  have he : sample ≤ sample * Frac.twoNeg 0 := by
    rw [Frac.le_def]
    change sample.num * (sample.den * 1) ≤ sample.num * 1 * sample.den
    simp
  exact Frac.le_trans hunion (Frac.le_trans (Frac.add_le_add (Frac.le_refl _) he)
    (Frac.le_trans (budget_of_terms hf hc hs 0) numerical.1))

theorem qrom_bound {fold checks sample rbr advantage : Frac} {rounds : Nat}
    (hf : fold ≤ foldError) (hc : checks ≤ checksError) (hs : sample ≤ sampling threshold)
    (hrbr : rbr ≤ fold + checks + sample * Frac.twoNeg credit)
    (hk : rounds ≤ 64) (hrom : advantage ≤ qromEnvelope rounds rbr) :
    rbr ≤ Frac.twoNeg 267 ∧ advantage ≤ Frac.twoNeg 130 := by
  have h := Frac.le_trans hrbr (budget_of_terms hf hc hs credit)
  exact ⟨Frac.le_trans h numerical.2.2.1,
    Frac.le_trans hrom (Frac.le_trans (qromEnvelope_mono hk h) numerical.2.2.2.1)⟩

#assert_std_axioms parameters numerical previous_threshold interactive_bound qrom_bound

end Dsig.ConcreteSecurity.QuarterRowBound
