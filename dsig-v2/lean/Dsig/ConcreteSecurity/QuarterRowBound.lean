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
* the final row fixed before 58 (full) or 42/56 (projected) uniform independent draws, with
  replacement, and full authentication even for reconstructed symbols
* for the QROM statement only, a round-by-round reduction with nine bits of
  credit on sampling alone for 18 grinding bits, and the project's CDHZ25
  envelope at 2^64 oracle queries with 384-bit hashes.

The hypotheses below separate the interactive union bound from the assumed
round-by-round and QROM reductions. No reduction from a concrete verifier,
whole-spend composition or hiding theorem is established here.
-/

namespace Dsig.ConcreteSecurity.QuarterRowBound

open Dsig.Spine (binPcsFieldSize frac_mul_le_mul qromEnvelopeAt qromEnvelopeAt_mono)

def height : Nat := 5
def columns : Nat := 512 * 2 ^ 9
def credit : Nat := 18 / 2

structure Plan where
  degree : Nat
  threshold : Nat
  multiplicity : Nat
  queries : Nat

namespace Plan

/-- The squared version of (2m+1) sqrt(D n) ≤ 2m A. -/
abbrev sufficient (p : Plan) (m : Nat) : Prop :=
  (2 * m + 1)^2 * p.degree * columns ≤ (2 * m * p.threshold)^2

def listBound (p : Plan) : Nat :=
  columns * (p.threshold - p.degree) / (p.threshold^2 - columns * p.degree)

def exceptions (p : Plan) : Frac :=
  Frac.ofDiv (height * (2 * p.multiplicity + 1)^3 * columns^2) (3 * p.degree)

def foldError (p : Plan) : Frac := p.exceptions * Frac.twoNeg 320
def checksError (p : Plan) : Frac := Frac.ofDiv (p.listBound * (2 + 319 + 2 * height)) (binPcsFieldSize 320)

/-- Below threshold the agreement count is at most A−1. -/
def sampling (p : Plan) : Frac := (Frac.ofDiv (p.threshold - 1) columns) ^ p.queries

def budget (p : Plan) (bits : Nat) : Frac :=
  p.foldError + p.checksError + p.sampling * Frac.twoNeg bits

abbrev valid (p : Plan) : Prop :=
  1 ≤ p.degree ∧ p.degree + 2 ≤ columns ∧ p.degree + 1 ≤ p.threshold ∧ p.threshold ≤ columns ∧
  columns * p.degree < p.threshold^2 ∧ 3 ≤ p.multiplicity ∧
  p.sufficient p.multiplicity ∧ ¬ p.sufficient (p.multiplicity - 1)

theorem budget_of_terms (p : Plan) {fold checks sample : Frac}
    (hf : fold ≤ p.foldError) (hc : checks ≤ p.checksError) (hs : sample ≤ p.sampling)
    (bits : Nat) :
    fold + checks + sample * Frac.twoNeg bits ≤ p.budget bits :=
  Frac.add_le_add (Frac.add_le_add hf hc) (frac_mul_le_mul hs (Frac.le_refl _))

theorem interactive_le (p : Plan) {fold checks sample acceptance : Frac}
    (hf : fold ≤ p.foldError) (hc : checks ≤ p.checksError) (hs : sample ≤ p.sampling)
    (hunion : acceptance ≤ fold + checks + sample) :
    acceptance ≤ p.budget 0 := by
  have he : sample ≤ sample * Frac.twoNeg 0 := by
    rw [Frac.le_def]
    change sample.num * (sample.den * 1) ≤ sample.num * 1 * sample.den
    simp
  exact Frac.le_trans hunion (Frac.le_trans (Frac.add_le_add (Frac.le_refl _) he)
    (p.budget_of_terms hf hc hs 0))

theorem qrom_le (p : Plan) {fold checks sample rbr advantage : Frac} {rounds : Nat}
    (hf : fold ≤ p.foldError) (hc : checks ≤ p.checksError) (hs : sample ≤ p.sampling)
    (hrbr : rbr ≤ fold + checks + sample * Frac.twoNeg credit)
    (hk : rounds ≤ 64) (hrom : advantage ≤ qromEnvelopeAt 64 rounds 384 rbr)
    {rbrBits bits : Nat} (he : p.budget credit ≤ Frac.twoNeg rbrBits)
    (ha : qromEnvelopeAt 64 64 384 (p.budget credit) ≤ Frac.twoNeg bits) :
    rbr ≤ Frac.twoNeg rbrBits ∧ advantage ≤ Frac.twoNeg bits := by
  have h := Frac.le_trans hrbr (p.budget_of_terms hf hc hs credit)
  exact ⟨Frac.le_trans h he, Frac.le_trans hrom (Frac.le_trans (qromEnvelopeAt_mono (Nat.le_refl _) hk (Nat.le_refl _) h) ha)⟩

end Plan

def full : Plan := ⟨512 - 1, 12000, 14, 58⟩

theorem parameters :
    2^height = 32 ∧ columns = 2^18 ∧ (binPcsFieldSize 320) = 2^320 ∧
    full.valid ∧ full.listBound = 299 ∧ full.exceptions < 5466403516355 ∧ credit = 9 := by
  decide +kernel

set_option exponentiation.threshold 16384 in
/-- The fractional bit counts 258.06 and 130.71 are checked by raising
both sides to integer powers, avoiding logarithms and rounding. -/
theorem numerical :
    full.budget 0 ≤ Frac.twoNeg 258 ∧ (full.budget 0)^50 < Frac.twoNeg 12903 ∧
    full.budget credit ≤ Frac.twoNeg 267 ∧
    qromEnvelopeAt 64 64 384 (full.budget credit) ≤ Frac.twoNeg 130 ∧
    (qromEnvelopeAt 64 64 384 (full.budget credit))^100 < Frac.twoNeg 13071 := by decide +kernel

/-- The earlier byte screen's threshold already misses the envelope using
the sampling term alone, even at zero charged rounds. -/
theorem previous_threshold :
    Frac.twoNeg 128 < qromEnvelopeAt 64 0 384 (({ full with threshold := 12447 } : Plan).sampling * Frac.twoNeg credit) := by
  decide +kernel

/-- Arithmetic on a free fraction `acceptance`: the union bound `hunion` and the term
bounds `hf`, `hc`, `hs` are hypotheses that nothing in the repository discharges. -/
theorem interactive_bound {fold checks sample acceptance : Frac}
    (hf : fold ≤ full.foldError) (hc : checks ≤ full.checksError) (hs : sample ≤ full.sampling)
    (hunion : acceptance ≤ fold + checks + sample) :
    acceptance ≤ Frac.twoNeg 258 :=
  Frac.le_trans (full.interactive_le hf hc hs hunion) numerical.1

/-- As `interactive_bound`, plus the round-by-round reduction `hrbr` and the QROM
reduction `hrom` as undischarged hypotheses. -/
theorem qrom_bound {fold checks sample rbr advantage : Frac} {rounds : Nat}
    (hf : fold ≤ full.foldError) (hc : checks ≤ full.checksError) (hs : sample ≤ full.sampling)
    (hrbr : rbr ≤ fold + checks + sample * Frac.twoNeg credit)
    (hk : rounds ≤ 64) (hrom : advantage ≤ qromEnvelopeAt 64 rounds 384 rbr) :
    rbr ≤ Frac.twoNeg 267 ∧ advantage ≤ Frac.twoNeg 130 :=
  full.qrom_le hf hc hs hrbr hk hrom numerical.2.2.1 numerical.2.2.2.1

#assert_std_axioms parameters numerical previous_threshold interactive_bound qrom_bound

/-! ## Projection onto 456 coefficients

Assume positions 72 through 127 are fixed to zero in every 512-word
physical row. Both the commitment and the verifier's check of Y must
encode the retained words, in the same order, as novel-basis coefficients
of degrees 0 through 455 on the original 2^18-point domain. The inverse
map inserts the zeros for the table claims. Merely omitting zero symbols
on the wire while encoding 512 values does not justify the degree bound.
-/

def projected : Plan := ⟨512 - (128 - 72) - 1, 10973, 106, 56⟩

/-- Everyday80 row experiment. Only the draw count changes here.
This is an interactive opening bound before credit for grinding. -/
def everyday : Plan := { projected with queries := 42 }

theorem everyday_numerical :
    everyday.valid ∧ everyday.budget 0 ≤ Frac.twoNeg 192 ∧
    Frac.twoNeg 192 < ({ everyday with queries := 41 } : Plan).sampling := by decide +kernel

/-- Arithmetic only, as `interactive_bound`: `hunion`, `hf`, `hc` and `hs` are hypotheses. -/
theorem everyday_interactive_bound {fold checks sample acceptance : Frac}
    (hf : fold ≤ everyday.foldError) (hc : checks ≤ everyday.checksError)
    (hs : sample ≤ everyday.sampling) (hunion : acceptance ≤ fold + checks + sample) :
    acceptance ≤ Frac.twoNeg 192 :=
  Frac.le_trans (everyday.interactive_le hf hc hs hunion) everyday_numerical.2.1

#assert_std_axioms everyday_numerical everyday_interactive_bound

theorem projected_parameters :
    projected.degree = 455 ∧ projected.valid ∧ projected.listBound = 2437 ∧
    projected.exceptions < 2432517689478313 := by decide +kernel

/-- At 55 draws even the first integer threshold strictly above the Johnson
boundary misses the 264-bit round budget from sampling alone. -/
theorem projected_55_draws :
    10921^2 ≤ columns * projected.degree ∧ columns * projected.degree < 10922^2 ∧
    Frac.twoNeg 264 <
      ({ projected with threshold := 10922, queries := 55 } : Plan).sampling *
        Frac.twoNeg credit := by decide +kernel

set_option exponentiation.threshold 32768 in
/-- Strictly more than 256.39 interactive bits, 265.27 credited bits and
128.92 QROM bits. The exponents clear the decimal denominators exactly. -/
theorem projected_numerical :
    projected.budget 0 ≤ Frac.twoNeg 256 ∧ (projected.budget 0)^100 < Frac.twoNeg 25639 ∧
    projected.budget credit ≤ Frac.twoNeg 265 ∧
    qromEnvelopeAt 64 64 384 (projected.budget credit) ≤ Frac.twoNeg 128 ∧
    (projected.budget credit)^100 < Frac.twoNeg 26527 ∧
    (qromEnvelopeAt 64 64 384 (projected.budget credit))^25 < Frac.twoNeg 3223 := by decide +kernel

/-- Arithmetic only, as `interactive_bound`: `hunion`, `hf`, `hc` and `hs` are hypotheses. -/
theorem projected_interactive_bound {fold checks sample acceptance : Frac}
    (hf : fold ≤ projected.foldError) (hc : checks ≤ projected.checksError)
    (hs : sample ≤ projected.sampling) (hunion : acceptance ≤ fold + checks + sample) :
    acceptance ≤ Frac.twoNeg 256 :=
  Frac.le_trans (projected.interactive_le hf hc hs hunion) projected_numerical.1

/-- As `qrom_bound` at the projected plan: `hrbr` and `hrom` are undischarged hypotheses. -/
theorem projected_qrom_bound {fold checks sample rbr advantage : Frac} {rounds : Nat}
    (hf : fold ≤ projected.foldError) (hc : checks ≤ projected.checksError)
    (hs : sample ≤ projected.sampling)
    (hrbr : rbr ≤ fold + checks + sample * Frac.twoNeg credit)
    (hk : rounds ≤ 64) (hrom : advantage ≤ qromEnvelopeAt 64 rounds 384 rbr) :
    rbr ≤ Frac.twoNeg 265 ∧ advantage ≤ Frac.twoNeg 128 :=
  projected.qrom_le hf hc hs hrbr hk hrom projected_numerical.2.2.1 projected_numerical.2.2.2.1

#assert_std_axioms projected_parameters projected_55_draws projected_numerical
#assert_std_axioms projected_interactive_bound projected_qrom_bound

end Dsig.ConcreteSecurity.QuarterRowBound
