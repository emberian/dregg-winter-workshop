/-!
# `Dsig.Crypto.NormBatchBound` — exact bounds for one ideal iid ternary JL block

The integer and rational inequalities of `docs/foundations/norm-batch.md`, for the
`dsig-lattice-pcs` norm-batching example: 256 projection rows over 16 × 70 coefficients bounded
by 4, so `B² = 1120 · 4² = 17,920`. Entries of the projection are iid ternary
(`P(±1) = 1/4`, `P(0) = 1/2`). Every quantity is exact; nothing is sampled.

* `ceilingSq`: the rounded-up squared ceiling at the cited factor 27.37, for the cutoffs
  256 B² and 233 B².
* `lowerTail`: at the planner's factor 30, the witness `(391, 7)` in two columns exceeds the
  planner limit, yet a single block accepts it with probability above `1.087 · 2⁻¹²⁸`. Writing
  `N` for the nonzeros of column one, `Z + N ~ Binomial(2N, 1/2)` for the column inner product
  `Z`; column two is bounded by the row count.
* `upperTail`: an honest all-4 row is rejected with probability above `2⁻¹⁰⁷` at 256 B² and
  above `2⁻⁸⁴` at 233 B². A coordinate is `4X` with `X = Binomial(2240, 1/2) − 1120`; on
  `|X| ≤ 168` put `J = ⌊X²/64⌋` and `S = ΣJ`. Exponential tilting by `t = (q+1)/q` and
  Cantelli's inequality on `L < S < U` give `P ≥ Q(L < S < U) · Zⁿ / tᵁ`, with `Z` the
  per-row normalizer against the original law and no discarded mass credited.

The probabilistic reductions are the note's argument; these checks are the arithmetic it rests
on, evaluated by `#guard`.
-/

namespace Dsig.Crypto.NormBatchBound

def rows : Nat := 256
def width : Nat := 16 * 70
def coeff : Nat := 4
def b2 : Nat := width * coeff ^ 2

/-- `C(n, 0), …, C(n, upto)` by the multiplicative recurrence. -/
def binomRow (n upto : Nat) : Array Nat := Id.run do
  let mut row := #[1]
  let mut c := 1
  for k in [0:upto] do
    c := c * (n - k) / (k + 1)
    row := row.push c
  return row

/-- Rounded-up squared ceiling of `cutoff · B²` at factor 27.37. -/
def ceilingSq (cutoff : Nat) : Nat := (100 * (cutoff * b2) + 2736) / 2737

/-- Lower bound on acceptance at factor 30, scaled by `2⁷⁶⁸`: compares
`P(accept) · 2¹²⁸ > 1087/1000` without fractions. -/
def lowerTail : Bool := Id.run do
  let a : Nat := 391
  let b : Nat := 7
  let limit := (rows * b2 + 29) / 30
  let outer := binomRow rows rows
  let mut total : Nat := 0
  for n in [0:rows + 1] do
    let z : Int := Int.fdiv (((rows * b2 : Nat) : Int) - ((a * a * n : Nat) : Int)
      - ((b * b * rows : Nat) : Int)) ((2 * a * b : Nat) : Int)
    if z ≥ -(n : Int) then
      let top := (min ((n : Int) + z) (2 * (n : Int))).toNat
      let inner := binomRow (2 * n) (2 * n)
      let ways := (List.range (top + 1)).foldl (fun s j => s + inner.getD j 0) 0
      total := total + outer.getD n 0 * ways * 2 ^ (2 * rows - 2 * n)
  return decide (a * a + b * b > limit) && decide (total * 2 ^ 128 * 1000 > 1087 * 2 ^ (3 * rows))

/-- Lower bound `2^-bits` on rejecting the all-4 row at `cutoff · B²` with tilt `(q+1)/q` and
window `left < S < upper`. -/
def upperTail (cutoff q upper bits : Nat) : Bool := Id.run do
  let bucket : Nat := 64
  let cap : Nat := 168
  let left : Nat := cutoff * b2 / (bucket * coeff ^ 2)
  let maxJ : Nat := cap ^ 2 / bucket
  let binoms := binomRow (2 * width) (width + cap)
  let mut mass : Nat := 0
  let mut first : Nat := 0
  let mut second : Nat := 0
  for x in [0:cap + 1] do
    let j := x * x / bucket
    let count := (if x = 0 then 1 else 2) * binoms.getD (width + x) 0
    let weight := count * (q + 1) ^ j * q ^ (maxJ - j)
    mass := mass + weight
    first := first + j * weight
    second := second + j * j * weight
  let mean : Rat := (rows : Rat) * (first : Rat) / (mass : Rat)
  let variance : Rat := (rows : Rat) * (((second * mass : Nat) : Rat) - ((first ^ 2 : Nat) : Rat))
    / ((mass ^ 2 : Nat) : Rat)
  let tail (d : Rat) : Rat := variance / (variance + d * d)
  let inside : Rat := 1 - tail (mean - left) - tail ((upper : Rat) - mean)
  let numerator : Int := inside.num * ((mass ^ rows * q ^ upper : Nat) : Int)
  let denominator : Int := (inside.den : Int)
    * (((2 ^ (2 * width) * q ^ maxJ) ^ rows * (q + 1) ^ upper : Nat) : Int)
  return decide ((left : Rat) < mean) && decide (mean < upper) && decide (0 < variance)
    && decide (0 < inside) && decide (numerator * 2 ^ bits > denominator)

#guard b2 = 17920
#guard 256 * b2 = 4587520 ∧ ceilingSq 256 = 167612
#guard 233 * b2 = 4175360 ∧ ceilingSq 233 = 152553
#guard lowerTail
#guard upperTail 256 31 5393 107
#guard upperTail 233 34 4937 84

end Dsig.Crypto.NormBatchBound
