# Sharp integer ceilings for Ring71 multiplication

For the [existing challenge sets](../../dsig-v2/crates/dsig-lattice-pcs/src/ring71.rs),
the smallest uniform **integer** multiplier on the Euclidean norm of
power-basis lifts is **85 for Standard128** and **78 for Everyday80**.
The calculation uses the same 70 coordinates that
[DSIG folds](https://github.com/emberian/dregg-winter-workshop/blob/db5fe3434/dsig-v2/crates/dsig-lattice-pcs/src/fold_ring71.rs).
It needs no change to the short challenge sampler.

| Challenge | Simple squared bound | Sharper squared bound | Attained squared ratio above | Integer ceiling |
| --- | ---: | ---: | ---: | ---: |
| 30 signs, 11 doubled signs | 7958 | 7183 | 7058 | 85 |
| 28 signs, 9 doubled signs | 6660 | 6079 | 5942 | 78 |

[Ring71Metric.lean](../../dsig-v2/lean/Dsig/Crypto/Ring71Metric.lean)
checks the scalar inequalities with exact rationals and constructs the
integer witnesses for the lower bounds (`#guard`; from `dsig-v2/lean` run
`lake env lean Dsig/Crypto/Ring71Metric.lean`).
The squared upper bounds may have slack.

## Which lattice?

Append a zero to a power-basis lift u. Work over the integers before field
reduction. In length 71 cyclic coordinates the kernel of reduction modulo
Φ₇₁ is the integer multiples of the all-ones vector **1**. The unique
orthogonal representative Pu = u − **1** sum(u)/71 has

    ‖Pu‖² = ‖u‖² − sum(u)²/71.

Its lattice is the dual of A₇₀ in the zero-sum hyperplane. Indeed its
pairings with all coordinate differences are integers, and conversely
any such zero-sum vector is the projection of its integer differences
from coordinate 70. Requiring integer zero-sum representatives selects
A₇₀ itself, an index-71 sublattice. The missing class label is sum(u)
modulo 71, a surjective map witnessed by the constant 1. Division by 71
in the base field is possible but need not produce short centered lifts.

For any cyclic product h = c ∗ u, write red(h) for the first 70 entries
minus h₇₀. Orthogonality gives the exact identity

    ‖red(h)‖² = ‖Ph‖² + 71 |(Ph)₇₀|².

Thus the power norm can exceed the projected norm by √71, attained by
70 equal nonzero coefficients with a final zero. A simple bound uses
Ph = c ∗ Pu = Pc ∗ u. Sum the norms of the shifted copies of Pu for the
first term, then use Cauchy–Schwarz on one shifted row of Pc for the
second. The squared multiplier is at most ‖c‖₁² + 71 ‖c‖².
Centering the resulting power coefficients modulo p can only decrease
their absolute values.

## Charging both terms to one Fourier budget

Use the unitary length-71 DFT for u, with coordinates xₖ. Write λₖ
for the **unnormalized** DFT of c, so cyclic multiplication scales
xₖ by λₖ. Projection deletes frequency zero. With aₖ = |λₖ|²,
the exact output square is

    Σₖ aₖ |xₖ|² + |Σₖ ωₖ λₖ xₖ|²

over the 70 nonzero frequencies, where the phases ωₖ recover coordinate
70. For B greater than every aₖ, weighted Cauchy–Schwarz bounds the
second term by

    (Σₖ aₖ/(B−aₖ)) (Σₖ (B−aₖ)|xₖ|²).

If the first factor is at most one, Parseval gives the desired B ‖u‖².

For each nonzero frequency the 71 unsigned roots are a permutation of
the 71st roots of unity. Allowing either sign gives the regular 142-gon.
Any m distinct vertices sum to a vector of length at most
S(m) = sin(mπ/142)/sin(π/142). Project onto the direction of the sum
and take the m vertices with largest projection. They are consecutive
(up to endpoint ties), so the geometric series gives the bound.
Count all occupied positions once, then the doubled positions again.
For counts t₁ and t₂ this gives aₖ ≤ (S(t₁+t₂) + S(t₂))² ≤ M.
The Lean check brackets π between 333/106 and 355/113 and uses alternating
Taylor bounds on increasing sine over [0,1].

Conjugate pairs have equal energy. Parseval bounds the sum over one
member of each pair by H = 71 ‖c‖²/2. The function a/(B−a) increases
and is convex on [0,M]. Moving mass from a smaller entry to a larger
one until one is empty or full increases the sum. Here M ≤ H ≤ 2M,
so the worst allocation permitted by these constraints is M, H−M,
then zeros. It suffices to check

    2 M/(B−M) + 2 (H−M)/(B−H+M) ≤ 1.

The triples (M,H,B) are (2163,2627,7183) and (1764,2272,6079).
For the other direction, alternate signs on consecutive positions,
double the middle t₂, and form the actual reduction matrix T. Start
with the row that produces h₇₀ and apply TᵀT once. The Lean check evaluates
‖Tu‖²/‖u‖² for that vector exactly. Both examples exceed the square
of the preceding integer.

## Using the result

In [OuterLab's squared lift calculation](../../dsig-v2/crates/dsig-lattice-pcs/src/outer_lab.rs),
the Standard128 factor on the extracted input square can use
1 + (arity − 1) × 7183 in place of 1 + (arity − 1) × 124².
For a linear sum of norms use 85 directly. These are inequalities for
multiplication alone. Any planner change must keep prover and verifier
parameters aligned and account separately for JL extraction and the
remaining lift terms. The inequalities alone imply no new security tier.

## OuterLab71 measurement

In an isolated copy, change only `CHAL71_STD128_OP2_CEIL` from 124 to
85 and run both [dense bit controls](outerlab-breakdown.md) with the same
fixed coins. Both openings verified and the component totals matched
serialization. The 124 column uses the published control measurements.

| 2²⁰ bits | Body at 124 | Body at 85 | Separate root | Round input lengths at 85 | Inner ranks at 85 |
| --- | ---: | ---: | ---: | --- | --- |
| General | 121,839 B | 118,539 B | 5,340 B | 2954, 763 | 15, 18 |
| One limb | 71,786 B | 71,082 B | 2,136 B | 2844, 846, 390 | 7, 9, 12 |

The general setup saves 3,300 bytes, including four fewer final t rings
(2,136 bytes). The one-limb setup saves 704 bytes entirely in the
final witness, which shrinks from 23,135 to 22,431 bytes. Both retain
their previous arities. This changes round dimensions, so existing
proofs should use the original plan.
