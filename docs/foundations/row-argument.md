# What the two row openings establish

The Everyday80 row experiment uses 42 draws and 18 grinding bits. The conditional interactive bound in QuarterRowBound.lean covers the 192-bit target under its hypotheses. The 41-draw sampling term misses. This calculation leaves the transcript and joint hiding obligations open. The 56-draw control below uses Standard128.

**Use the separate word challenge η for hiding experiments.** The mixed
opening discloses a third linear measurement, even when both pad ranks
pass. The separate opening has a fixed-coin translation for its algebraic
messages. Neither result establishes zero knowledge for a spend.

## A bank measurement survives every pad shift

Use [the bit matrix notation](bit-matrix-query.md). In characteristic two,
the public mixed messages give

    H + bᵀS + cV = aᵀMv,       S = M(t + cv).

This holds even for c = 0. For nonzero c, S and P alone already give
the same measurement as (aᵀS + P)/c. Every reserved pad has zero weight
in v. Thus the measurement is invariant under *all* reserved pad shifts.

For example, take two bank positions of weights β and 1, where β is the
second power-basis element of K = GF(2⁶⁴). Change their packed words by
1 and β respectively. V changes by β + β = 0, but the measurement changes
by βa₀ + a₁, generically nonzero. When t on pads spans E = GF(2³²⁰)
over GF(2), one lane with nonzero aᵢ suffices to restore P using pads.
The two inputs now agree on P and V and have disjoint mixed views.
This refutes generic hiding given those answers. Whether two valid
spends with the same earlier view admit such a difference is a separate
question. Any mixed-mode simulation would also have to explain aᵀMv.

## Why 365 works with η

Fix the queries, all coins and the sampled indices. Write F for the 32
physical rows of 512 word values after the [permutation](matrix-opening.md).
In the separate mode S = Mt. Pack the 64 lane bits at each of the 320
binary coordinates of S into one K word, giving L. With α and η drawn
independently after S, the initial claim is

    σ = Σⱼ αʲ Lⱼ + ηV = ⟨F, φ_α(t) + ηv⟩.

Here φ_α replaces binary coordinates by powers of α. Apply the same
address map to both weights and F. Although individual bit lanes are
only binary-linear, L is K-linear in the packed table.

Compare two data assignments with equal V. Use the 72 leading random pad
positions per data row to cancel differences at all distinct samples.
The original value encoding used the first 64 times a selector. The
current encoder maps 72 pad positions to the first 72 novel-basis
coefficients, which span all polynomials of degree below 72. At ≤56
distinct sample points evaluation on these coefficients is surjective.
Physical columns 72 through 127 are fixed to zero in every row before
encoding. Hence these 56 entries of Y are also zero and can be omitted.
The verifier restores them before evaluating Y. The sample locations
are in the encoded domain, so no sampled column is skipped.
Next cancel the difference in Y using the eight uniform rows, restricted
to the 456 retained positions. In a K
basis of polynomials vanishing at the samples, this needs rank five of
the eight row weights over K, independently for each coefficient.

The remaining differences are L and ten E coefficients, hence 370 K
coordinates. Each round sends u and d and updates the claim to
u + r(σ + d) + r²d. The final claim is fixed by Y and the weights.
This imposes exactly five independent K equations on the message space
since the last u has coefficient one. Uniform-row shifts preserving
samples and Y land in their kernel. Rank 365 on even a subset of these
shifts proves they span the kernel. Matching L then restores S and
therefore P = aᵀS. Fixed linear choices give a translation of fresh
uniform pads, reversible by addition of the same shift. In mixed mode
matching S need not restore P, precisely because aᵀMv can change.

This argument covers sampled columns including reconstructed entries.
It excludes Merkle digests, adaptive Fiat–Shamir coins and abort behavior.
The second rank's failure probability remains open. In particular the
[earlier padded batch](../../dsig-v2/crates/dsig-slab/src/claim_batch.rs)
also reads the pad-bearing table. Matching that transcript requires a
joint shift, since changing opening pads can change its clear rounds.

## Degree 455 with the same layout

[Row encoding](../../dsig-v2/crates/dsig-binfield/src/row_tree.rs) now
reads the 456 retained slots as contiguous novel-basis coefficients.
The verifier evaluates Y in that same order. Five row sumchecks still
use physical indices. D = 455, n = 262,144, A = 10,973, m = 106
give list size at most 2,437. With 56 independent draws the
[conditional Lean calculation](../../dsig-v2/lean/Dsig/ConcreteSecurity/QuarterRowBound.lean)
gives 256.39 interactive bits and 128.92 bits in the envelope below.
The parent Quarter descriptor pins the allocation. A separate domain
and fixed query schedule pin this experiment before the first challenge.
The list bound increased substantially, so composition matters.

## Original degree-511 screen for either mode

Assume fixed authenticated columns before the claims and independent
uniform challenges. Use a list of candidate tables agreeing in at least
A **common** columns. With n = 2¹⁸, D = 511, A = 12,000, its size is at
most ⌊n(A−D)/(A²−nD)⌋ = 299 by pairwise intersection at most D.
Interpolation at 512 common positions puts every candidate row over K.

By [Dao, Kominers and Thaler, Theorem 5.12 and Corollary 7.8](https://opencryptology.org/2026/2056),
except with probability below B/|E|, any Y agreeing with the folded
columns in at least A positions folds some table in this list. Here
m = 14 is the least integer ≥ 3 with (2m+1)²Dn ≤ (2mA)², and
B = 5(2m+1)³n²/(3D) < 5,466,403,516,355.

For each candidate falsifying P or V, the mixed check with H fixed
before c costs at most two roots in c to hide a discrepancy with true
lanes. A false lane vector costs at most 319 roots in α by injective
packing. In separate mode the word discrepancy adds at most one root
in η, with the same α bound for lane errors. Five quadratic rounds cost
at most ten more roots per candidate. Y must be fixed before sampling.
If below threshold, all 58 independent draws hit agreement with
probability at most ((A−1)/n)⁵⁸, even when duplicate paths are merged.
Thus the interactive error for accepting with **no** list member
satisfying both answers is bounded by

    (B + 299·(2 + 319 + 10))/2³²⁰ + (11999/262144)⁵⁸ < 2^(-258.06).

This gives list consistency. A composition must track that list through
the earlier claims. For a numerical comparison, divide only the sample
term by 2⁹ under the project's 18-bit grinding convention. Substituting
the resulting ε into the [QROM envelope](../../dsig-v2/crates/dsig-binfield/src/accounting.rs)
with T = 2⁶⁴ queries, 384-bit hashes and up to k = 64 challenge rounds gives

    1.016071 · (320(T+k+1)(T+k)ε + 6380 T³/2³⁸⁴) < 2^(-130.71).

The [byte screen](matrix-opening.md) used A = 12,447, yielding only
127.66 bits in the same calculation. Lowering A changes the proof
analysis alone. These numbers leave room for the original 128-bit goal
conditional on the grinding credit, round-by-round reduction, commitment
binding and composition. They do not certify that goal for this protocol.
