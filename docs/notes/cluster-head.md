# Static clusters and exact vocabulary screening

[Source](../../scripts/epoch27/cluster_head.rs) · [Per-draw counts](cluster-head.json) · [72-draw portable fixture](cox-decision.md)

Can a trusted geometric index eliminate most of the 248,320 vocabulary rows before fetching the weights? With 1,024 clusters, **every learned cluster survived every query**. Sorting members by their individual residual norms helped slightly. The strongest static screen below saved 0.174% of the dense products.

| Static partition | Surviving groups / 73,728 | Rows at group maximum | Rows after individual sorted bound | Rows with ideal group maxima |
|---|---:|---:|---:|---:|
| Balanced projected bisection | 73,728 | 17,879,040 | 17,861,661 | 17,468 |
| Consecutive token IDs | 73,667 | 17,864,217 | 17,857,878 | 17,461 |
| Increasing column scale | 73,681 | 17,867,666 | 17,848,017 | 17,462 |

All counts include the true winner, supplied as a claim and independently recomputed. The ideal column gives each group the actual best score and ID for the particular query. It illustrates the leverage available from a tighter envelope and already uses the answer. All three partitions retain roughly 242 rows per ideal query. This separates the weakness of the tested bounds from the attainable selectivity of the grouping. It is no impossibility result about better clustering or different representations.

## Exact geometry

The fitted partition folds all 5,120 coordinates of each dequantized weight into 32 signed sums with fixed pseudorandom signs. Ten balanced splits use the largest-variance feature and two median updates along the difference of the current child means. It uses weights only. Sorting and floating-point fits determine membership. Correctness is independent of the partition.

Here Q = 2³⁸. Every column's binary32 scale is checked to equal a positive integer sⱼ divided by Q with sⱼ < 2²⁶. Put vⱼ = sⱼ wⱼ for signed integer weights wⱼ. A group centroid c is the mean of its v vectors rounded to multiples of 2¹⁸, stored as signed int16 coefficients. Compute the radius Rⱼ = ceil(||vⱼ − c||₂) against this actual rounded center. The integer upper bound is

    x · vⱼ ≤ x · c + ceil(||x||₂) Rⱼ.

Take the largest radius for group pruning. For a surviving group the upper bound is monotone in Rⱼ, so binary search can skip the low-radius prefix. Whole groups and prefixes retain ties, then individual tests apply the smaller-ID rule. The scan checks every envelope against its captured logit, verifies the partition split, and requires the true winner to survive a false runner-up claim. Unit controls exercise zero-radius duplicates, an orthogonal pair with loose radius, and numerical ties.

For rescaling, the signed dot is below 2²⁹ in magnitude and the activation step has at most 24 significant bits. Their product is exact in binary64. Convert the integer upper bound to binary64, step upward if rounded down, divide by Q, multiply by the positive activation step and round to binary32. Monotonicity preserves the bound. The experiment assumes an authenticated index, hidden row and coarse products. It creates no authentication proof.

The minimal centroid table alone reads 10 MiB and costs 5,242,880 MACs per query. Radius and ID arrays add 2,979,840 bytes at 8 + 4 bytes per row, plus offsets and group maxima. Sorted searches used 663,552 radius probes. For perspective, 1,024 center products per query cost more MACs than the best static saving of 31,023 rows across all 72 queries. There are no measured service speedups here.

## Restricting refinement to eight-bit survivors

The [existing coarse certificate](cox-decision.md) uses h = floor(x / 4) and p = h · w. The full input bound above eliminated **none** of its 84 exact rows. For a sharper residual check define z = 2 (x mod 4) − 3. Then

    2 x · w = 8 p + 3 sum(w) + z · w.

Bound z · w by the same centroid formula applied to z and divided by sⱼ, using integer floor on the completed expression. This reduces 84 rows to 83. Setting the center to zero and using the ordinary integer weight norm also gives 83 in each partition.

The 72 winners still need full evaluation. Among 12 challengers, evaluate z · w one 128-coordinate block at a time. On the unread suffix the error is at most floor(sqrt(||z_tail||² ||w_tail||²)). Both squared norms can be decremented from trusted totals as each block is consumed. Stop when the challenger loses even at this upper endpoint.

| Order | Challenger blocks | Including winners |
|---|---:|---:|
| Full refinement | 480 | 3,360 |
| Natural prefix | 263 | 3,143 |
| Descending weight block energy | 252 | 3,132 |

The two difficult coffee and garden challengers needed 40/40 and 38/40 blocks in both orders. Sorting saves only 11 blocks across the fixture, with a per-token permutation costing 7,449,600 bytes if stored as forty six-bit indices. Natural order needs no permutation. These are counts for a possible implementation. The diagnostic scans all weights and computes block energies locally. The dense coarse pass remains.

## Reproduce

Use the private capture and row-major signed int32 coarse products from the pinned node run, with p.i32 containing 72 × 248,320 little-endian entries in token ID order. Compile as in [the readout probe](cox-decision.md#reproduction), substituting `cluster_head.rs`. Run `./cluster_head "$model" p.i32 sketch <capture` and repeat for `id` and `scale`. The JSON combines the per-arm rows and sums. Option `--export` replaces `sketch` to create private `ids.u16` and unshifted `bounds.f32` for the sampler experiment.
