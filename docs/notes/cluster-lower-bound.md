# A two-query obstruction to static sphere pruning

[Reproduction](../../scripts/epoch27/cluster_obstruction.rs) · [Counts](epoch27-cluster-obstruction.json) · [Lean lemmas](ClusterPacking.lean)

Consider any fixed assignment of head rows to at most 1,024 centers, even one chosen after inspecting our two inputs. Suppose the sole means of discarding a row is a valid Euclidean sphere support bound around its assigned center. For one of two captured 27B inputs, **at least 2,765 rows must get past this screen**. This is a bound on survivors. Each may receive any subsequent test. It does not require the implementation to open them all, nor does it rule out splitting the norm across many subspaces.

## From two inputs to a small ball

Use x and y for two integer 10-bit head inputs, w for one integer row after group scaling. In raw integer units, let U and V be the first integers that strictly beat the two winning scores after the corresponding monotone scale conversions. We compute each by binary search with the implementation's multiplication order and FP32 cast. Ignore rows for which these thresholds are out of range. We allow ties to prune regardless of ID, favoring the screen.

If a center c can exclude the same row on both queries, even with its **own** exact radius r = ‖w−c‖, then

    x·c + ‖x‖r < U,      y·c + ‖y‖r < V.

Indeed if either real support reaches its integer threshold, that threshold is still allowed by the bound. Larger sorted radii cannot improve the test. Adding and using Cauchy gives

    (‖x‖ + ‖y‖ − ‖x+y‖) r < U + V − (x+y)·w.

This step is useful because the right side is independent of c. We lower bound the parenthesis by D = floor(‖x‖) + floor(‖y‖) − ceil(‖x+y‖). Keep only rows for which the right side is strictly below 5D‖w‖/8. This uses an exact squared-integer comparison. For a kept row, excluding it twice forces r < 5‖w‖/8. The result covers centers in raw row units. It also covers centers fitted to the positive column-scaled rows when the same support and threshold test is rescaled consistently. Scaling w and c together preserves the angular condition. Rounding or mixing incompatible units before comparing bounds requires separate analysis.

## Packing

For nonzero w, the preceding ball excludes zero and subtends half-angle less than arcsin(5/8) at the origin. If one center excludes two kept rows on both inputs, their directions must therefore have cosine greater than 1−2(5/8)² = 7/32. Construct a set whose pairs all have cosine below 7/32. Nonpositive inner products qualify immediately. For positive products the check is

    1024 (w·v)² < 49 ‖w‖² ‖v‖².

Every fixed center eliminates at most one selected row on **both** draws. If S rows are selected and there are K centers, the sum of the two survivor counts is at least S−K. The Lean file specifies which norm inequalities are assumed. The executable checks the integer premises on actual head data and the numerical thresholds. The Lean compiler does not verify the checkpoint, VNNI or floating-point implementation.

## Witness and scope

The pair was selected from the 72 recorded draws to favor a low sum of top scores in raw units relative to D. It is an existence witness and gives no population frequency estimate. Zero-based draw 68 from ice and draw 25 from garden gave D = 4,952. We kept 10,258 rows and found 6,554 separated directions by an ascending-ID greedy scan with 26,570,061 pair tests. At K=1,024 the lower bound is ceil((6,554−1,024)/2) = 2,765. A uniform limit of 2,500 survivors on those two draws is impossible under these assumptions.

This argument does not cover query-dependent reassignment to multiple centers, a learned change to W, projections with exact side information, non-spherical or blockwise bounds, or stochastic sampling. In particular, a blockwise index would need valid suffix maxima for **every block** or a fresh proof of the aggregate bounds. Sorting solely by total residual radius need not order a weighted blockwise bound. In any authenticated index, membership of one boundary leaf alone does not prove sorting, coverage, correct centroid computation or consistency with the original weights. Those properties must be pinned or checked independently.

Build as for [phase_map.rs](../../scripts/epoch27/phase_map.rs) using the matching dreggference-node dependencies, `-O -C target-cpu=native -C overflow-checks=yes` on a VNNI host. Run `./cluster_obstruction "$model" < capture` with the pinned model and [fixed readout capture](cox-decision.md). The witness set is reconstructed from the order and thresholds. Only summary counts are saved.
