# When is a prefix opening worth generating late?

**For a service using Prefix BinPCS, try late weights on sparse, low-claim
jobs. Keep dense generation available.** With 64 rows of 65,536 words, one
live row and two claims, this prototype cut a full transparent opening from
249.2 to 95.1 ms and peak process memory from 308 to 114 MiB. Commitment still
took about 69 ms and verification 2.7 ms. At half occupancy the timing result
depends on row width. The verifier, proof size and buyer's acceptance contract
stay the same.

This is a synthetic workload through the actual CPU opening and verification
code in [pcs_prefix.rs](../../dsig-v2/crates/dsig-binfield/src/pcs_prefix.rs).
The [paid Bonsai engine](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs)
uses Akita for projection proofs. These numbers do **not** predict a change
to its tokens per second, auction price or settlement cost. No dispatch or
production code changed. A service could use the public plan to estimate
worker memory and latency, keeping payment conditional on the same client
verification. Never use secret witness sparsity for dispatch.

## What changed in the probe

The dense path builds every weight row even though polynomial rows are
already sparse. As in [the algebra probe](prefix-weight-factor.md), the
weight of an empty polynomial can still affect a live pair's quadratic
coefficient. Use the planned live leaves, including masks. Generate both
weights of every live pair at depth zero. At subsequent levels fold only
live parents, then restore any missing sibling when it first meets a live
subtree. This leaves every required weight available before the round's
sumcheck. A one-row prefix needs two initial weights and five restorations.
Eight contiguous rows need eight initial weights and three restorations.

For each claim use the original bit-linear map T₀ = φ. After challenge rₖ,
advance the map by Tₖ₊₁(u) = (1 + rₖ) Tₖ(u) + Tₖ(zₖ u), with zₖ the
corresponding row coordinate. This follows by expanding the two child
equality factors and applying additivity. Store its images on 320 basis
elements and use the native lookup table. This handles zero challenges
without division. Apply the prior row challenges to sparse word coefficients
separately. The challenge multipliers cannot in general move through φ.
The cost of advancing a map per claim explains why skipping a few rows
may save memory without much wall time.

## Pinned hbox measurements

Each cell lists dense then late. Times in ms. Stage 0 starts at weight
construction and includes the row folds. It is part of the full opening.
Peak is process VmHWM in MiB across commitment, claim construction, opening
and verification. The two variants ran in separate processes. The padded
input is 4 MiB at m=13 and 32 MiB at m=16. K counts bit evaluation claims.
Transparent cases also include a word claim with duplicate addresses and
terms in the last row. Hiding cases include real pads and 16 uniform rows
spread among the data, with no word claim. All fixture randomness is
deterministic for comparison and unsuitable for private service inputs.

| m | layout | data + uniform | K | stage 0 | opening | peak MiB | verify |
|---|---|---:|---:|---:|---:|---:|---:|
| 13 | transparent | 1 | 2 | 22.00 / 5.72 | 27.78 / 11.86 | 41 / 18 | 2.15 / 2.16 |
| 13 | transparent | 8 | 2 | 25.06 / 7.58 | 31.63 / 13.99 | 47 / 22 | 2.13 / 2.09 |
| 13 | transparent | 64 | 2 | 24.20 / 24.02 | 35.83 / 35.70 | 100 / 100 | 2.22 / 2.23 |
| 13 | transparent | 8 | 32 | 76.64 / 49.84 | 95.25 / 68.71 | 46 / 24 | 6.55 / 6.49 |
| 13 | hiding | 1 + 16 | 2 | 22.29 / 12.63 | 80.73 / 71.80 | 57 / 44 | 2.12 / 2.13 |
| 13 | hiding | 20 + 16 | 2 | 24.70 / 22.37 | 86.58 / 84.27 | 75 / 67 | 2.26 / 2.17 |
| 13 | hiding | 48 + 16 | 2 | 24.26 / 24.57 | 86.40 / 86.78 | 100 / 100 | 2.28 / 2.31 |
| 13 | hiding | 1 + 16 | 8 | 33.95 / 34.34 | 1844 / 2072 | 165 / 163 | 3.14 / 3.41 |
| 16 | transparent | 1 | 2 | 207.16 / 49.17 | 249.20 / 95.08 | 308 / 114 | 2.69 / 2.66 |
| 16 | transparent | 36 | 2 | 276.97 / 243.02 | 349.76 / 314.20 | 548 / 459 | 2.80 / 2.75 |
| 16 | hiding | 20 + 16 | 2 | 238.77 / 261.88 | 344.33 / 392.90 | 565 / 505 | 2.62 / 3.10 |

The transparent masks are contiguous from row 0. For hiding, the first two
data sizes give masks `009696006900006b` and `0096960069ffffff`, requiring
four and two restorations. Each measurement is a median of five openings
on the same commitment, or three for K > 2 or m=16. Commitment and fixture
construction run only once and are timed separately. A shared host can
change speed even with fixed affinity. For example the last case also
slowed in verification, which is unchanged.

### Crossover

A separate experiment used five pairs of fresh processes with alternating
order, three openings per process, K=2, transparent. The table gives median
full opening times across the five process medians and the number of pairs
where late won. The 45-row m=13 case initially measured 34.90 / 61.64 ms
under variable host load. Its repeats illustrate the danger of setting a
cutoff from one pair.

| live / 64 | m=10 ms | wins | m=13 ms | wins |
|---:|---:|---:|---:|---:|
| 20 | 5.16 / 4.53 | 5 | 30.39 / 24.23 | 5 |
| 32 | 5.95 / 6.09 | 0 | 33.95 / 32.05 | 4 |
| 36 | 6.15 / 6.48 | 0 | 34.87 / 34.16 | 5 |
| 45 | 6.69 / 6.77 | 2 | 35.62 / 34.66 | 5 |
| 52 | 7.02 / 7.12 | 0 | 35.80 / 35.66 | 4 |

For these two-claim prefixes, **20 or fewer contiguous live rows of 64**
is a conservative initial region to test. Calibrate wider deployments on
public live-pair counts at each level, row width, K and memory budget.
At 36 rows and m=10, using late weights still lowered peak memory from
11.66 to 10.54 MiB while increasing latency. Do not infer a universal
density threshold.

### Hiding has a more expensive limit

With K=8 and m=13 across both 17 and 36 active rows, the unmodified
`general_position_hiding` took 1.54–2.25 s, 96–98% of opening time.
Its `forward_rank` alone took 1.25–1.94 s. Variation in this unchanged
work swamps any stage 0 gain. Rank width is 320K + 10f₀, or 2,620
base-field elements here, versus 700 for K=2. The next memory experiment
should generate unit views one exponent at a time and consume them
immediately in all corresponding nullspace rows. This removes the need
to hold every unit view alongside the entire rank matrix. Compare the
matrix entries and exact rank, including deficient fixtures, before
considering a faster elimination backend. Keep both rank conditions.

## Reproduction

Linux hbox, i9-12900, CPUs 8 and 10, two threads, direct rustc 1.99.1
with opt-level 3 and one codegen unit against a warm dsig_field rlib.
The [builder](market-sparse.py) copies the crate into private scratch,
checks source anchors and injects [the harness](market-sparse.rs) there.
The measured pcs_prefix.rs SHA-256 was
`cb979fa01bc89ce33b12fcdb9fc25b01b8e2b153863e1272aca444d98ddaaf66`.
From a checkout on hbox, using the matching warm rlib, run

```bash
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
export TMPDIR="$(mktemp -d)"
deps="$HOME/lanes/dww-shared-gate/target/debug/deps"
p=$(python3 docs/notes/market-sparse.py --rustc "$HOME/.cargo/bin/rustc" \
  --field "$deps/libdsig_field-13904f3ad0da3a12.rlib") || exit 1
taskset -c 8,10 "$p" check 13 transparent 8 2 1 || exit 1
for mode in dense late; do
  taskset -c 8,10 "$p" "$mode" 13 transparent 8 2 5 || exit 1
done
```

Arguments are mode, log₂ words per row, layout, data rows, claims and
repetitions. All cases use Qrom128, inverse rate 8 and f₀=6. Each check
requires structural proof equality, equal opening coins and equal next
transcript challenges. Both openings also pass the existing verifier and
match its transcript continuation. All 17 cases in the pinned sweep and
12 crossover checks passed. Timed runs verify every proof. Output fields
are space-separated in this order.

```text
mode m layout data_rows active_rows mask_hex K commit_us inputs_us stage0_us opening_us verify_us rss_KiB pre_peak_KiB peak_KiB proof_bytes deferred_rows position_us rank_us
```

The first two memory fields sample current and peak RSS after commitment
and fixture construction. Proof bytes use the native byte_len estimate.
Timing columns are independent medians. Rank time is inside position time,
which is inside opening time.
