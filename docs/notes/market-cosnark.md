# CoZoda opening costs on hbox

Use the trees retained by each committing seat and compute both authenticated partials in row order **from the first opening**. Both paths already pay for authentication and commitment. The new path won all five paired trials at every measured reuse count. There is no setup threshold to justify rebuilding a tree on a live state.

## Three seats, Qrom128, inverse rates 4 × 4

At revision `0c49f4a5`, the table measures one setup plus K distinct sibling extractions and MAC-checked partial evaluations, in milliseconds. Each cell is the median of five per-trial sums, after one warmup. Speedups divide the two medians.

| Matrix per seat | K | Rebuild + scalar | Cached + row-wise | Speedup | New ms/open including setup |
|---|---:|---:|---:|---:|---:|
| 16 × 16 | 1 | 2.201 | 0.687 | 3.20× | 0.687 |
| 16 × 16 | 4 | 6.895 | 0.896 | 7.70× | 0.224 |
| 16 × 16 | 16 | 25.687 | 1.712 | 15.01× | 0.107 |
| 64 × 128 | 1 | 37.620 | 11.698 | 3.22× | 11.698 |
| 64 × 128 | 4 | 119.948 | 17.369 | 6.91× | 4.342 |
| 64 × 128 | 16 | 450.357 | 39.816 | 11.31× | 2.489 |

K is a computational sensitivity study. Production can use the one-opening win immediately. Reusing witness shares, MAC keys or blinding material across independent sessions would require its own protocol justification.

### Where the cost moved

Independent phase medians for K = 1, in microseconds. The setup columns cover authentication of the three matrices and committing all three. Each partial path includes opening and checking every result with the same pairwise network and verifier seat 0. Sibling extraction covers X, Y and Z across all seats.

| Shape | Auth | Commit | Rebuild | Cached | Scalar | Row-wise |
|---|---:|---:|---:|---:|---:|---:|
| 16 × 16 | 48.92 | 570.00 | 1263.31 | 1.02 | 302.17 | 67.26 |
| 64 × 128 | 1351.94 | 8481.94 | 17609.62 | 11.99 | 9895.97 | 1862.14 |

The larger case spends most first-use time in commitment. At sixteen openings the partial evaluations dominate. A useful next experiment is to tile the partial accumulators over seats and columns while keeping row reads contiguous and preserving MAC checks. The smaller shape often samples nearly the whole domain, so deduplication leaves little sibling data to copy.

### Heap tradeoff

A separate instrumented binary measured live requested Rust heap bytes above each phase's starting point. These figures exclude stack, allocator overhead and process RSS. Setup retained 154,248 + 112,171 bytes for the smaller case and 4,915,848 + 2,065,584 bytes for the larger case (authentication + commitment). Commitment's incremental peak was 176,747 and 2,191,016 bytes respectively. First-use setup can include worker initialization. Both paths retain the same setup objects here.

| Shape | K=1 peak rebuild → cached, B | K=1 peak scalar → row-wise, B | K=1 allocation calls across both stages, old → new |
|---|---:|---:|---:|
| 16 × 16 | 66,816 → 1,240 | 4,232 → 22,880 | 27,715 → 433 |
| 64 × 128 | 701,216 → 35,368 | 10,632 → 125,280 | 725,714 → 2,096 |

Row-wise evaluation materializes all output shares, tags and keys together. It consumes more scratch while removing per-cell allocation. Across sixteen larger openings cached siblings peaked at 55,736 bytes, row-wise scratch stayed at 125,280 bytes and both returned to baseline after each batch. Outputs are consumed and dropped. A caller retaining all openings would need to budget their storage separately.

### Scope and reproduction

The scratch probe includes the production implementation and test-only independent reconstruction. Fixed seeds drive dense seat matrices, MAC generation, transcript sampling and extension-field equality weights. Each shape checks equality of all sibling vectors and all opened partials across sixteen queries. The scalar reference evaluates each indexed authenticated entry, scales and accumulates it, then opens the result. The two paths alternate order per trial. Challenge generation, sampled fiber copies, sumcheck, hiding masks, proof serialization, networking and public verification are outside the timers. These numbers describe the isolated stages only.

On hbox (Core i9-12900), run from a copy of the source tree with the warm dependency available. The following writes only to a new scratch directory. The heap build uses separate counters and its timing column should be discarded.

```sh
set -eu
work=$(mktemp -d)
cp -R dsig-v2/crates/dsig-binfield/src "$work/"
cp docs/notes/market-cosnark.rs "$work/"
cd "$work"
echo 'include!("../market-cosnark.rs");' >>src/cosnark_zoda.rs
export DSIG_THREADS=2 RAYON_NUM_THREADS=2 CARGO_MANIFEST_DIR="$PWD"
d="$HOME/lanes/dww-shared-gate/target/release/deps"
for mode in time heap; do
  flag=""
  if [ "$mode" = heap ]; then flag="--cfg count_heap"; fi
  rustc +1.99.1 --edition=2024 --test -Copt-level=3 -Ccodegen-units=2 \
    -Ctarget-cpu=native -Ldependency="$d" \
    --extern dsig_field="$d/libdsig_field-28d0363fb7813fad.rlib" \
    $flag src/lib.rs -o "bench-$mode"
  taskset -c 2,4 "./bench-$mode" --test-threads=1 --nocapture profile_reuse > "$mode.log"
done
```

Each case identifies log2 rows, log2 columns and zero-based repetition. Each cost line gives phase name, elapsed microseconds, retained bytes, additional peak bytes and allocation calls. Sum auth, commit and the two selected phase times at each reuse count within a trial before taking the median of repetitions 1 through 5.
