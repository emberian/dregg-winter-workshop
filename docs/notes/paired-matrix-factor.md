# Exact OuterLab71 setup decisions by row fragments

A [standalone probe](paired-matrix-factor.rs) on the [deferred Ring71 verifier](outerlab-setup-deferral.md) made the final setup decision **4.5–5.4× faster** in an initial hbox run. After counting the inner verifier as well, verification took about as long as the original direct path. The useful result is a cheaper independent decision when the transcript must run elsewhere. Retain the direct default. There is no change to the receipt or its proof size.

## Where the saving came from

The [current decision](../../dsig-v2/crates/dsig-lattice-pcs/src/verifier/setup.rs) projects each setup matrix by columns, folds, adds new weighted commitments to the prefix and appends new digit blocks to its suffix. At the end it takes a dot product against the decoded final witness z and checks a separate final matrix commitment.

These matrices have very few rows. For example, the initial Everyday80 matrices in the 20-variable bit case have shapes 6 × 1,024, 3 × 1,059 and 3 × 432. One [NTT entry](../../dsig-v2/crates/dsig-lattice-pcs/src/ring71.rs) has 144 CRT slots and occupies 1,152 bytes. A dot product can defer ring reduction until all of its products have been accumulated. Converting every projected column back into a reduced ring element costs time.

**Transpose the fold.** In the forward direction, a fold maps blocks x₀,…,xₖ to Σ cᵢ xᵢ with c₀ = 1. In the reverse direction a covector v becomes the concatenation of the blocks cᵢ v, clipped to the unpadded input length. Each overlaid term contributes to the same prefix. Each appended digit block receives its own slice. This turns the residual into a sum of terms wᵀ M v. Evaluate M v by contiguous rows before multiplying by w. Keep every row in the final commitment check.

**Avoid expanding v.** The explicit pullback uses 4,284,288 bytes of right-hand vectors per Everyday80 job and 4,868,352 per Standard128 job, excluding temporaries. Keep each interval as a contiguous slice of z and one multiplier c. Reverse a fold by copying intervals with shifted endpoints and composing their multipliers. Clip to each matrix boundary. For each row r compute

    Σ over pieces p of cₚ · dot(M[r, rangeₚ], z[sliceₚ])

Now one multiplier applies to the whole reduced dot product. The 20-variable run had 213 such row fragments for Everyday80 and 325 for Standard128 before counting the independent final commitment. The probe still reads the whole setup. It saves normalization work and vector materialization. The [CRT domain](../../dsig-v2/crates/dsig-lattice-pcs/src/ring71.rs) accommodates a sum of products of two reduced inputs. Multiplying three arbitrary evaluations pointwise without the intermediate reduction would require a different argument.

**Keep job pairs intact.** The probe compares every explicit projection contribution against the old column product and checks the complete vector of residual and commitment rows. In the two-job control, separately adding the w's and the v's before multiplication gives a different value. Explicitly adding both cross terms to the paired sum reproduces that incorrect result exactly.

## First timing run

Two pinned logical CPUs on different performance cores of the hbox i9-12900. Each job uses a distinct dense bit opening against the same setup seed, at 2²⁰ entries and three folds. Four proofs per tier are reused across alternatives. Times are milliseconds, rotating execution order over nine measured samples after warmup. These are wall-clock observations on a shared host. Setup generation and producing proofs are excluded.

| Tier | Jobs | Original decision | Explicit pull + separate rows | Explicit pull + shared 128-entry tiles | Row fragments |
| --- | ---: | ---: | ---: | ---: | ---: |
| Everyday80 | 2 | 16.720 | 10.012 | 9.634 | 3.412 |
| Everyday80 | 4 | 34.262 | 23.512 | 23.310 | 6.365 |
| Standard128 | 2 | 23.148 | 12.533 | 11.754 | 5.128 |
| Standard128 | 4 | 48.222 | 29.867 | 29.394 | 10.339 |

The explicit tiled control visits a matrix tile and applies it to each job in turn. It does the same arithmetic separately for each right-hand vector. It offers cache reuse without guaranteeing a single DRAM load. Tiles of 8, 32, 128 and an entire row were tested. Eight was consistently slower than separate traversal. The original decision consumes its local trace. Cloning that trace was excluded. Row fragments were timed with a borrowed trace. The complete measurements below include constructing and dropping the trace.

| Tier | Jobs | Direct verification | Inner + original decision | Inner + row fragments |
| --- | ---: | ---: | ---: | ---: |
| Everyday80 | 1 | 22.777 | 29.658 | 23.050 |
| Everyday80 | 2 | 45.557 | 59.390 | 46.117 |
| Everyday80 | 4 | 90.952 | 118.724 | 92.294 |
| Standard128 | 1 | 44.338 | 54.850 | 44.283 |
| Standard128 | 2 | 87.883 | 108.246 | 87.725 |
| Standard128 | 4 | 179.439 | 220.717 | 178.564 |

This is ordinary native opening verification with decoded proof structs. Each complete measurement processes the jobs sequentially using two workers within each verification. No new batching assumption, recursive guest, simultaneous proof generation or claim about joint hiding enters these measurements.

## Repeat and refusal controls

On the second run the probe exercised 32 separate bit openings over 14, 16, 18 and 20 variables, four per shape per tier. They used one, one, two and three folds respectively. All transcript next squeezes, projected contributions, complete residuals and final commitment rows agreed. For one proof per shape and tier, changing the expected final commitment, the residual or an initial projection weight independently failed the fragment decision. The negative controls exercise the decision state inside the verifier. They do not accept externally supplied decision state.

| Tier | Jobs | Original decision | Fragments | Complete direct | Complete split | Complete with fragments |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Everyday80 | 2 | 16.536 | 3.304 | 43.428 | 58.373 | 45.278 |
| Everyday80 | 4 | 34.500 | 6.426 | 87.359 | 120.698 | 92.939 |
| Standard128 | 2 | 23.214 | 5.044 | 85.180 | 107.317 | 87.834 |
| Standard128 | 4 | 46.461 | 10.159 | 170.114 | 214.525 | 174.766 |

With smaller shapes exercised first, the complete fragment path was 2.7–6.4% slower than direct verification across the two- and four-job rows. The improvement over the previous split persisted. A worthwhile next comparison would give a verifier a genuine reason to separate the decisions, for example deferring setup access until after the worker's checked transcript arrives. Include the cost of retaining the proof, authenticating the setup and recovering the pending claim. The local experiment only establishes a lower computation cost for that particular second phase.

## Reproduce

Use the checkout containing `68a79005` and an existing matching std-enabled dsig-field rlib. The hbox run used `libdsig_field-13904f3ad0da3a12.rlib`. The extra module needs internal transcript access, so include it only in a private disposable copy. Keep CPU affinity appropriate to the machine. The final probe also checks smaller shapes and negative controls before benchmarking the 20-variable openings.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
tmp=$(mktemp -d)
cp -R dsig-v2/crates/dsig-lattice-pcs/src "$tmp/"
cp docs/notes/paired-matrix-factor.rs "$tmp/probe.rs"
echo 'include!("../../probe.rs");' >> "$tmp/src/verifier/setup.rs"
echo 'fn main() { verifier::setup::run_probe(); }' >> "$tmp/src/lib.rs"
rustc +1.99.1 --edition=2024 -C codegen-units=1 -C opt-level=3 \
  --cfg 'feature="std"' --cfg 'feature="alloc"' \
  -L "dependency=$(dirname "$FIELD")" --extern "dsig_field=$FIELD" \
  "$tmp/src/lib.rs" -o "$tmp/run"
taskset -c 2,4 "$tmp/run"
```
