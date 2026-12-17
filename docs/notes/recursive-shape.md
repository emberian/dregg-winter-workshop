# Does the opening verifier fit its own proof?

A standalone [bank-aware opening verifier](fp-pcs.md) consumes a Qrom148
opening at 30 bit variables and can produce another opening at 30, with
12,660 mask slots. This result uses a fixed public envelope in test builds.
It concerns the PCS suffix alone. The complete parent still needs an
authenticated bank query, child prefix checks and state continuity.

Use [the profiler](../../panzk/crates/panzk-zkvm/examples/profile_recursive_shape.rs) to price an
execution from the compiled book and the counts of a count-only log. It reconstructs
the actual SemVM tiled layout, walks the native verifier's coprocessor
schedule for every mask count, then asks the slab to place the pieces in
a uniform plan. No proof or witness data goes into the profiler.
Here q30 means 30 bit variables. It is distinct from the number of
opening queries, which is 186 at this size.

## The growth map

| Child verifier execution | Tiled data words | Next bit variables | Next mask slots |
|---|---:|---:|---:|
| Standalone q20 opening | 1,978,417 | 28 | 8,730 |
| Standalone q25 opening | 8,352,250 | 30 | 10,087 |
| Standalone q30 opening, one observed trace | 16,021,475 | 31 | 12,649 |
| Standalone q30, fixed envelope and cuts below | 12,476,394 | 30 | 12,660 |
| Composed q20 leaf and parent book, bootstrap | 2,337,320 | 28 | 15,677 |
| Same composed book, second step | 5,880,146 | 29 | 17,226 |

The first three rows use ordinary tiling. The q25 execution in the
second row committed 29 variables before reservation. Of the 8,388,608
words at q29, 2,097,152 go to uniform rows and 12,288 to pads.
The bank would take 50,425 words plus seven alignment words.
That leaves a shortfall of 2,123,514 words. The actual proof used q30
and the next verifier saw the predicted 10,087 logical slots.

At q30 the observed 10,087 calls to the bank region rounded up to 16,384
lanes. Each cost 544 words plus 53 Arena pointer words, for a total
9,781,248 words. A public cap of 10,240 would fit this one input.
Its own output needs over 12,600 slots. A capacity decision has to price
the successor too.

The second composed step alone uses 3,448,832 words in the transcript
duplex region, plus 212,992 pointers there. Its 17,226 slots would
require 32,768 ordinary bank lanes at the next opening. Even the
experimental sharing of all pointer host batches only saves 1,614
slots at that shape, yielding 15,612 at the original bit width.
The profiler prices this with the same hidden-shape formulas as
PointerLinkCo. It assumes no savings from sharing across unrelated
families. Soundness and joint hiding for shared rounds remain open.

## A fixed q30 envelope

[The trial](../../panzk/crates/panzk-zkvm/src/fp_shape_trial.rs) applies
only to the standalone merged one-claim q30 book, with folds 6, 3, 3, 2.
The eager upper envelope covers all four merged climbs. For height h,
the number of distinct parents is bounded by the sum of min(186, 2^d)
for d from 0 through h−1. A parent corresponds to one climb lane.

| Stage | Height | Maximum climb lanes | Rounded lanes |
|---|---:|---:|---:|
| 0 | 21 | 2,673 | 4,096 |
| 1 | 18 | 2,115 | 4,096 |
| 2 | 15 | 1,557 | 2,048 |
| 3 | 13 | 1,185 | 2,048 |

Stage 1 commonly takes fewer than 2,048 lanes, but pricing only those
samples misses its next doubling. With m distinct leaves and p distinct
parents, the merged queue has m+p entries and exactly p+1−m siblings.
The eight-word queue entry is larger than the six-word sibling, so the
combined upper bound increases with m. For later stages each new fiber
reuses at least one symbol from the preceding folds.

| Honest Arena constructor | Word bound |
|---|---:|
| Bound transcript, header and initial claim | 7,708 |
| Stages 0–3, including merged queues | 50,820 + 37,986 + 30,174 + 21,246 |
| Final codeword and field advice | 99,162 |
| Bank header, equality subtables and 12,800 coefficients | 68,620 |
| Guard, digest allocation and alignment | 70 |
| Total | 315,786 |

The physical Arena keeps its 20 address bits and commits a zero suffix
after 327,680 words. The bank region and its Arena pointers use
`Axis::repeat` after 12,800 live rows, with one canonical disabled row.
The full native table is still allocated and evaluated. Before committing,
`ReservedLayout::fill_committed_table` checks zero padding and the equal
suffix on every part. The layout transfer multiplies each repeated part
by one XOR the prefix weight on the logical lane coordinates. Its
committed-coordinate factors stay multilinear, preserving degree two
in the ClaimBatch sumcheck.

The envelope fixes the lane counts independently of sample locations.
It does not hide the public statement, fuel or proof length. The test
checks both actual activation bounds and a matching verifier shape. The
Arena bound accounts for the honest constructor and is not a theorem
about parsing arbitrary proof bytes.

| Fixed envelope candidate | Live words | Margin in q30 after bank and alignment |
|---|---:|---:|
| Ordinary static cuts | 16,463,843 | −3,956,707 |
| Exact static field extents alone | 15,114,195 | −2,607,059 |
| Public bank and Arena ceilings alone | 13,603,896 | −1,096,760 |
| Exact extents and both ceilings | 12,476,394 | +30,742 |

Q30 has 16,777,216 raw words, 4,194,304 uniform words and 12,288
pad words. The fixed envelope uses 12,600 coprocessor slots plus
60 batch slots. Their 63,300 words take another 188 alignment words.
Only 140 logical slots remain under the ceiling. The number of placed
pieces rises from 234 at the ordinary q31 width to 504 for this q30
trial. The logical table still has 33,554,432 words.

## Three proofs and a fourth execution

With the fixed envelope selected for each q30 opening, the test proved
and decoded three successive verifier executions. It checked each proof
with the native verifier, rejected a changed expected root, and ran the
next verifier on its actual opening. The fourth execution tested the
shape that would be used for the following proof. Two workers, a warm
isolated test binary and the previously produced counter bootstrap
gave 119.32 seconds overall and 6,581,764,096 bytes peak resident size.

| Opening consumed | Input masks | Next width | Output masks | SemVM proof | Prove | Verify |
|---|---:|---:|---:|---:|---:|---:|
| q25 | 7,964 | q30 | 10,087 | 972,744 B | 19.91 s | 49.58 ms |
| q30 | 10,087 | q30 | 12,660 | 1,072,808 B | 26.47 s | 55.74 ms |
| q30 | 12,660 | q30 | 12,660 | 1,074,280 B | 28.37 s | 58.38 ms |
| q30 | 12,660 | q30 | 12,660 | execution only | | |

This fixes the width and output slot count for this standalone opening
component. The enclosing verifier must still prove the child prefix and
derive the bank it hands over. The fixed envelope neither prices these
additional regions nor proves a joint hiding theorem. The shared-batch
comparison above was disabled throughout the proof run.

## Reproduction

Use the workshop's shared build locks. The trial needs the native
emitter (`lake build panzk-fp-pcs-emit` in `panzk/lean`) and the
[opening harness](../../panzk/crates/panzk-zkvm/src/fp_pcs.rs).
The default planner is unchanged. The fixed public ceilings apply only
in a test build with the explicit caps flag.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
D=$(mktemp -d /tmp/fp-shape.XXXXXXXX)
(cd panzk/lean && lake build panzk-fp-pcs-emit)
panzk/lean/.lake/build/bin/panzk-fp-pcs-emit "$D" 25 187
panzk/lean/.lake/build/bin/panzk-fp-pcs-emit "$D" 30 186
P=target/debug/examples/profile_recursive_shape
"$P" "$D/q30.sembook" - envelope - - -

run_shape_step() {
  cargo test --offline --locked -j2 -p panzk-zkvm --lib -- append_in_new_process --ignored --nocapture --test-threads=1
}
DREGG_APPEND_PATH="$D/root" DREGG_APPEND_STEP=1 run_shape_step
mv "$D/root.next" "$D/root"
DWW_FP_PCS_DIR="$D" DWW_FP_PCS_BITS=25 DWW_FP_PCS_PROVE=1 \
  DWW_FP_PCS_NEST=3 DWW_FP_PCS_CAPS=1 DREGG_APPEND_PATH="$D/root" \
  DREGG_APPEND_STEP=2 run_shape_step >"$D/chain.log" 2>&1
# From the child PCS shape [_, 25, ..] line and the following "bank-aware child PCS Ok,
# arena=A lanes=[C]", "opening verifier post-execution words=W" and "live committed
# words=L" lines of chain.log (W replaces A when present; C without spaces):
"$P" "$D/q25.sembook" "$W" "$C" "$L" - -
```

The envelope form prices the forced upper shape. For ordinary uncapped logs
the profiler uses actual activation counts and their natural rounded classes.
For example, repeat step two with a fresh output path, the same bootstrap
and `DWW_FP_PCS_NEST=1`, without the caps flag. The last pass executes
without proving. Compare using the ordinary log and the emitted books:

```sh
"$P" "$D/q30.sembook" "$W" "$C" "$L" 12800 327680
```

with W, C and L read from the q30 lines of the ordinary log as above. Composed
verifier logs ("COMPOSED status=Ok," or "inline PCS") use
`fixed_point_semvm_verifier.sembook` or `fp_with_leaf.sembook` and `-` for L.
