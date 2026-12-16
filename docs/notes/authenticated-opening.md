# The complete ThreeStage opening in one Sheetpan proof

16 December 2026 · [Previous terminal](folded-successor.md) · [Queue](proof-queue.md) · [Cold replay](../../scripts/check-folded-join)

[SFQ1 now compiles the ThreeStage prefix and opening together](projected-successor.md).
The measurements below describe the earlier control.

A prover with a two-key SFR2 payment receipt produced a **364,168-byte
SFC1**. A fresh receiver with its own registered graph, endpoint request
and keys accepted those bytes. It had no original receipt, coordinate
list, sibling archive or issuer verdict. An issuer given a changed
opening sibling still produced a complete 363,016-byte packet. A separate
receiver rejected that packet at the inner equation.

## Which communication went away?

| Part | ThreeStage SFR2 | SFC1 |
|---|---:|---:|
| Framing, intermediate states and three reductions | 84,264 | 84,264 |
| Last length word and Slab opening including commitment | 296,104 | 0 |
| Outer commitment root | included above | 48 |
| Recursive opening proof | 0 | 279,856 |
| **Full receipt** | **380,368** | **364,168** |

The graph outputs and original reduction bytes match. The outer tag identifies
the route. The new [opening proof](../../dsig-v2/crates/dsig-sheetpan/src/transition/wrap/authenticated.rs)
takes 181 words from the prefix, consisting of 25 aligned duplex words,
six words of commitment and 150 words for the 29-coordinate point and
value. Only the root crosses the wire separately. The receiver reconstructs
the other 175 words. The old isolated SFT1 component exposed another
674 words for inner roots, fold challenges, ordered draws and symbols.
All 674 are internal links here. SFT1 was a component experiment, so
those words are **not** another saving on the SFR2 packet.

The [SFC1 reader](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix.rs)
checks the original Keccak, SelfShout and unified reductions **natively**.
It derives exactly one unbatched claim and verifies SFA1 for that claim.
This is a complete comparison receipt, still short of a self-consuming
verifier. Ordinary SFR2 and the [Lair registration](folded-successor.md)
retain their own acceptance rules. The experiment is transparent with
explicit Classical128 targets. No joint hiding of related views, roots,
queries and statements or arbitrary-depth composition bound is claimed.

## Construction

* Registration uses the receiver's ThreeStage profile and an empty
  assignment. No sample determines a wire or lookup address in the key.
  The [transcript](../../dsig-v2/crates/dsig-sheetpan/src/transition/wrap/transcript.rs)
  draws 87 words, with multiplicity. Their low 21 bits select base
  leaves. Shifts by four and eight give the next indices. The same low
  nibbles select the two symbols that the previous folds must equal.
* [Path expansion](../../dsig-v2/crates/dsig-sheetpan/src/transition/wrap/pathdata.rs)
  sorts indices once. Shifting preserves their order. It restores
  omitted symbols, expands merged siblings and fills every draw lane.
  The circuit checks all directed paths. Sorting is a witness-generation
  choice. The circuit requires no supplied whole canopy or trusted cache.
* 223 transcript permutations, 1,218 [leaf permutations](../../dsig-v2/crates/dsig-sheetpan/src/transition/wrap/leaves.rs)
  and 4,437 [path permutations](../../dsig-v2/crates/dsig-sheetpan/src/transition/wrap/branch.rs)
  share one 8,192-instance table. The first 256 rows are reserved for
  the transcript. The three path heights are 21, 17 and 13. Every
  child direction, address, level and six-word root is constrained.
* The [fold circuit](../../dsig-v2/crates/dsig-sheetpan/src/transition/wrap/fold_arith.rs)
  and leaf sponges consume the same input slots. The base has 64
  packed words, and the two extension fibers each have 16 five-limb
  symbols. Keeping a separate copy pushed the table to 27 variables
  and cost 344,208 proof bytes. Direct reads fit 26 variables and cost
  279,856 bytes. The 26-variable **output** uses the shipped [5,3,3]
  schedule. The **input** remains [6,4,4].
* [Coordinates](../../dsig-v2/crates/dsig-sheetpan/src/transition/wrap/twiddle.rs)
  derive from the same raw draw through the affine subspace recurrence.
  Sixteen shared challenge products enter 123 arithmetic row templates.
  [Selectors](../../dsig-v2/crates/dsig-sheetpan/src/transition/wrap/selector.rs)
  connect successive fibers. The final fold links directly to the
  existing five-limb lookup in the FFT codeword.

In one local run SFA1 took 4.49 s to issue and 15.5 ms to verify.
A separate process took 5.19 s to convert the complete SFR2 receipt.
Registration and decision took 91 and 143 ms for SFR2 and 127 and
180 ms for SFC1. Setup of application keys is excluded. These are
individual observations under varying load. The smaller packet did
not improve total decision time in that comparison.

## Weight calculation for the remaining prefix

On this registered SFR2 graph 3,453 singleton ranges cover 822,711
word pairs. 164,372 aligned five-limb copies cover all but 851 pairs.
The [reader](../../dsig-v2/crates/dsig-sheetpan/src/unified.rs) contracts
the low three point coordinates against the five live limbs once per
position in a copy list. The [Lean theorem](../../panzk/lean/PanZk/Zkvm/FoldedWeight.lean)
`slot_query` proves equality with the literal sum even for repeated
or overlapping slots. Irregular ranges retain the literal path.
[Measuring this part only](../../dsig-v2/crates/dsig-sheetpan/src/transition/wrap/weight_cost.rs)
gave 35.3 ms literal and 7.5 ms factored. The next circuit still has
to establish this weight from receiver-approved wiring.

## Reproduce

Use the original two-seal SDW1 run from [the folded join instructions](folded-join.md#run).
The runner accepts `--reuse` with a prior ThreeStage artifact directory.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
cargo build --locked --offline -j2 --profile test -p panzk-zkvm --example recursive_dag
export DWW_SFX_DIR="$(mktemp -d)"
scripts/check-folded-join target/debug/examples/recursive_dag "$RUN" \
  --three-stage --replace-opening --negative --fixtures "$DWW_SFX_DIR"
cargo test --locked --offline -j2 -p dsig-sheetpan --lib -- \
  wrap::authenticated:: wrap::branch:: wrap::leaves:: wrap::pathdata:: \
  wrap::twiddle:: wrap::selector:: wrap::fold_arith:: fixed_slot_queries \
  --include-ignored --test-threads=1
(cd panzk/lean && lake env lean -j2 PanZk/Zkvm/FoldedWeight.lean)
```

The measured runs linked current sources against warm local dependencies
with scoped rustc builds at opt-level 1. The differential fixture comes
from a native reference run. The conversion path itself never calls
the old opening decision. Mutating a sibling in each of the three trees,
swapping siblings and changing a base value all produced full SFA1 proofs
that failed at InnerFinal. Clearing the opening instead failed during
assignment construction. Only the former five count as verifier refusals.

The final shared build passed 46 scoped tests. The complete valid and
altered-sibling packets each reproduced byte for byte in a second run.
The independent 12-payment segmented journal still published exactly once
and rejected the disconnected segment at its actual tip.
