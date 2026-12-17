# Folding the static wiring queries of payment proofs

16 December 2026 · [Tree receipts](recursive-trees.md) · [Implementation](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/matrix.rs) · [Forelog](proof-log.md#forelog)

**Three sibling payment proofs shared two registered link matrices.**
The new SFM1 reader reduced six full link evaluations to two. Over the
twelve-layer depth run, all twelve matrix IDs were different. The same
fold cannot collapse those twelve obligations. This distinction changes
the priority of registration design.

## What entered the accumulator

The [public projection](projected-successor.md) returns a target correction
and a weight. Isolate the contribution of all static word copies and XOR
triples to the weight. One verified field element now replaces that
specific contribution before applying the low-bit equality and the outer
link scale. Dynamic pins, word and extension rows, lookup, FFT, transcript
and squeeze terms use the original evaluator. No claimed total weight or
target enters the verifier.

The [incidence matrix](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/matrix.rs)
has five axes, low bits first. They select the triple flag, pair position,
lane, rule and absolute word address. Each address of a copy contributes
to both selector planes. A triple contributes only to plane one.
Evaluating at the link mixer gives the copy relation plus the mixer times
the triple relation. An address repeated twice in the same cell cancels in
characteristic two. This also handles aliases and irregular strides.

The ID commits to dimensions, rule counts, absolute bases, strides,
active lengths and every ordered operand. Other equations and public
requests can differ without changing this matrix. For each group the
receiver reconstructs the points from the registered projection slots in
leaf and level order. It binds the tree statement, complete original
packet and group assignments before [Slab's fold](../../dsig-v2/crates/dsig-slab/src/carried_public.rs)
binds matrix ID, kind, points and supplied values and draws the mixer.
The receiver derives the terminal point, checks the last equation and
evaluates the registered matrix at that point. Singletons are decided
directly and carry no additional evidence. Only after all decisions
succeed are the values used to reconstruct the ordinary forest proof
statement. That proof still has to verify.

The [sparse prover](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/sparse_fold.rs)
never allocates a Boolean table of size 2^56. It contracts the already
bound prefix and each remaining request suffix against the registered
support, leaving a dense block of at most 16 variables. The 56-variable
case needs four 14-variable blocks. Adjacent selector pairs share work.
The last block is common to every request. The prover sends only the
constant and quadratic coefficient of each round.

## Complete receipts

A third party with the existing SFT2 packet and the registered payment
plan produced SFM1 without leaf files or an acceptance token. A separate
process received only SFM1, the receiver's prior image and trusted pin.
The original SFT2 bytes are present intact. The direct reader remains
the default and rejects the alternative tag.

| Live leaves | Link decisions | SFT2 bytes | SFM1 bytes | Extra bytes | Issuer time |
|---|---:|---:|---:|---:|---:|
| 2 | 4 → 2 | 429,632 | 438,696 | 9,064 | 0.89 s |
| 3 | 6 → 2 | 500,992 | 510,136 | 9,144 | 0.91 s |

Each receipt adds an eight-byte route tag. Each repeated matrix of n
variables and k occurrences adds k field values, a round count, n
coefficient pairs and one final field value. The two groups here have
56 and 54 variables. Every field element is 40 bytes. There is no saving
in transport, retained coordinates or proof depth.

| Leaves | Added registration | Direct median (range) | Folded median (range) |
|---|---:|---:|---:|
| 2 | 52 ms | 177 ms (152–502) | 161 ms (134–678) |
| 3 | 68 ms | 268 ms (223–565) | 217 ms (183–434) |

These are eight warm decisions per path per tree on the same inputs,
alternating reader order. Registration is separate. Local timings varied
substantially. For two leaves the first folded decision took 204 ms
versus 150 ms direct. Retain the direct reader for one-off checks. The
trade is worth measuring for repeated consumers or more branches.

A 439,848-byte packet made from the complete detached binary parent
failed at the forest outer equation. Both sizes refused changes to the
advised scalar, occurrence order, rounds, final evaluation, original
coordinates, source, framing and graph. The [depth audit](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/ladder.rs)
checked literal sparse evaluation against the strided reader, rebuilt
the full public vector and verified the actual depth-12 receipt. It
covered 54–57 axes and 383,447 to 5,430,844 incidences per layer before
cancellation. Equal dimensions alone never authorize a fold.

[LinkMatrix.lean](../../panzk/lean/PanZk/Zkvm/LinkMatrix.lean) proves
the static expression equals an MLE claim for valid entries, including
the bit-packed index, strided sum, contraction, paired selector and
alias cancellation. [MatrixFold.lean](../../panzk/lean/PanZk/Zkvm/MatrixFold.lean)
gives the adaptive count bound for one fixed table with fresh challenges.
These statements leave layout extraction, Rust refinement, commitment
binding and the Fiat–Shamir reduction separate. SFM1 is transparent.

## Reproduce

Use retained directories from [the tree and depth runners](recursive-trees.md#reproduce).
The local measurements used isolated Rust binaries linked against the
warm workspace dependencies, with two threads. With the workspace built
as in those instructions, run

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
tools=target/debug/examples
scripts/check-matrix-tree "$tools/folded_journal" "$TREE" --negative
scripts/check-matrix-tree "$tools/folded_journal" "$THREE" --leaves 3
"$tools/recursive_dag" --bridge --three-stage --seals 2 audit-links \
  "$DEEP/fold/receiver-12/request" "$DEEP/fold/receiver-12/proof" 12
cargo test --offline --locked -j2 -p dsig-sheetpan --lib -- \
  sparse_fold:: link_matrix_identity singleton_and_mixed --test-threads=1
(cd panzk/lean && lake env lean -j2 PanZk/Zkvm/LinkMatrix.lean)
```

## The next experiment

First identify the exact layer-dependent portions of the compact key.
The packed child header, constant digest absorbs and growing pin copies
all matter. Moving a digest to advice requires an independently anchored
public value and constraints tying every copy to it. Measure how often
the resulting matrices agree on real keys. Keep the changing terms in
a separately checked obligation.

A second route is [public-polynomial line folding](incremental-fold-research.md).
This needs an evaluator that accepts independent coordinates for the
challenge powers. Recomputing powers after interpolation changes the
polynomial. Bound its degree, constrain the power ladder on each fresh
query, and charge the dynamic pin dot product, quotient verification,
statement growth and final decision. Compare against direct evaluation
and SFM1 at identical history and policy.
