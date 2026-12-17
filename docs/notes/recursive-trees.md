# Repeated projected receipts and ordered payment trees

16 December 2026 · [Single projection](projected-successor.md) · [Queue](proof-queue.md)

Later work closes two different parts of this frontier. The
[fixed cycle](fixed-cycle.md) reuses one key through 13 changing payment
successors on an SFQ1 ancestor. The [tree wrap](forest-wrap.md) proves
the full SFT2 arithmetic for two or three leaves in a new Slab body,
while still carrying its PCS opening and growing public query interface.
The measurements below describe the earlier layered and terminal-tree
experiments.

A fresh prover can now consume the [SFQ1](projected-successor.md) receipt
itself. Two operations use that circuit. A layer wraps one earlier proof.
A tree combines independently issued intervals into one terminal receipt.
Neither prover asks a native verifier to accept its inputs first.

The receiver still evaluates registered public matrices at proof-bound
coordinates. Those coordinates accumulate. Each depth has its own
registration. These facts prevent a depth-independent size or work claim.
The tree parent is terminal. It is not itself an input to the unary wrapper.

[The registered link experiment](matrix-accumulator.md) now folds
the static copy and XOR checks in these same receipts. The full depth
audit found twelve different matrix IDs.

## Ordered dependencies

The receiver describes a topological list of [nodes](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/forest.rs).
Every node has to be reachable from the last. Each leaf consumes exactly
one registration and proof in occurrence order.

* A leaf pins a two-seal segment, its starting commitment, the two local
  counts, the intermediate commitment, the requested tip and the child's
  projection depth. This is a receiver policy. The child cannot choose
  these fields when it sends the packet.
* `Join(i,j)` requires the first tip to equal the second start and adds
  the counts with overflow checking. A reused execution edge denotes
  another occurrence of that execution. Use `Read` for evidence sharing.
* `Read(i,j)` checks both dependencies and retains the execution of i.
  It does not add the operations of j. A reference to an existing leaf
  consumes no additional receipt. The graph confers no spend rights.

The registered statement includes the ordered graph, leaf claims and
every local layout, key and public vector. The [forest prover](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/forest_co.rs)
places the verifier tables on one extra view axis. It computes one
Keccak argument across all views and a local tuple lookup per live
view. All local reductions precede the mixer. Only the first reduction
carries inner rounds and the table evaluation. One opening decides the
whole table.

For k views we allocate the next power of two. Padding has zero local
weights. Its Keccak rows still have to satisfy the shared argument, so the
prover copies a valid permutation slice into the padding. The
[streamed prover](../../dsig-v2/crates/dsig-sheetpan/src/transition/inner_stream.rs)
projects six low variables before allocating one coefficient per word.
A dense differential checks the entire joint transcript at arities 1–5,
including nonzero data in the padding.

## Independent payment histories

The [runner](../../scripts/check-payment-tree) starts the receiver at
payment 4 with a separately retained checkpoint image and pin. Each
interval covers eight calls to the Lean payment book. Each child is
produced by two independent SSP1 issuers, a join, a fold and a projection.
The parent issuer receives just the projected children. The receiver
gets just the parent, the 68-byte image and the 32-byte pin. Both have
the local policy and independently compute the requested endpoints.

The binary run joined 4→12 with 12→20 and read the first leaf again as
evidence. Two receipts totaling 615,808 bytes became **429,632 bytes**.
The cold receiver rejected reversed order, changed counts, stale anchor,
removal of the shared read, truncation and damage. In a second run the
last four payments started at a different history digest. The prover
still issued a complete 430,784-byte parent. Verification against the
actual detached endpoint failed at the outer equation. No parse failure
or refused issuance counted as this result.

The tree decision uses a pinned journal position but does not publish
a new Anchorcall or advance the portal. The pre-existing SFQ1 and
SFR2 journal policies retain their own acceptance rules.

With a third leaf the receiver reached payment 28. Three live slices
required four physical slices. The first attempt caught an indexing
error in the demo that requested interval 1 again for interval 2. It
failed during assignment generation. The corrected runner starts
interval i at block 1+2i. The detached negative above is the separate
verifier-side refusal.

| Live leaves | Input bytes | Parent bytes | Parent issue | Cold registration | Decision |
|---|---:|---:|---:|---:|---:|
| 2 | 615,808 | 429,632 | 4.79 s | 292 ms | 146 ms |
| 3 | 922,304 | 500,992 | 6.63 s | 435 ms | 231 ms |

These are individual local measurements. Each leaf contributed 358
query coordinates (14,320 bytes) to the parent packet. After the outer
eight-byte tag and these coordinates, the single forest proof contains
one hash argument, a lookup and prefix per live view, one inner reduction
and one opening. Branch cost still scales with live count and padded width.

## Repeated wrapping and its limit

[LayeredVerifier](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/ladder.rs)
registers a chain of keys starting at the ordinary two-key payment graph.
The new [tuple check](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/tuple_lookup.rs)
handles a five-limb symbol under one address. Each subsequent layer
consumes a 27-variable [6,3,3] proof with the five-layer FFT. It hashes
the unaligned Slab header by linking 16-bit shifts of the same pinned
words, so the header need not duplicate the public pin list.

Each issuer received the immediately prior receipt. At every level
the cold receiver got a new receipt and independently selected request.
Registration, the previous depth, endpoint, seams, query bytes, proof
and framing are checked. The diagnostic replay compared all incoming
transcript and opening claim words. Starting from a complete false SFQ1
child, the prover issued 315,856- and 319,328-byte descendants at
depths 2 and 3. Both were refused by the outer equation.

| Depth | Packet bytes | Query coordinates | Public words | Prefix permutations |
|---|---:|---:|---:|---:|
| 1 | 308,624 | 207 | 1,337 | 924 |
| 2 | 313,952 | 358 | 2,102 | 933 |
| 3 | 322,080 | 510 | 2,872 | 1,029 |
| 6 | 338,200 | 967 | 5,187 | 1,319 |
| 9 | 353,824 | 1,426 | 7,512 | 1,609 |
| 12 | 377,016 | 1,887 | 9,847 | 1,900 |

The verifier accepted depth 12 and refused registration at depth 13.
At depth 12, 75,480 bytes are prior and current coordinates. Every
new level carries roughly 150 more coordinates, and every old registered
query must still be evaluated. The input arena accepts 9,600 public
words. This is an implementation ceiling on this route. Enlarging the
arena does not solve the growing query cost. The next step is to reduce
the outstanding public functions to claims about fixed registered
multilinear tables and enforce an accumulator over those claims.

## What Lean establishes

All five modules are imported from [PanZk](../../panzk/lean/PanZk.lean).
The scoped combined import and standard-axiom checks succeeded.

| Module | Result | Boundary |
|---|---|---|
| [TreeSound](../../panzk/lean/PanZk/Zkvm/TreeSound.lean) | Well-founded induction over a finite ordered DAG gives the requested path, a localized commitment clash or a reachable bad event. Shared ancestors count once in the finite union bound. | Requires local extraction and checked links under a common policy. Arbitrary heterogeneous Rust keys require a policy relating those keys to the step relation. |
| [ForestInner](../../panzk/lean/PanZk/Zkvm/ForestInner.lean) | The mixed dot product, selector weight, Keccak coordinate relocation and single terminal equation agree for arbitrary live counts. | With discrepancies fixed before independent fresh coefficients, the chance of cancelling a nonzero vector is at most one over the challenge set size. This is a mixer bound. |
| [ThreeStageFold](../../panzk/lean/PanZk/Zkvm/ThreeStageFold.lean) | The shared affine arithmetic, selected symbols and address shifts refine the native fold chain for both [6,4,4] and [6,3,3]. | Assumes authenticated input symbols and the stated normalized subspace recurrence. |
| [MatrixFold](../../panzk/lean/PanZk/Zkvm/MatrixFold.lean) | Completeness and adaptive soundness for repeated folds of claims about one fixed multilinear table, including compressed quadratic rounds. | With fresh field draws, r binary folds over n variables cost at most r(1+2n)/2^320. Applying this to SFQ1 needs a lowering of its products and public functions to actual registered MLE claims. |
| [FoldedPrivacy](../../panzk/lean/PanZk/Zkvm/FoldedPrivacy.lean) | In the fixed-tape mask model, exact equality of joint histories is equivalent to a common mask shift for every enabled node at every reachable public history. Covers repeated reads, public selection and coordinate postprocessing. | Fresh independent coin blocks per issuance, history dependence through public observations and the specified common maps. A second use of a mask belongs to the same joint observation. |

The privacy example has identical marginal laws for a proof bit and for
an entire 207-coordinate vector. Their joint observation determines a
secret bit. This counterexample is about the model. It rules out inferring
joint hiding from separate marginals. The measured receipts are transparent
Classical128 experiments. Neither joint hiding of these packets nor a
Fiat–Shamir reduction, extraction theorem for the implementation, or full
Rust refinement follows from these lemmas.

## Reproduce

From the workspace root, with the local dependencies available, use

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
cargo build --locked --offline -j2 --profile test -p panzk-zkvm --example folded_journal --example recursive_dag
tools=target/debug/examples
scripts/check-payment-tree "$tools/folded_journal" --negative
# TREE is the artifact directory printed by that command.
scripts/check-payment-tree "$tools/folded_journal" --extend "$TREE" --leaves 3
# JOIN is a check-folded-join --three-stage --project --negative run.
scripts/check-projected-layers "$tools/recursive_dag" "$JOIN" --depth 3 --negative
# LAYERS is the artifact directory printed by the preceding command.
scripts/check-projected-layers "$tools/recursive_dag" "$LAYERS" --from-depth 3 --depth 12
"$tools/recursive_dag" --bridge --three-stage --seals 2 layer-capacity "$JOIN/decision-fold/request" 12
(cd panzk/lean && lake build PanZk.Zkvm.FoldedPrivacy PanZk.Zkvm.TreeSound PanZk.Zkvm.ThreeStageFold PanZk.Zkvm.MatrixFold PanZk.Zkvm.ForestInner)
```

The [tree runner](../../scripts/check-payment-tree) also accepts
`--parents-only` with a previous tree directory and its leaf count.
That mode reproduced the valid two- and three-leaf parents and the
detached binary parent byte for byte. The [depth runner](../../scripts/check-projected-layers)
uses a separate cold process at each level.

The measured runs used offline Cargo test-profile libraries with examples
linked privately at opt-level 1. The scoped Sheetpan suite passed 67 tests.
The Lean check compiled the five modules and their guest-privacy dependency
into a private overlay on the warm library, then imported them together.
The selected theorem dependencies were limited to standard axioms.
