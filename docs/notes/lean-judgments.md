# Checked conversion sharing in the Lean Slab emitter

The [upgrade emitter](../../panzk/lean/ZkLeanUpgradeEmit.lean) now fits
the reference-floor proof in 4,096 fact slots with seven to spare.
The consumer's declared layout falls by **43.7%**, from 2,662,470 to
1,499,206 64-bit words. These are real `ZkLeanShape.numWords` counts
for the emitted circuits. The upgraded and weak examples shrink their
active work too, but stay in the same padding tier.

| Export | Original facts | Compact transport only | With scaffold elimination | Final capacity | Final words |
|---|---:|---:|---:|---:|---:|
| floor_self | 5,054 | 4,149 | 4,089 | 4,096 | 1,499,206 |
| floor_upgraded | 6,210 | 4,996 | 4,924 | 8,192 | 2,662,540 |
| bad_weak_refined | 6,248 | 5,034 | 4,964 | 8,192 | 2,662,540 |

All three started at 8,192 slots. Counts include public rows, the
actual empty context row and the final goal. Previously the diagnostic
mistook the empty context for an extra padding row.

## Where the rows went

The [producer](../../panzk/lean/PanZk/ZkLean/SlabWitness.lean) used to
emit a conversion and a fresh typing judgment for every argument,
function, sort and let value even when the inferred type was already
exact. Compact mode returns the original typing row for an identity
transport. For a chain of changes to an application it composes the
function conversions and the argument conversions separately. This lets
one congruence cover a whole run. `compactConv_checked` preserves both
endpoints under the same local context using `checkConv`. The original
certificate must pass `checkTy` before any transformation. A broken
chain cannot disappear behind a coincidentally correct final type.

The emitter compares the ordinary layout with the result of
`ProofCompiler.elimScaffolding` followed by compact transport.
Both are flattened against the same independently supplied goal and
sealed interface. It selects the candidate only if the public words
are identical and neither the declared size nor the live fact count
grows. The private proof term may change. With a fixed interface each
layout skips the old public-fact discovery walk. No new rule, selector,
or outside assumption is needed. The compiler's guided scripts and
multi-root handles from [spine reuse](spine-reuse.md) remain a separate
certificate format.

## Replay

Run `DSIG_THREADS=2 scripts/check-spine-cert --compiler` with warm
dependencies. [SpineReuse](../../panzk/lean/tests/SpineReuse.lean)
checks the three exports and replays the selected Slab fact and goal
programs on their actual private rows, including padding. It rejects a
cyclic goal premise and a broken conversion ending at the right goal.
Running `ZkLeanUpgradeEmit.lean` also checks `statementOk`, rejects four
forged upgrades and writes the circuits, programs and witnesses.

The regenerated public words of all three examples, the strong floor
interface and the default example witness matched the checked-in Rust
fixtures byte for byte. The new private upgrade witnesses were generated
in a temporary directory. This change does not replace the Rust fixtures
or benchmark proof generation. A smaller declared circuit for the reference
case changes its shape, which a verifier must account for when selecting
a circuit.
