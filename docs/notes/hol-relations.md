# Checking free substitution directly in an admitted HOL arena

The [alternate producer and checker](../../panzk/crates/panzk-zkvm/src/zkhol/relations.rs)
remove 112,902 memo rows from the seven [OpenTheory articles](math-hol.md).
They add 6,685 term handles, one per source hypothesis at a substitution
step. The two producers independently replay the same articles. They agree
on all 66,220 steps' premises, rule tags, auxiliary data, hypotheses and
conclusions, all 111,674 nodes, names, environments, 539 imports, 133 import
reuses and 221 export indices.

This host experiment changes the evidence format. The [ordinary packed
route](hol-kernel-sharing.md) remains available for the existing verified
kernel and SemVM. It uses 238,015 memo rows on these articles. The direct
route has no corresponding Lean theorem or constrained verifier yet.
The ordinary checker rejects the new encoding at its first substitution.

## One judgment, two execution plans

The relevant judgment is that substituting environment E in a typed
source term S gives D. The traditional certificate records one FSUB
row per visited source and environment with pointers to earlier results.
MAPSUB maps hypotheses and points to membership chains in the target
hypothesis list.

The direct plan obtains each conclusion pair from the premise and result
of SUBST. For every source hypothesis, in list order, it consumes one
claimed result handle from a flat stream. It checks the judgment for that
pair, then checks membership in the target list. This permits weakening,
reordering and collapsing duplicates. It rejects missing or extra images.
There is no prover-supplied traversal or count. The two unused obligation
pointers hold reserved invalid values.

The producer constructs terms bottom up and skips hash-consing unchanged
applications and abstractions. The checker takes the opposite direction.
After ordinary arena, table, environment, other memo and binder checks, it
compares the source and destination constructors using a reusable work
stack. It checks application result types, both abstraction types and child
pairs. Constants and bound variables stay fixed. A free leaf uses the first
matching typed variable in E, defaulting to itself. Closed replacements
are simultaneous and never traversed as new sources. Every other inference
uses the existing `step_ok`. SUBST shares its sequent checks and requires
an earlier premise and a present environment.

Each side independently stores one (environment, destination) pair per
arena handle in scratch space. Another environment overwrites the slot.
A checker hit must agree on the exact destination. A pending parent may
fill its slot before descending because admitted source edges strictly
decrease, the stack runs depth first, and any failed obligation aborts
the entire check. No cached result is carried into another check.
The plan trades some repeated visits for eliminating retained proof
trees and per-judgment hash table entries.

## Host measurements

| Quantity | Seven articles | Prime only |
|---|---:|---:|
| Ordinary memo rows | 250,491 | 31,781 |
| Direct memo rows | 137,589 | 16,372 |
| Additional image handles | 6,685 | 784 |
| Saved table bytes | 3,586,124 | 489,952 |
| Scratch cache bytes per side | 893,392 | 121,280 |
| Root judgments | 20,858 | 2,306 |
| Constructor visits | 121,725 | 12,956 |
| Cache hits | 33,011 | 3,538 |
| Membership list reads | 7,085 | 859 |
| Peak stack pairs in checker | 8 | 6 |
| Ordinary / direct build ms | 99.97 / 72.80 | 10.55 / 7.81 |
| Ordinary / direct check ms | 10.07 / 9.54 | 1.45 / 1.37 |

Table bytes count 32 bytes per live memo and four per image, excluding
allocator slack, builder indices and temporary space. These figures do
not measure peak memory or cryptographic costs. The 20,858 judgments
count actual step uses, including repeated MAPSUB requests that the
[earlier census](hol-support.md) counted only once. One local arm64 run
timed ordinary translation first, then direct translation, both including
file reads. Checks are seven-run medians. Treat timing differences as
indicative. Membership scans can be quadratic in hypothesis count.

For private proving, a separate plan would need to bind each consumer,
constructor read, first-match lookup, membership test and any cached answer
inside the proof. Direct host indexing alone gives no authenticated read.
Theory and goal pins remain the caller's responsibility on both paths.

## Replay

Use the local article checkout from [the original experiment](math-hol.md).
The [launcher](../../panzk/crates/panzk-zkvm/examples/hol_relations.py)
uses the in-tree reader twice, changing only the free-substitution call.

```sh
export DSIG_THREADS=2
python3 -B panzk/crates/panzk-zkvm/examples/hol_relations.py
python3 -B panzk/crates/panzk-zkvm/examples/hol_relations.py ~/dev/opentheory/data/theories/natural-prime-thm/natural-prime-thm.art
```

The replay rejects a changed conclusion, self premise, omitted, invalid
and extra images. Unit tests also exercise identity of repeated images,
conflicting cache hits even when both terms are members, allowed
weakening, shadowing, environment changes and substitution under binders.
