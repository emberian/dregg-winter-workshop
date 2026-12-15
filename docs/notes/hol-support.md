# Sharing free substitutions across HOL environments

The seven [OpenTheory articles](math-hol.md) produce **18,907 requests**
to substitute terms in conclusions and hypotheses. A [standalone Rust
checker](hol-support.rs) resolves all of them using **58,044 rows**,
down from **94,692**. Of the remaining references, **10,260** use a row
built under a different environment. One byte per term or environment
gets within 388 rows of the [exact support census](incremental-math-sharing.md).
The host check costs more time.

## Where the sharing comes from

Assign a typed free variable at arena index i the bit i mod 8. An application
takes the union of its children's bits. An abstraction inherits its body's
bits because bound variables use de Bruijn indices. Constants and bound
variables have no bits. Compute these masks in arena order. Each environment
also gets the union of the bits of its keys.

* If the masks are disjoint, return the source using a reserved reference.
  No row or descent is needed.
* Otherwise the producer keeps every potentially relevant first binding,
  drops identities **after** shadowing, and sorts by key. An empty projection
  can use the same reserved reference. The cache uses the source and this
  exact vector. The destination never enters the key.
* The checker computes its own masks. For a cross-environment edge it
  requires an earlier row with the exact source, then checks first-match
  lookup equality for every mask-selected key occurring in either environment.
  Missing keys map to themselves. An identity reference with overlapping
  masks must pass the same check against the empty environment.

Every free variable of the source sets its bit by structural induction.
A collision adds checks and may inhibit reuse. It cannot hide a disagreement
on a variable that occurs. Thus each variable leaf gets the same replacement,
and the same application and abstraction constructors follow by induction.
The checker verifies these constructors and type handles at each retained
row, and compares every root against its requested destination. This argument
depends on an admitted arena with unique views, well-typed closed replacement
terms, simultaneous free substitution and cut zero. It does not cover type
instantiation, beta substitution or an unverified arena.

## Measurements

The harness first checks the original DAG relative to its imports. It obtains
requests from SUBST steps and nonempty free MAPSUB rows, reading a mapped
hypothesis's destination from the associated membership obligation. Both
alternative producer and checker take only the arena, environments and
requests as inputs to the substitution problem. The producer descends
through the proposed outputs to obtain child claims. The checker receives
the produced rows and root references, with no access to the original memo
table or the producer's cache.

| Seven articles, 221 exports | Rows | Table and root bytes | Build ms | Check ms | Binding comparisons |
|---|---:|---:|---:|---:|---:|
| Exact environment handle | 94,692 | 1,969,468 | 8.501 | 0.499 | 24,042 |
| Eight bits, disjoint skip only | 66,736 | 1,410,348 | 6.948 | 0.716 | 23,645 |
| One bit, projected keys | 68,091 | 1,437,448 | 12.319 | 0.704 | 24,981 |
| Eight bits, projected keys | 58,044 | 1,236,508 | 11.675 | 0.851 | 81,542 |

All variants use five 32-bit words per row and one 32-bit reference per
request, including repeats. In the last run the checker resolved 75,878
same-environment references, 25,838 identity references and 10,260
cross-environment references. It visited 42,253 candidate keys in agreement
tests. Binding comparisons count individual key comparisons in linear
lookups, including leaf substitutions. Agreement can be quadratic in
environment size. Rebuilding summaries takes 111,674 arena and 9,098
environment bytes. Charging both against the 732,960 bytes of row savings
leaves **612,188 bytes**. This compares live entries, excluding allocator
slack, common inputs and producer hash maps. It is not a peak memory measure.

If an isolated substitution table were padded to a power of two, the
eight-bit projection would fit 65,536 slots. Disjoint skips alone still
require 131,072. On the prime article alone (13 exports, 2,260 requests)
the respective row counts were 8,156, 9,140 and 12,693 for projection,
disjoint skips and exact handles. The 8,192-slot threshold there is close.

These are single builds and nine-check medians on arm64 macOS, including
summary computation and excluding article translation, request extraction
and the reference DAG check. All timings use the specialized row format.
The current HOL kernel and SemVM still use the original table. A private
implementation would need to enforce the summaries, lookup agreement,
references and consumer bindings inside the proof, then price their gates
and padding. These figures give no cryptographic speedup or receipt size
claim. Keep masks and access patterns private on nonpublic inputs.

## Reproduce

Use the local well-formed articles from OpenTheory revision
`7a51b621eacd1bfa75600dac3827f1a1f6a89978`. The [launcher](hol-support.py)
reuses the existing article reader and builds only a temporary rustc probe.

```sh
export DSIG_THREADS=2
python3 -B docs/notes/hol-support.py
python3 -B docs/notes/hol-support.py ~/dev/opentheory/data/theories/natural-prime-thm/natural-prime-thm.art
```

Both runs test a forced bit collision, duplicate keys, identity shadowing,
and a forged cross-environment reference whose proposed destination agrees
with the wrong row. They reject a bad output, an unjustified identity,
a self-reference and an omitted root on the replayed fixtures.
