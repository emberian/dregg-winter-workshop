# Compact HOL evidence under the existing checker

[Builder::finish_compact](../../panzk/crates/panzk-zkvm/src/zkhol/sharing.rs)
now removes **33,301 of 250,491 memo rows** (13.3%) across seven public
[OpenTheory articles](math-hol.md). Compared with free substitution
sharing alone it removes another 20,825 rows (8.75%), or 666,400 bytes
at 32 bytes per live memo. This measures logical table contents. The
producer still builds the original evidence before compacting it.

| Whole witness | CLOSE | TYINST | TMINST | Type MAPSUB | All memos |
|---|---:|---:|---:|---:|---:|
| Seven articles, free-only | 48,571 | 467 | 1,497 | 67 | 238,015 |
| Seven articles, compact | 27,823 | 428 | 1,464 | 62 | 217,190 |
| Prime alone, free-only | 5,337 | 70 | 325 | 12 | 30,186 |
| Prime alone, compact | 3,168 | 62 | 317 | 10 | 27,999 |

The large difference comes from separating term construction from
inference. OpenTheory `absTerm` requests a closed term. Its construction
can produce a CLOSE derivation that no subsequent inference needs.
`absThm` requires a checked CLOSE on each side of its equation. Start at
these two obligations of **every** abstraction step, then walk CLOSE
dependencies once in reverse order through applications and binders.
The resulting union keeps shared children even if the parser happened to
build them earlier. Leave binder coverage and every other memo kind in
place. Rewrite surviving pointers as rows move.

The second improvement reuses free substitution's support test for type
environments. Compare first matches on type variables by their interned
arena handles, including misses. Convert keys back to string IDs before
emitting the environment table. Keep term and type maps separate. Rewrite
TYINST, TMINST, type MAPSUB, and INST together. All seven articles now
need 40 type environments containing 46 bindings, down from 45 and 55.
Invalid shadowed entries still prevent compaction.

The [article reader](../../panzk/crates/panzk-zkvm/examples/hol_library.rs)
uses this pass for the combined library and for final rebuilt proofs.
[Public environment observations](observation-replay.md) keep the
free-only pass because their request indices refer to a particular
immutable image.

Compaction changed 84 of 221 separately rebuilt exports. Total memo rows
fell from 3,582,839 to 3,581,519. For Prime, four of 13 changed and the
total fell from 83,748 to 83,691. The export slicer already reconstructs
only required proof dependencies, so most parser-only evidence is
absent there. Ordinary to free-only packing crossed a power-of-two
memo boundary on 15 of 221 exports. The additional pass crossed none.
That distinguishes space saved in a combined library from capacity freed
in an individual proof class.

## Free-only control

[Builder::finish_shared](../../panzk/crates/panzk-zkvm/src/zkhol/sharing.rs)
removed **12,476 of 250,491 memo rows** (5.0%) from the seven
[OpenTheory articles](math-hol.md). The original HOL checker and
`CheckedDag::append_pair` accepted both outputs relative to the same imports.
Every one of the 66,220 steps kept its rule, premises and sequent. All 221
export indices, 111,674 arena nodes, name tables, type environments and
539 imports agreed exactly.

| Workload | Free environments | Free bindings | FSUB | Free MAPSUB | All memos |
|---|---:|---:|---:|---:|---:|
| Seven articles, ordinary | 9,098 | 16,096 | 94,692 | 14,830 | 250,491 |
| Seven articles, packed | 3,129 | 15,707 | 85,669 | 11,377 | 238,015 |
| Prime alone, ordinary | 1,267 | 2,304 | 12,693 | 2,146 | 31,781 |
| Prime alone, packed | 489 | 2,247 | 11,501 | 1,743 | 30,186 |

Rebuilding each export from its own premises reduced the total across 221
separate certificates from 3,783,773 to 3,582,839 memos. The 13 prime
slices went from 88,259 to 83,748. When slicing, the producer
retains the ordinary source and packs only the final rebuilt DAGs.
Otherwise the slicer could copy irrelevant terms
from a different proof via a merged environment. Builder callers that rely
on stable memo numbers or the original binding lists should retain `finish`.

## What the checker allows

The [standalone experiment](hol-support.md) skipped unchanged subtrees
and changed environments at child edges. Here the kernel requires the
same environment ID on all edges of each substitution. In the seven
articles no substitution was identity on the entire premise. Projecting
each request onto its whole premise in a census saved just 108 FSUB rows.

Instead, combine **whole environments** whose actual lookup requirements
agree. For example, substitutions of x by y and y by z can share one map
when the first premise reads only x and the second reads only y. Free
substitution is simultaneous. Looking up x still produces y. If the first
premise also reads y in a hypothesis and leaves it alone, the merge fails.

1. Scan the builder's FSUB rows for each environment. The builder visits
   every free leaf, including under binders and through MAPSUB. Recover
   first-match lookup from the original lists. Typed variables have unique
   arena handles. Keep missing and identity lookups as explicit requirements.
2. Consider the last 32 groups, with a combined limit of 32 requirements
   before deduplication. Larger inputs remain separate. Require exact
   agreement on common keys. Rank compatible groups by overlap of 128-bit
   source sketches, one bit per source handle modulo 128. A collision can
   affect packing quality only. Remove identity requirements after grouping.
3. Rewrite free environment handles, then walk memo rows in dependency order.
   Merge only identical FSUB or free MAPSUB rows, including destinations
   and all remapped child pointers. Update all step obligations. Type
   substitutions, beta and the remaining rules keep their original meanings.

Agreement at leaves preserves outputs by induction through applications
and abstractions. The original checker still checks every edge and result.
Invalid environment tables bypass packing so shadowed invalid bindings
still fail admission. Tests cover simultaneous substitution, same names
with different types, shadowing, misses in hypotheses, forged pointers
and altered bindings. No checker, Lean relation or SemVM book changed.

This is a producer pass over an already built witness. It costs a temporary
memo index and renumbering table. A sample local seven-article run spent
15 ms in packed finalization versus 1.6 ms ordinary. The host checker can
also spend longer scanning larger binding lists. These are row savings,
with no demonstrated reduction in peak memory, cryptographic proof size
or proving time. Large combined articles were checked as host DAGs only.
Use public fixtures for these diagnostics.

## Reproduce

Run the [differential](../../panzk/crates/panzk-zkvm/examples/hol_compaction.py)
from the repository root with the local OpenTheory checkout at
`7a51b621eacd1bfa75600dac3827f1a1f6a89978`. It uses the actual
OpenTheory parser, kernel, slicer and incremental checker. Each
producer independently builds the same export list. The comparisons
cover every sequent, premise, inference rule, import, arena row and name
table. The only step fields allowed to change are evidence pointers
and the two substitution environment indices.

```sh
DSIG_THREADS=2 python3 -B panzk/crates/panzk-zkvm/examples/hol_compaction.py
```
