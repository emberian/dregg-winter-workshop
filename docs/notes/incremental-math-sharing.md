# Reusing HOL proof work across 221 exports

*15 December 2026. Public mathematical proofs, checked relative to their imported sequents.*

The fastest change was inside one certificate. The checker was answering **the same kind of question 5,632 times by searching a table from its beginning**. Indexing that table reduced verification of seven combined HOL Light articles from **432.18 to 11.22 ms** in the final standalone run. The resulting 38.5x improvement applies to host checking of a public HOL DAG. The hiding proof, its size and its cryptographic verification are separate measurements.

## A repeated join inside a certificate

For every abstraction with body B and binder type T, the checker requires a memo with kind K_BVOK, source B, environment T and cut zero. The [HOL checker](../../panzk/crates/panzk-zkvm/src/zkhol.rs) verifies each memo's rule independently. The [SemVM builder](../../panzk/crates/panzk-zkvm/src/zolean.rs) additionally needs the first matching index for packing.

The old lookup made 634,900,644 predicate tests on 250,491 memos. In `d3bb578b`, a single pass inserts only zero-cut binder rows and retains the first occurrence at each (B,T) key. There were 18,951 distinct keys. Each abstraction probes the index. The two consumers use the same helper and construct their indices locally. Exact key equality resolves hash collisions. A missing match stays distinct from a valid witness at index zero. Non-abstractions retain the book's placeholder.

This replaces a potential product of table sizes with expected linear work and extra memory for the index. The probe compared the entire first-position vector with the original search. Unit tests cover a duplicate, wrong binder type, wrong body, wrong cut, wrong kind and a valid zero index. Nine scoped crate tests passed, including the rule-hiding SemVM round trip and upgrade books. The change makes no new cryptographic assumption. It preserves the Lean coverage predicate by construction, with no additional machine-checked refinement of this Rust implementation.

## Many results from one checked base

The [probe](../../dreggference/scripts/math_sharing.rs) takes the [existing translator](../../panzk/crates/panzk-zkvm/examples/hol_library.rs) and rebuilds the dependencies of each requested conclusion. It checks the original typed conclusion and hypotheses in the translated arena. Each new axiom use comes from the original assumptions. No theorem cut grants additional authority. The seven articles yield 221 exports, 133 import reuses and 539 remaining imported sequents counted with repetition.

| Materialization for those exports | Steps | Arena nodes | Memos | Logical total | Host check |
|---|---:|---:|---:|---:|---:|
| Original combined article witness | 66,220 | 111,674 | 250,491 | 428,385 | 11.223 ms |
| Separate dependency closures | 1,082,326 | 1,968,568 | 3,783,773 | 6,834,667 | 199.218 ms |
| Union of those closures | 66,220 | 106,490 | 227,810 | 400,520 | 10.482 ms |
| Union reusing first proof of each identical sequent | 47,179 | 104,635 | 222,690 | 374,504 | 10.290 ms |

All rows use the indexed checker. The union avoids 94% of the logical work relative to checking 221 independent rebuilt DAGs. Treat 19x as the cost of that choice of service. The existing shared article reader already gets most of it. Replacing equivalent steps alone saved 28.8% of steps but only 6.5% of union rows. It was slower in one repeat. The alternative applies only inside one theory and canonical arena, with both the ordered hypotheses and conclusion identical. Earlier step indices prevent cycles. It can change the chosen dependencies even when the same theory suffices. A policy about actual provenance may disallow such a substitution.

For incremental delivery of step rows, keep a checked immutable witness including terms, tables, imports and memos. Check each new step once against prior rows. With requests in article order the median extension added **47** steps, the 95th percentile 1,647 and the largest 4,907. Opening a session and serving all exports took 12.97 ms. The step pass after base validation took 1.24 ms. The prototype checks expected handles against that exact immutable snapshot. Its import and goal pins come from the known reference witness. A remote consumer would need independently authenticated semantic pins. When available the probe also checks all prefixes and failed-append rollback through the proof lane's owned `CheckedDag` API.

For out-of-order requests, traverse just the unchecked premises determined by each rule. Require backward edges, validate ancestors first, then set a checked bit. The reverse-order test needed 3,984, 17,734, 57,190 and 66,220 steps for 5, 25, 100 and 221 exports respectively. The ordered prefix method needed all 66,220 immediately. The very last export was an imported axiom. This comparison charges step counts only. It still requires the complete base check. A changed expected sequent, wrong import list, invalid rule and cycle were refused in the probe. An unrelated unchecked step may still be invalid. Only requested conclusions and checked ancestors can be used.

## A possible second reduction and its bill

A substitution environment can include many bindings invisible to the current subterm. Project it onto just that term's typed free variables, preserving the first match and discarding identity substitutions. In this witness the 94,692 free-substitution memos had 66,439 nonidentity projections and only **57,656** distinct active (source, projected environment) keys. All collisions agreed on the exact destination. The same count was 253 of 467 for types and 1,276 of 1,497 for type instantiation in terms.

Computing the free-variable projection touched 96,899 source-support entries and the complete arena contained 209,457 free-variable incidences. A naive certificate of support can cost more than the saved 37,036 rows. Keep this as a census. The current checker still validates every original memo. A future relation should first price authenticated propagation of unchanged support across shared children, including missing bindings, type identities and shadowing. Never share a substitution solely because two outputs agree. Revealing which subterms recur can also leak proof structure.

## Reproduce and interpret

Use the [seven pinned articles](math-hol.md) from OpenTheory revision `7a51b621eacd1bfa75600dac3827f1a1f6a89978`. The [launcher](../../dreggference/scripts/math_sharing.py) extracts the example's public parser and slice routine and builds a temporary executable with rustc. It expects well-formed local files. Its timings exclude translation, rebuilding, hashing external pins, serialization and network costs. The old and indexed checks use three and five repetitions respectively. The separate total sums three-run medians. The final run is quoted above. Observed medians for the full indexed check ranged from 11.22 to 17.15 ms across processes.

```sh
DSIG_THREADS=2 python3 -B dreggference/scripts/math_sharing.py
DSIG_THREADS=2 cargo test --offline --locked -j2 -p panzk-zkvm --features lean-native --lib -- \
  zkhol:: zkhol_semvm_proves_rule upgrade_books --test-threads=1
```

[Kaliszyk and Urban, definitions 1–2](https://arxiv.org/abs/1310.2797) rank potential HOL Light lemmas by dependencies and reuse. Here the known audience lets us count actual unions. [Wernhard, section 1](https://arxiv.org/abs/2209.12592) illustrates repeated application structure that even a minimal ordinary proof DAG misses. This motivates the projection experiment. [Wang, table 3](https://arxiv.org/abs/2412.20973) studies richer HOL primitives. That changes the kernel. The binder join retains the old primitive rules.
