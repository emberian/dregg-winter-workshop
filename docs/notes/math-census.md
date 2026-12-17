# What two Lean proofs spend on the universal checker

For a first direct checker, specialize substitution and application, then measure the cost of authenticating just the boundary. Even the proof by reflexivity spends over half its facts on substitution. Keeping the entire current sponge workload caps the capacity gain at 4× and 8× under the measured mask budget. The next large gain depends on what the checker must hash.

[Probe](../../panzk/crates/panzk-zkvm/examples/math_census.rs) on the [benchmark export](../../panzk/benchmarks/zklean_reproducible/bench_theorems.export), following [Regime 1](../../panzk/crates/panzk-zkvm/examples/zklean_reproducible_bench.rs), M1 off. Both optimized witnesses ran to `Ok` and matched the goal hash independently lowered from the export. They check `1 + 1 = 2` and the universally quantified UInt64 unpack/repack theorem against the same trusted Init prefix of 7,682 environment leaves. Neither benchmark theorem is in that prefix. These are native runs and hiding layout queries. No proof generation or timing was performed.

## Measured

| Post-compiler count | one_add_one | u64_roundtrip |
|---|---:|---:|
| Levels + expressions | 11 + 510 | 19 + 10,856 |
| Facts | 708 | 24,342 |
| R8 citations / context and membership | 17 / 1 | 137 / 270 |
| R9 equality and conversion | 96 | 3,098 |
| R10 OpKeep / OpVar / OpCong | 127 / 28 / 221 | 4,932 / 824 / 7,567 |
| R10 CongApp / TyApp / other | 127 / 14 / 1 | 2,787 / 2,949 / 298 |
| R11 binder and iota rules (including beta) | 75 (41) | 1,465 (989) |
| R14 Nat.add / Nat.mul | 1 / 0 | 7 / 8 |
| R12 entry opens / R13 premise fetches | 2,138 / 1,071 | 61,838 / 38,043 |
| Arena queries | 39,687 | 1,057,483 |
| Sponge calls / unique input-output pairs | 1,284 / 1,117 | 23,629 / 22,362 |

The ordinary Uniform hiding layout rounds lane counts up. These are 64-bit data words from `segment_data_bits`, before the mask bank and PCS reservation. This run uses the benchmark's ordinary shape disclosure. A smooth envelope hiding rule presence would have different costs.

| Disjoint segment groups | one_add_one | u64_roundtrip |
|---|---:|---:|
| R4 build_table_tree | 710,656 | 11,370,496 |
| R12 + R13 fetch machinery | 327,680 | 8,323,072 |
| R10 check_cong_subst_app | 918,528 | 29,392,896 |
| R8 + R9 + R11 + R14 | 213,556 | 3,752,768 |
| Other region bodies | 125,384 | 3,379,784 |
| Sponge | 665,600 | 10,649,600 |
| Arena, pointers, call/query records, entry and remainder | 247,733 | 4,993,109 |
| **Total** | **3,209,137** | **71,861,725** |

Region bodies alone cost 2,295,804 / 56,219,016 words. At actual activation counts times each region's system width they would cost 1,296,669 / 37,683,456. The difference overlaps the rows above. R10 runs an 897-word lane for every subrule. Its 518 / 19,357 calls occupy 1,024 / 32,768 lanes. Removing six calls from the first example would halve that segment. Eliminating only arithmetic has little leverage here.

## Capacity experiment

`q` denotes the log₂ number of **bits** in the Uniform PCS table. The [planner](../../dsig-v2/crates/dsig-slab/src/zk.rs) checks reserved blocks, alignment and bank placement. At Qrom128 the observed coprocessor slots are 6,761 / 8,665. Retaining those counts and accounting for the aligned bank of 5 × (slots + 2q) words, q28 / q32 leave 3,099,136 / 50,275,584 words respectively. The first layout misses by only 110,001 words. The second misses by 21,586,141. Even deleting R4, R12 and R13 wholesale on the second leaves 52,168,157 words, still too large.

Feed synthetic layouts to that same planner. Budget 16 words per fact, 8 per level or expression, 4 per R13 activation as a proxy for premise edges. Round each of the three counts independently to a power of two. Keep the measured 325 words per sponge instance and round that count too. The 2× column doubles all three non-sponge widths. These are design budgets for **all** direct rows, including auxiliary witnesses. No constraint system has demonstrated those widths or mask counts.

| Planner input | one_add_one words and q | u64_roundtrip words and q | q at 2× widths |
|---|---:|---:|---:|
| Measured baseline | 3,209,137 · 29 | 71,861,725 · 33 | — |
| Direct rows with every hash | 698,368 · 27 | 11,567,104 · 30 | 27 / 30 |
| Direct rows with boundary estimate | 199,168 · 25 | 2,248,704 · 28 | 25 / 29 |
| Direct rows alone, incomplete | 32,768 · 24 | 917,504 · 27 | 24 / 28 |

The boundary estimate walks backward from the settled root, matching full four-word hash outputs against contiguous input windows and counting each output once. It reaches 440 / 3,336 distinct outputs. This proxy misses truncated or transformed dependencies and semantic comparisons, and can include incidental matches. In particular the extended public digests also need their high words checked. It gives a testable budget of 512 / 4,096 sponge instances. Crossing 4,096 doubles that segment and pushes the larger base model past q28. Deduplication alone leaves both original sponge tiers unchanged.

A direct relation can replace R4's internal table construction and R12/R13's VM calls with indexed reads of committed rows. It still owes authenticated environment membership, canonical level and expression summaries, exact goal binding, local rule checks, context scope, strictly decreasing premise ranks and lookup consistency including enabled rows and multiplicities. Internal IDs can replace hash comparisons only with a proved correspondence to the equality the book uses. Start by replaying the optimized witnesses against those relations and rejecting altered premise indices, cyclic ranks, forged summaries and changed environment openings. Count the actual extra columns, slots and boundary hashes before pricing the result.

The boundary model buys 16× / 32× in raw PCS capacity, falling to 16× / 16× at doubled widths. Even dropping all hashes gives only 32× / 64× at the base widths. A 100× wall-time claim needs independent evidence from the cost of proving the relation and opening it. None of these ratios measure elapsed time.

## Check the width estimate against a real direct checker

The existing [Lean Slab emitter](../../panzk/lean/PanZk/ZkLean/SlabEmit.lean)
costs 17 field words plus 267 auxiliary words per fact under these table widths.
Of the latter, 184 are read payloads. A single template reserves 53 selectors
and space for eight fact reads, four expression reads and two level reads.
At rounded counts of 16/512/1024 and 32/16384/32768 this emitter declares
333,360 and 10,650,720 words, computed from the actual declarations by
`lake env lean -M 8000 --run tests/SpineBench.lean` in `panzk/lean`. These are different layouts and different
relations. Fitting the same counts into a shape does not establish an encoding
of the SemVM witness or price its full authentication. In particular, 16
words per fact is an ambitious target that requires eliminating most of the
read payloads. A realistic experiment would split the rule families and
charge for actual projections of the fields they consume.

## Replay

The public export SHA-256 is `8770ac71470e5d953a182eb474cc5016f46213980a3cbecf65a2f394fb43fe08`.
From the workspace root run

```sh
DSIG_THREADS=2 cargo run --offline --locked -j2 --profile test -p panzk-zkvm --features lean-native --example math_census
```

Pass `-- --search` to additionally try real Everyday80 certificates for
the first theorem. This is independent of the modeled Qrom128 budgets above.
