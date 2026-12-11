# The Keccak GKR's layers: sixteen instances to a product

2026-12-11, lane K. `crates/dsig-keccak-gkr` (`layer.rs`, `mixed.rs`, `power.rs`, `rmfe.rs`,
`prover.rs`, `verifier.rs`); Lean: `lean/Dsig/Piop/KeccakRmfe.lean`. Tags: **[measured]** with
machine, threads and runs stated; **[exact]** counted from the code; **[est]** a model.

## 1. What changed and why

The old layer protocol bound every instance variable by sum-check: the first six on bitsliced
words with XOR buckets, then a table of `2^(m-6) x 2048` field elements, then a wiring sum-check
of 11 rounds per layer for theta, rho and pi. On bb2 (8 threads) it proved 5.6-8.1 thousand
permutations a second; three quarters of its time went to the bucket rounds `k = 1..3`
[measured, perf at `2^14`].

The new protocol is Hashcaster 2's, as leanVM's `experimental_prover/keccak_gkr` implements it
(`verifier/src/keccak.rs` is the clearest statement), carried to `GF(2^320)`:

* **Packs.** Sixteen consecutive halves (instances; for `Keccak24Checkpointed` both 12-round
  halves of every instance) form a pack. A reverse multiplication-friendly embedding `e` sends
  the pack's sixteen bits to a binary polynomial of degree below 24, and
  `project(e(a) e(b)) = a & b` (`rmfe.rs`; proved in Lean for all `a, b < 2^16`,
  `project_clmul_embed`). So `P = e(1) e(u[j]) + e(!u[j1]) e(u[j2])` projects to `chi(u)[j]` on
  all sixteen instances (`chi_pack`).
* **Claims.** A claim is `sum_{y,i,j} eq(point, y) mu[i] w[j] A[yP + i][j]`: an `eq` table over
  the packs, a weight per place in the pack, a weight per bit position. The first claim is the
  output's multilinear extension at a random point; every later `mu` is the embedding's value at
  a challenge `s` and every later `w` is the transposed linear map applied to three shifted `eq`
  tables.
* **A layer** (`layer.rs`, module docs): iota is a known shift; the prover sends
  `U = sum_{y,j} eq(point, y) w[j] P_{y,j}` (47 coefficients) and the verifier checks
  `sum_c pi_c U_c` against the claim (`pi_c` the projection's functional at `mu`); at a random
  `s` (drawn again while it lies in `GF(2^64)` or `GF(2^160)`, probability below `2^-159`) a pack
  is the field element `e(u)(s)`, and `U(s)` is reduced by a sum-check over the packs (`eq`
  factored, 2 elements a round) and one over the 11 position variables (cubic, 3 a round) to
  the pre-`chi` state at one point, three ways shifted; a challenge `beta` batches the three,
  and the transposed linear map moves the weights to the round's input. There is no wiring
  sum-check.
* **The bottom.** The last claim (generic weights on the input layer) is folded over the packs
  at its point and reduced by a degree-2 sum-check over positions and places (`11 + 4` rounds)
  to one `Input` value (and one `Midpoint` value when checkpointed) at one point.

The public interface did not change: `prove` / `verify` return the same `BoundaryClaim`s on the
same tables, `prove_committed*` / `verify_committed*` the same `BinPcs` openings.

## 2. Soundness

Per layer, over `|E| = 2^320`: `46` for the product polynomial (degree 46 at `s`), `3` per pack
round, `3` per position round, `2` for `beta`; the bottom adds `2` per round; the first claim
`log2(instances) + 11` [exact]. At `2^17` permutations, 24 layers: below `2^-308`. The
`BinPcs` openings of the boundary tables are unchanged, so the targets (`Classical128`,
`Qrom128`) and the plan table rule are as before.

## 3. The prover

Per layer, three passes over the round's bits (`u = L(A)` recomputed per group of four 64-instance
blocks) and a table:

1. **Products** (`product_sums`): per pack and position the 47-bit `P` (one carry-less product
   and byte tables), summed against the 320-bit weights by the positions grouped per weight byte
   (40 bytes; leanVM's digit buckets), transposed into field elements. Gives `U` and the
   summand's values at the sixteen binary points of the first four pack variables.
2. **Mixed points** (`mixed.rs`): the summand's 65 values on `{0, 1, inf}^4 \ {0,1}^4` per
   group of sixteen packs, in the power basis of `s` (`power.rs`), one state row at a time with
   leanVM's cofactors (`e2 (w0 e1 + w1 e3) + e4 (w2 e3 + w3 e0) + w4 e0 e1`), the cofactors
   reduced modulo the minimal polynomial of `s` to five words: 16 carry-less products a mixed
   point and row where the five terms take 30 (leanVM's `GF(2^128)` weights: 9).
3. **Table** (`table`): one field element per group of 256 instances and position, by byte tables
   of the folded embeddings.

Then the remaining pack rounds fold the table (one field element per group and position), and
the position rounds run on 2048-entry tables.

## 4. Measurements

All on bb2 (Hetzner CCX53, AMD EPYC Milan VM: `PCLMULQDQ`, no `VPCLMULQDQ`, no `GFNI`), release,
`-C target-cpu=native` (ours also `-C force-frame-pointers=yes`), 8 threads one per physical core
(CPUs 0,2,..,14), 1 thread on CPU 0, load below 3 from other lanes, min of 3 runs unless marked
(1). "Before" is HEAD `5a4b93df`; "after" is that plus this lane's commits, with the `BinPcs` of
`5a4b93df` on both sides so the rows isolate the GKR [measured]. Permutations per second:

**GKR alone, 24 rounds, no commitment** (ours `gkr_bench keccak24`; leanVM `hash_batch`
`KECCAK_DEPTH=24`, its "layers and openings", mean of 3; Hashcaster 2 `main_protocol`, median of 3)

| | 2^12, 8 thr | 2^17, 8 thr | 2^12, 1 thr | 2^17, 1 thr |
|---|---:|---:|---:|---:|
| ours before | 5,587 | 8,104 | 1,320 | 1,329 (1) |
| ours after | 13,896 | 80,562 | 13,365 | 14,057 |
| leanVM (Hashcaster 2 layers, `GF(2^128)`) | 65,300 | 300,800 | 33,900 | 40,200 |
| Hashcaster 2 | 43,100 | 194,600 | 21,800 | 28,400 |

**12+12 rounds with a committed midpoint** (ours `Keccak24Checkpointed`; leanVM depth 12)

| | 2^12, 8 thr | 2^17, 8 thr | 2^12, 1 thr | 2^17, 1 thr |
|---|---:|---:|---:|---:|
| ours before | 6,274 | 8,237 | 1,330 | 1,327 (1) |
| ours after | 29,526 | 79,009 | 12,466 | 13,115 (1) |
| leanVM | 78,600 | 307,000 | 34,600 | 40,000 |

**Whole proof, 24 rounds** (ours `prove_committed`: trace, commitment of `Input || Output`,
GKR, `BinPcs` opening; leanVM's "prove TOTAL": witness, commitment, output claim, layers,
opening, min of the 3 passes)

| | 2^12, 8 thr | 2^17, 8 thr | 2^12, 1 thr | 2^17, 1 thr |
|---|---:|---:|---:|---:|
| ours before, `Classical128` | 5,572 | 6,973 | 1,254 (1) | 1,237 (1) |
| ours after, `Classical128` | 14,311 | 40,209 | 7,579 | 7,826 (1) |
| ours after, `Qrom128` | 15,080 | 42,095 | 8,214 | 8,165 (1) |
| ours HEAD `7fe5b596` (lane O's `BinPcs`), `Classical128` | 14,555 | 51,848 | | |
| leanVM depth 24 | 53,900 | 253,500 | 22,800 | 35,600 |

Committed bits a permutation [exact]: ours 4,096 (`Input` and `Output` in 2,048-bit slots,
3,200 of them data); leanVM depth 24: 1,600 (the input as 25 lanes; the output is the caller's
claim, not committed), depth 12: 3,200. ZoltraaK's leaf commits 17,248,404 words for its whole
XMSS program, 8,492 bits a permutation.

**leanXMSS aggregation, 700 signatures, 130,200 permutations** (`bench_leanxmss 700`)

| | 8 thr | 1 thr | proof bytes |
|---|---:|---:|---:|
| before, `Classical128` | 18,599 ms | 105,419 ms (1) | 694,572 |
| after, `Classical128` | 3,640 ms | 17,434 ms (1) | 722,912 |
| after, `Qrom128` | 3,601 ms | 16,779 ms (1) | 939,394 |
| HEAD `7fe5b596`, `Classical128` / `Qrom128` | 3,224 / 2,983 ms | | 705,680 / 912,740 |
| ZoltraaK leaf, 1,300 signatures, 130,000 Keccak-f | 862 ms (+82 ms witness) | 6,107 ms (1) | 263,361 |

**`sem_vm_bus_profile merkle`**, `Classical128`, the sponge coprocessor and the whole prove

| | 512, 8 thr | 4096, 8 thr | 512, 1 thr (1) | 4096, 1 thr (1) |
|---|---:|---:|---:|---:|
| before: sponge / prove | 459 / 681 ms | 991 / 1,999 ms | 440 / 614 ms | 3,428 / 5,461 ms |
| after (GKR): sponge / prove | 170 / 382 ms | 548 / 1,504 ms | 120 / 315 ms | 680 / 2,689 ms |
| after (GKR, pad check): sponge / prove | 131 / 374 ms | 256 / 1,268 ms | 67 / 339 ms | 286 / 2,307 ms |
| Keccak proof bytes, before / after | 65,054 / 92,214 | 71,054 / 98,214 | | |

**The field** (`gkr_bench field` and Hashcaster 2's `F128`, same loops, 1 thread): a reduced
`GF(2^320)` product 10.43 ns, lazy dot 8.50 ns, latency chain 14.2 ns; `GF(2^128)` 3.77, 3.43,
5.40 ns: 2.5 to 2.8 times [measured].

## 5. Where the rest of the gap is

At `2^17` on one thread a layer costs us 2.96 µs an instance and leanVM 1.04 µs (GKR and opening
reductions). Our passes at `2^17` [measured, `time_layer_passes`, one thread]: mixed points 1.62,
product sums 0.61 (of which the weight-byte digit groups 0.36), table 0.24, table rounds 0.41,
the rest about 0.1. Scaled to a 128-bit weight with the same algorithm (mixed points by their
carry-less products, 9 against 16 a row; digit groups by 16 bytes against 40; the table by entry
size; the table rounds by the multiplication ratio 2.77) the layer would cost about 1.66 µs
[est]: the field is about 1.3 µs of the 1.9 µs gap, two thirds; the rest is leanVM's
vectorization over positions, its two-rounds-a-pass table rounds and its power-basis tables.

On 8 threads the gap is wider (3.7x at `2^17`, 4.7x at `2^12`): our prover scales 5.7x at `2^17` (leanVM 7.5x)
and not at all at `2^12`, where the per-layer serial sections and thread dispatch (power basis,
position rounds, table byte maps, about 25 parallel sections a layer) cost 5-10 ms a layer
against 0.6 ms on one thread [measured, `2^12` runs vary 180-295 ms]. That is the next thing to
fix for small batches such as `sem_vm`'s.

## 6. What is left

* **The field's share.** bb2's Zen 3 has `PCLMULQDQ` but no `VPCLMULQDQ` or `GFNI`, and the
  mixed points and the table rounds are bound by carry-less products: a `GF(2^320)` weight is 5
  words where leanVM's `GF(2^128)` weight is 2, so a mixed point costs 16 products a row to their
  9, and a field multiplication 15 to their 3 plus a Barrett reduction [exact]. Measured on the
  box, one `GF(2^320)` multiplication takes 10.4 ns to Hashcaster 2's `GF(2^128)` 3.8 ns.
* **Proof size.** The 47-coefficient product polynomial costs 1.9 KB a layer at 40 bytes an
  element: a `Keccak24` proof is 96 KB at `2^12` permutations, where the old protocol's was 69 KB
  (`+39%`), 106 KB at `2^17` (old 79 KB). `Keccak24Checkpointed` halves the layers (50 KB at
  `2^12`); the slab has no midpoint segment, so `sem_vm` runs `Keccak24`.
* **The slab's midpoint.** A segment with a midpoint third (`Input || Midpoint || Output`)
  would let `sem_vm` run `Keccak24Checkpointed`: half the layers, so half the proof bytes
  (50 KB against 96 KB at `2^12`) at the same prover time, for one more committed state a
  permutation. Not built: the prover gains nothing from it, and the committed bits are lane T's
  tiling question.
* **Small batches on many threads.** `sem_vm`'s sponge at 4,096 permutations takes 256 ms on 8
  threads and 286 ms on one (section 5).
* **The hiding variant** (`zk.rs`) keeps the old layer protocol with its Libra masks; it was not
  touched.
* **`dsig-vulkan`'s `chi` kernel** ports the old protocol's first instance round; the prover no
  longer runs it. Its CPU reference (`FirstLaneRound`) moved into `dsig-vulkan/src/cpu.rs`.
