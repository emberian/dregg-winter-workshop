# Tiling: pay for the bits we use

2026-12-11, lane T. Phase 1 (sections 1-6): measure, design, prototype. Phase 2 (section 7):
tiling built in the slab (`6c2cd5ec`), with linear claims in the claim batch and the Lean model.
Tags: **[exact]** counted from the assembled tables (`panzk/crates/panzk-zkvm/examples/sem_vm_tiling.rs`,
`cargo run --profile test -p panzk-zkvm --example sem_vm_tiling [tree|merkle] [sizes]`) or from a
layout formula read in the code; **[measured]** with the machine, threads and runs stated;
**[est]** a model, not built.

## 0. Summary

* **Phase 2, built** (section 7). The slab commits the dense table of each segment's live pieces
  (`Layout::tiled`) and proves the coprocessors' claims as linear claims on it. `sem_vm`'s Merkle
  tables halve (`2^23 -> 2^22`, `2^26 -> 2^25`) and their proofs lose 10-16% of their bytes
  (openings 14-23%); the tree tables stay at `2^24` and `2^27` [measured]. Every other slab user
  is byte-identical. The claim batch is about 12 pool dispatches instead of about 55: on bb2 at 8
  threads it takes 0.35-0.5 of the old batch, which was slower at 8 threads than at 1 [measured].
* **Where the bits go** [exact]. The plain `sem_vm` tables are 47-54% data. The rest is padding
  inside an instance (unused words of a lane, unused ports, the 448 unused bits of a 2048-bit
  sponge row, the arena rounded to an even `log_k`: 12-20%), padding instances (lanes past the
  activation count: 0% on the tree, 29% on Merkle, whose 513 and 4097 activations round to 1024
  and 8192 lanes) and the final power of two (31-34% on the tree, 5-11% on Merkle). Segments are
  packed without gaps, so nothing is lost between them. The hiding data half is 17-27% data: each
  `WordAndZkCo` segment carries a blinding half as large as its data (28%) and the hiding sponge
  uses 625 of 1024 words per instance. leanXMSS aggregation tables are 57% data at most sizes;
  Twist tables 78-100%.
* **Tiling** (the logical view of each segment is a sum of aligned pieces of a dense table, one
  committed padding instance broadcast to all the padding instances) commits `D` = data plus one
  instance per padded segment: 9.05 M of 16.8 M bits at `tree 10`, 3.94 M of 8.4 M at
  `merkle 512` [exact]. Over today's `BinPcs`, which commits the next power of two, that halves
  the committed table when `D` falls under a power of two (both Merkle workloads: `2^23 -> 2^22`,
  `2^26 -> 2^25`) and changes nothing when it does not (both tree workloads, 53.9% data). Expected
  opening bytes at `Classical128` fall 20% and 14% on Merkle (`Dsig.Cost.Opening.expectedBytes`), and the
  prover's commit, claim batch and opening work halves there [measured, section 3].
* **A commitment that pays for the dense prefix** closes the rest: commit the table as `2^k` row
  blocks (`k` = the plan row's first fold), encode only the `L` rows that hold data, and let the
  opening's first `k` folds combine rows. The commit then costs 0.35-0.41 of today's on the tree
  (18 of 32 and 35 of 64 rows live, and a row's FFT has `k` fewer layers) [measured proxy, one
  thread] and the stage-0 fibers in the proof shrink by `L / 2^k`; nothing grows. This changes
  `pcs.rs` (lane O's) and the opening model.
* **Recommendation.** Phase 2 builds tiling in the slab with *linear claims* in the claim batch
  (my files: `layout.rs`, `slab.rs`, `claim_batch.rs`, `Dsig/Spine/ClaimBatch.lean`, a new
  `Dsig/Spine/Tiling.lean`), canonical tiles from public counts, broadcast padding instances. No
  coprocessor changes, no zero-valid padding lanes. Then, with lane O, the row-interleaved first
  stage of `BinPcs`. The hiding slab follows with sparse blinding pieces (section 2.5).

## 1. Where the bits go

### 1.1 `sem_vm`, plain table [exact]

`sem_vm_tiling` assembles the plain table (`SemVmProgram::assemble_plain_table`) and describes
each segment by its axes, least significant first: the 64 bits of a word; then words of a lane,
ports of a pointer lane, or words of a 2048-bit sponge row; then instances (lanes, sponge
instances); then the sponge's input/output half. Each axis has a live extent: `word_count` words,
the region's port count, 25 words of state, the activation or hash count, the arena's word count.
"In-instance" padding is the axis padding inside live instances; "padding instances" are whole
instances past the count; the final power of two is what `Layout::new` adds after the last
segment (segments are packed in decreasing size from offset 0, so there is no padding between
them).

| workload | table | data | in-instance | padding instances | final 2^n |
|---|---|---|---|---|---|
| `tree 10` | `2^24` = 16.78 M | 9.04 M (53.9%) | 2.49 M (14.8%) | 0.005 M (0.0%) | 5.24 M (31.2%) |
| `tree 13` | `2^27` = 134.2 M | 72.35 M (53.9%) | 15.73 M (11.7%) | 0.005 M (0.0%) | 46.14 M (34.4%) |
| `merkle 512` | `2^23` = 8.39 M | 3.94 M (47.0%) | 1.64 M (19.5%) | 2.42 M (28.8%) | 0.39 M (4.7%) |
| `merkle 4096` | `2^26` = 67.1 M | 31.46 M (46.9%) | 8.91 M (13.3%) | 19.39 M (28.9%) | 7.34 M (10.9%) |

Where the in-instance padding comes from: `eval_tree` uses 52 of 64 words a lane and
`leaf_transform` 12 of 16; `merkle_while_step` 48 of 64; pointer lanes have 3 arena ports in 4
words (`tree`); a sponge row holds 1600 state bits in 2048; the arena is rounded up to an even
`log_k` (8186 words -> 16384 at `tree 10`, 6152 -> 16384 at `merkle 512`). The tree's activation
counts are `2^k - 1` and `2^(k-1)` (one padding lane in 2048); the Merkle loop runs `depth + 1`
times, one lane past a power of two, so half its lanes are padding, and so are half of its
pointer lanes.

### 1.2 `sem_vm`, hiding layout [exact]

`SemVmProgram::zk_layout` (added for this measurement; the layout `prove_zk` commits). The
`WordAndZkCo` segments (entry, regions, sponge) have a blinding half of the size of their data
half; the links have their own blinding segments; the sponge is the tiled 25-word-per-round
system, 625 words in a 1024-word slot.

| workload | data half | data | in-instance | padding instances | blinding | final 2^n |
|---|---|---|---|---|---|---|
| `tree 10 zk` | `2^25` | 27.0% | 7.4% | 0.0% | 28.4% | 37.2% |
| `tree 13 zk` | `2^28` | 27.0% | 5.9% | 0.0% | 28.2% | 39.0% |
| `merkle 512 zk` | `2^27` | 17.0% | 10.6% | 1.8% | 28.3% | 42.3% |
| `merkle 4096 zk` | `2^30` | 17.0% | 10.2% | 1.8% | 28.1% | 42.9% |

The hiding commitment adds the `b = 1` half, which is zero but for 32 random words.

### 1.3 leanXMSS aggregation and Twist [exact, from the layout code]

`dsig-agg::leanxmss` commits the Keccak-GKR table `Input || Output` (`dsig-keccak-gkr`,
`prove_committed_with`): `186 n` permutations padded to a power of two (at least 4), 2048-bit rows
of which 1600 hold the state. Padding instances are `Keccak-f(0)`, not zero.

| signatures | permutations | table | data | row padding | padding instances |
|---|---|---|---|---|---|
| 1, 2, 4, 8, 16, 64, 256 | `186 n` | `2^(12 + log2(256 n))` | 56.8% | 15.9% | 27.3% |
| 10 | 1860 | `2^23` | 71.0% | 19.9% | 9.2% |
| 100 | 18600 | `2^27` | 44.3% | 12.4% | 43.2% |

Twist with one-bit address digits (`dsig-slab/src/twist.rs`, `dsig-twist/src/layout.rs`):
`rv`, `wv`, `inc` are `64 T` bits each and the `2 log K` address columns are rounded to a power
of two, `2^c`; `T` is a power of two. Data is `(192 + 2 log K) T` bits of a table of
`2^ceil(log2(192 + 2^c)) T`: 82.8% at `K = 2^10` (12.5% final power of two, 4.7% column padding),
87.5% at `2^16`, 90.6% at `2^20`.

## 2. Options

### 2.1 What the opening pays for today [read]

With `n` table bits, `m = n - 6` word variables, rate `2^-R`, first fold `f0`, `q` queries
(`pcs.rs`, `claim_batch.rs`, `pcs_plan_rows.rs`):

* commit: Möbius over `2^m` words, additive FFT of `m` layers over `2^(m+R)` symbols, leaf hashing
  of `2^(m+R)` symbols of 8 bytes, a Merkle tree of `2^(m+R-f0)` leaves;
* claim batch: per claim a pass over its segment's words, six in-word rounds on 64-entry tables,
  then `m` rounds over `2^m`-entry tables;
* opening: the ring-switch and BaseFold sum-checks over `2^m` words, the code folds over
  `2^(m+R)` symbols in the first round and half as many each round after, the inner trees;
* proof: the plan row's opening for one claim (`Dsig.Cost.Opening.expectedBytes`), about
  `q (2^f0 * 8 + h0 * 50)` for stage 0 with `h0 = m + R - f0`, plus the later stages and
  `80 (2m - final_vars)` bytes of sum-check messages; and `(2n + 1) 40` for the batch.

Every prover term is proportional to `2^n` (the code terms to `2^(n+R)`, with `R` = 2..4 in the
rows `sem_vm` uses), and the proof grows with `n` through `h0`, the stage count and the rows'
query counts.

### 2.2 Tiles, with the claim batch as the tiling reduction, over a padded `BinPcs`

**Construction.** Each segment of today's layout stays a *logical view* `P_s` that the
coprocessors read and claim on, unchanged. The committed table is a dense `W`. A *piece* `T` of
segment `s` covers, per axis, either an aligned block of `2^free` entries at `offset` (a multiple
of `2^free`) or the padding range `[n, 2^vars)` of an instance axis as copies of one entry. The
piece's source in `W` is an aligned sub-cube with the free coordinates in axis order, so for a
point `z` of the segment

    P_s~(z) = sum_T c_T(z) W~(pi_T(z)),
    c_T(z) = prod_{block axes} eq(z_a[free..], offset >> free) * prod_{copy axes} (1 + prefix(z_a, n)),
    prefix(z, n) = sum_{l < n} eq(z, l),

with `pi_T(z)` the free coordinates of `z` followed by the piece's selector bits in the dense
layout (`Layout::lift`). `prefix` is ZoltraaK's `prefix_weight` (`O(vars)`); `1 + prefix` is
`sum_{l >= n} eq(z, l)` in characteristic 2. A coprocessor's claim `P_s~(z) = v` becomes the
*linear claim* `sum_T c_T(z) W~(pi_T(z)) = v`, and the claim batch runs on
`K(u) = sum_j gamma^j sum_T c_T(z_j) eq(pi_T(z_j), u)` instead of `sum_j gamma^j eq(z_j, u)`: the
ZoltraaK tiling sum-check is exactly our claim batch with linear claims (their `J_T(u, z)` is
`c_T(z) eq(u, pi_T(z))`). The batch's soundness argument does not change: a false linear claim
makes `sum_j gamma^j (truth_j - v_j)` a nonzero polynomial of degree below `K`.

Choices that differ from ZoltraaK:

* **Canonical pieces.** An axis is cut by the binary digits of its live extent at the canonical
  offsets (ZoltraaK's `h_i(b)`), and `Layout::new` places the pieces in decreasing size. Both
  sides derive the pieces from the counts; nothing about tiles is sent. ZoltraaK lets the prover
  choose local and source intervals; we have no use for that freedom.
* **Broadcast padding instances.** A segment whose instance count `n` is not a power of two
  commits one padding instance (the `en = 0` lane `SemRegion::disabled_lane_inputs(0, 0, 0)`
  already makes, or the zero-message sponge instance) and maps it to every padding instance with
  one copy piece. So the padding instances satisfy every circuit exactly as today and need no
  zero-valid padding
  (section 2.4), at the cost of one instance per segment. Today the prover fills each padding
  lane freely; with a copy piece they are one lane, so no new freedom is given.
* **Positions not covered are zero** in the logical view, as in ZoltraaK. The unused words of a
  lane and the arena's tail are zero in today's honest tables and nothing reads them, so the
  coprocessors see the same table.

**Cost** (`D` = bits in pieces, `n' = max(13, ceil(log2 D))`): every term of 2.1 at `n'` instead
of `n`. The prover also builds `W` (one copy of the data) and keeps the logical table for the
coprocessors (they read `Bits` as today). Per linear claim the batch reads each of its pieces'
words once, the same words a claim reads today. Bytes: the plan row's opening at `n'`; with
linear claims nothing is added, with split claims (the prover sends each `W~(pi_T(z))` and the
verifier checks the sum, which needs no change to `claim_batch.rs`) 40 bytes per piece of each
claim. Verifier: `c_T(z)` and `eq(pi_T(z), r)` per piece of each claim, `O(n')` each.

**What it saves** [exact sizes; opening bytes are `Dsig.Cost.Opening.expectedBytes` at each size plus the
batch's `(2n + 1) 40`, the measured ones in section 3]:

| workload | `D` (pieces) | today | tiled | opening bytes, `Classical128` | `Qrom128` |
|---|---|---|---|---|---|
| `tree 10` | 9.05 M, 87 pieces | `2^24` | `2^24` (53.9%) | 292,066 -> 292,066 | 388,717 -> 388,717 |
| `tree 13` | 72.35 M, 108 pieces | `2^27` | `2^27` (53.9%) | 459,786 -> 459,786 | 635,725 -> 635,725 |
| `merkle 512` | 3.94 M, 24 pieces | `2^23` | `2^22` (94.0%) | 257,608 -> 206,197 (-20.0%) | 319,567 -> 241,637 (-24.4%) |
| `merkle 4096` | 31.47 M, 24 pieces | `2^26` | `2^25` (93.8%) | 398,375 -> 341,018 (-14.4%) | 537,513 -> 460,092 (-14.4%) |

Cutting only the instance axes (words, ports and rows whole) leaves Merkle at `2^23` and `2^26`:
its 48-of-64-word lanes and 25-of-32-word rows are what push it over. leanXMSS at 100 signatures
goes from `2^27` to `2^26`; at the other sizes in 1.3 it stays put (data 57%).

**What it does not save.** The final power of two of `W` (46% of the tree's tables), and any
coprocessor work: the logical views keep their shapes, so the regions' zero-check, the links and
the sponge run over the padded instances as today.

### 2.3 A commitment that pays for a dense prefix

`BinPcs` gets nothing from a zero tail. The committed message is the novel-basis coefficient
vector, the Möbius transform of the word table, and the Möbius transform of a table whose top
half is zero has its top half equal to its bottom half; the codeword is full length and fully
hashed. Only a *zero lower half* gives zero coefficients, and then the polynomial is
`W_top(X) g(X)`, still evaluated on the whole domain. So a dense prefix has to change the code.

**(a) Rows: an interleaved first stage.** Split the `2^m` words into `2^k` rows of `2^(m-k)`
words, the row index being the top `k` word variables, so the zero tail of `W` is whole rows.
Encode each of the `L = ceil(D / 2^(n-k))` live rows on its own (Möbius and FFT of size
`2^(m-k)` to `2^(m-k+R)`); a stage-0 leaf is one code position across the live rows (`L` symbols,
the dead rows implicitly zero). The opening's first `k` rounds bind the row variables: the
folded codeword after round `i` is `(1 + r) A + r B` of row halves, by linearity the code of the
folded rows, and from there BaseFold runs as today on one codeword of `2^(m-k+R)` symbols. This
is leanVM's stacked WHIR (`crates/experimental_prover/pcs/src/whir.rs`: one RS codeword per lane,
a leaf per position across lanes, absent lanes zero and never encoded or sent) with our
multilinear fold in place of their affine combiner.

* Commit: `L / 2^k` of today's hashing and `(L / 2^k)(m - k) / m` of the encoding (each row's
  FFT has `m - k` layers instead of `m`), plus per-row setup; a proxy measures 0.35-0.73 of the
  dense table's commit (section 3).
* Opening: the stage-0 code folds touch `L` rows instead of `2^k` (`L / 2^k` of today's first-round
  code work); the sum-checks over `2^m` words do not shrink, because binding the row variables
  first mixes the zero tail into every later round (they shrink with a zero tail only when the
  low variables go first, which the code order forbids).
* Bytes: a stage-0 leaf is `8 L` bytes instead of `8 * 2^f0`; with `k = f0` nothing else changes,
  so the proof never grows and stage-0 fiber bytes shrink by `L / 2^k`.
* Verifier: per query a combination of `L` leaf symbols with the `2^k` row weights of the fold
  challenges instead of `f0` butterfly rounds over the fiber; the same order of work.
* Lean (lane O's model): `BinPcsShape` gets the row variables `k` and the live rows `L`; the
  named hypothesis `BCIKS20_UniqueDecodingBaseFoldSound` is restated with a first stage that is the
  `2^k`-interleaved code whose first `k` folds are lines over row halves. The unique-decoding
  proximity gap for lines holds for any linear code, the interleaved one included, so the
  citation is the same family; `numFibers` stays `2^(d0 - k)`. The in-circuit verifier
  (`BinPcsBridge.lean`) changes its stage-0 check the same way.

Rows on top of tiling, fraction of today's commit [est, from the exact row counts]: `tree 10`
18/32 = 0.56, `tree 13` 35/64 = 0.55, `merkle 512` 0.5 x 31/32 = 0.48, `merkle 4096`
0.5 x 61/64 = 0.48. Rows without tiling (today's segments, final power of two as the tail):
23/32 = 0.72, 43/64 = 0.67, 31/32 = 0.97, 58/64 = 0.91. These are fractions of the rows encoded and
hashed; the encoding does better than the fraction, since a row's FFT has `m - k` layers where
today's has `m`.

**(b) A binary decomposition: a few power-of-two commitments, one batched opening.** Commit
`W = W_1 | W_2 | W_3` of sizes `2^a1 > 2^a2 > 2^a3` (waste at most `2^-3` of `D` with three
parts) and open them together, rolling `W_2` into the fold when the folded `W_1` reaches its
size, as batched FRI does for mixed degrees. Commit: `sum_i 2^(a_i + R)`. Bytes: every rolled-in
part adds a fiber per query at the round it joins (`2^f * 8` bytes, 50-100 KB per part at
`q ~ 200`, `f = 5..6`), and a Merkle path per query unless the trees are one mixed-height tree.
Verifier: one more leaf and fold per query per part. Lean: an opening of several commitments
with a batching challenge per roll-in. It costs more bytes than (a) for one table; its value is
that an opening of several commitments of different sizes is what cross-proof state needs
(`state-across-proofs.md` section 2.3: proof `t + 1` opens `C_t` with its own claims), where the
commitments come from different proofs and cannot be one table. If that is built, a table's
dense prefix could reuse it, but (a) is the cheaper way for one table.

### 2.4 Zero padding inside segments (a virtual "active" column)

For tiling to leave padding instances out entirely, the all-zero instance would have to satisfy
every circuit. `sem_vm`'s regions do not: the preamble (`preambleRows` in
`PanZk/Zkvm/SemVmRegionsEmit.lean`) pins the region word to the region id and scans
`fuel_in - cost` with a constant `cost`, so the zero lane fails it, and the padding lane
(`SemRegion::disabled_lane_inputs(0, 0, 0)`) has nonzero region, scan and status words.
ZoltraaK's router has a virtual affine column equal to 1 on the active instances; a constant
`c` in a row becomes `c * active`. For us that is:

* in the emitter, every constant of a row's linear forms multiplies `active` (so the zero lane
  gives `0 & 0 = 0` everywhere), and the disabled-call oracles `(0, fuel_in, 0)` stay satisfied by
  zeros;
* in the regions coprocessor (`word_ops.rs`), the constants' contribution to the final check is
  weighted by `active~(rho_lane) = prefix(rho_lane, n)` instead of 1;
* the links read `en = 0` from a zero lane, which is the disabled value already.

What it buys over broadcast padding: nothing in the commitment (a copy piece costs one instance
per segment). It buys coprocessor work: a sum-check can skip zero instances. On `merkle 4096`
(Mac, all cores, `DSIG_SLAB_TRACE`) the regions coprocessor and the three links take 260 ms of
2088 and run over 8192 lanes for 4097 activations; skipping the padding would save up to half of
that [est]. A broadcast padding instance can be skipped the same way without zero validity: the
padding lanes' share of a lane sum-check is the one padding lane's term times
`sum_{l >= n} eq(tau, l)`, a closed form. Either is a change to each coprocessor, separate from
tiling.

### 2.5 The hiding slab

The hiding layout has more to gain than the plain one (1.2): its data half is 17-27% data. A
tiling of it [est, from the exact counts]: data, one padding instance per segment, a `2^11`-bit
uniform piece in place of each `WordAndZkCo` blinding half, and the links' blinding segments
kept whole:

| workload | today's data half | tiled | padded to `2^n` |
|---|---|---|---|
| `tree 10 zk` | `2^25` | 9.15 M (27.3%) | `2^24` |
| `tree 13 zk` | `2^28` | 72.46 M (27.0%) | `2^27` |
| `merkle 512 zk` | `2^27` | 22.97 M (17.1%) | `2^25` |
| `merkle 4096 zk` | `2^30` | 182.4 M (17.0%) | `2^28` |

Three things make that work:

* **Sparse blinding halves.** A segment-blinded claim's value is
  `(1 + z_b) data~(z') + z_b blind~(z')`, hidden when the `eq` weights of `z'` on the random
  positions span `GF(2^320)` over `GF(2)` (`segment_blinding_holds`). With the blinding half a
  uniform piece of `2^c` bits at offset 0 and zeros elsewhere, `blind~(z') =
  eq(z'[c..], 0) piece~(z'[..c])`, and the condition is the span of `eq(z'[..c], .)` on the piece
  (`c >= 9` for one claim; `WordAndZkCo` makes one claim per segment). `ZkSpine.lean` already
  models random positions by `isRand` and checks `JointSpans` per region; the region becomes the
  piece. This is the same shape as the table's sparse `b = 1` prefix (`sparse_table_blinding_holds`).
* **The hiding PCS is already rows.** ZK-Ligero (`zk_ligero.rs`) encodes each row of its matrix on
  its own; a message of `D` words costs `D` (`ZkTraceParams` sizes the data as `2^(bit_vars - 6)`
  words today, which a dense table would relax). So in the hiding mode tiling alone reaches the
  dense size, without section 2.3.
* **What the tiles reveal.** Pieces cut by an exact count reveal the count. `prove_zk` publishes
  only `lane_vars` and `arena.log_k`; the oblivious mode publishes an envelope. So in the hiding
  mode the instance and arena axes are cut only at public granularity (the envelope, or a
  quantized count), while the axes fixed by the program (words of a lane, the sponge's 625 words,
  ports, blinding) are cut exactly. On these workloads the padding instances are 0-2% of the
  hiding table, so that costs little here.

## 3. Prototype and measurements

`panzk/crates/panzk-zkvm/examples/sem_vm_tiling.rs` as of `5e2edee6` (since phase 2 it keeps only
the bit accounting, reading the plain table's axes from its tiled layout; the tiling and the
bench below are superseded by section 7). For each workload it built the plain table,
cut every segment into canonical pieces (policy `All`: every axis by its live extent; `Instances`:
instance axes only), places them with `Layout::new`, and copies the words.

**Checks** [measured, Mac]: for every segment of all four workloads, `P_s~(z)` from today's table
equals `sum_T c_T(z) W~(pi_T(z))` from the dense table at three random points per segment and per
policy; a bit flipped inside a piece changes its segment's value; a bit flipped in a segment's
zero word padding changes today's segment but not the tiled view (which reads zero there).

**bench**: two claims per segment at random points with their true values (14 claims on the tree,
18 on Merkle; the real proofs make 13 and 19), committed, batched and opened through
`SlabProver`/`SlabVerifier` on today's table and on the dense one. The dense side uses split
claims: the prover computes each piece's value, the verifier checks the recomposition and both
push the piece claims (174 on `tree 10`, 216 on `tree 13`, 48 on Merkle) into the unchanged batch.

[measured, bb2: AMD EPYC-Milan, 32 cores, `--release`, `-C target-cpu=native`, min of 5, load
average 2.1-2.5 before and after, the source tree as synced at 17:50 including lane O's
uncommitted `pcs.rs` (its cache-blocked FFT); both sides of every comparison are the same build.]
The timing runs use each plan row's shape without grinding: the nonce search is a geometric
number of hashes that depends on the transcript, so with grinding the two sides of a comparison
differ by luck (`nogrind`, which adds a few queries). "open" is the slab's opening minus the
claim batch timed alone.

One thread:

| workload | table | commit ms | claim batch ms | open ms | verify ms |
|---|---|---|---|---|---|
| `tree 10` | `2^24 -> 2^24` | 94.9 -> 96.3 | 26.0 -> 34.2 | 81.1 -> 82.1 | 1.75 -> 2.16 |
| `tree 13` | `2^27 -> 2^27` | 960.5 -> 953.6 | 201.5 -> 244.7 | 672.4 -> 672.4 | 2.59 -> 3.17 |
| `merkle 512` | `2^23 -> 2^22` | 23.1 -> 11.0 | 15.3 -> 9.2 | 30.4 -> 14.7 | 1.51 -> 1.50 |
| `merkle 4096` | `2^26 -> 2^25` | 846.3 -> 391.6 | 112.7 -> 66.3 | 495.8 -> 248.2 | 3.52 -> 2.56 |

On Merkle the commit falls to 0.46-0.48, the claim batch to 0.59-0.60 and the opening to
0.48-0.50. On the tree the table does not shrink and the split claims cost the batch 8 ms
(`tree 10`, 160 more claims) and 43 ms (`tree 13`, 202 more): the per-claim setup of
`prove_claim_batch` (64-entry tables, a lane-value pass and a weight pass per claim) is paid per
piece, which a linear claim avoids (section 4).

Eight threads (commit; batch and opening together):

| workload | commit ms | batch + open ms |
|---|---|---|
| `tree 10` | 53.9 -> 55.7 | 130.4 -> 198.4 |
| `tree 13` | 217.2 -> 187.1 | 507.8 -> 684.5 |
| `merkle 512` | 15.9 -> 8.9 | 76.5 -> 60.1 |
| `merkle 4096` | 195.4 -> 104.9 | 389.0 -> 270.5 |

At eight threads the claim batch on bb2 is slower than at one (`merkle 512`: 36.8 against
15.3 ms; `tree 10` 44.7 against 26.0): its rounds and per-claim passes are many small parallel
calls, each a wake-up of the pool, so the split claims' extra calls cost about 0.5 ms each there.
That is a property of the batch's parallel structure on this box, not of tiling, and it is
another reason to batch the pieces of a linear claim in one pass.

Bytes with the real rows (measured, eight threads, grinding on): `tree 10` 291,198 -> 293,208,
`tree 13` 455,120 -> 462,980 (the same table size; the difference is query sampling, the expected
bytes being equal), `merkle 512` 257,754 -> 206,730, `merkle 4096` 399,356 -> 340,070; the split
claims add 6,960, 8,640, 1,920 and 1,920 bytes of piece values. Of the whole proof (353,598 and
504,314 bytes at `merkle 512` and `merkle 4096`, `sem_vm_bus_profile`), that is 14% and 12% less.

Commit of the live rows only (2.3 (a)), proxy: one row of the dense table committed with
`pcs::commit` at the dense table's rate and first fold, times the live rows, one thread:

| workload | rows | proxy ms | dense padded commit ms | ratio | model `(L / 2^k)(m - k) / m` |
|---|---|---|---|---|---|
| `tree 10` | 18 of 32 | 39.8 | 96.3 | 0.41 | 0.41 |
| `tree 13` | 35 of 64 | 335.2 | 953.6 | 0.35 | 0.39 |
| `merkle 512` | 31 of 32 | 8.0 | 11.0 | 0.73 | 0.67 |
| `merkle 4096` | 61 of 64 | 272.7 | 391.6 | 0.70 | 0.65 |

The FFT is about three quarters of the commit (lane O's `DSIG_PCS_TRACE` at `2^27`, 8 threads:
157-171 ms of 210-230, leaf hashing 22, Merkle tree 10-12, Möbius 13-15), so the model column is
the FFT's share; hashing scales with `L / 2^k` alone. Even with every row live the row code is
cheaper to encode (`m - k` layers per row instead of `m`). At eight threads the proxy is not
meaningful (one parallel commit per row; 50.7 against 55.7 ms at `tree 10`).

## 4. Recommendation

Item 1 is built (section 7); items 2 and 3 are open.

1. **Tiling in the slab, with linear claims** (phase 2, my files). `Layout` stays the logical
   layout the coprocessors see. A `Tiling` built from the logical layout and per-segment axes with
   public counts gives the pieces and the dense layout; `SlabProver::commit` commits the dense
   words, and every claim a coprocessor returns becomes a linear claim on them. `claim_batch.rs`
   takes linear claims: per claim the 64 lane values are `sum_T c_T s_{j,T}` over its pieces (the
   bit axis is never cut, so every piece of a claim shares its six in-word coordinates), and the
   word-round weight accumulates `c_T eq(pi_T(z)_hi, .)` over each piece's words in one parallel
   pass for all pieces (the prototype's split claims pay a thread dispatch per piece claim, see 3).
   For `sem_vm` the trace shape carries the activation counts, the arena's word count and the hash
   count instead of their logs (transparent mode; hiding mode per 2.5). Expected: Merkle-shaped
   proofs commit, batch and open half the table and lose 14-24% of their opening bytes; tree-shaped
   proofs change nothing until 2.
2. **The row-interleaved first stage of `BinPcs`** (2.3 (a)), with lane O, after O's fused
   sum-check lands: the one constraint it puts on that work is that the first `k = f0` rounds bind
   the top `k` word variables. Expected: the commit pays for the live rows only and encodes them
   with fewer layers (0.35-0.41 of today's commit on the tree, about 0.7 of the tiled commit on
   Merkle, proxy), the opening's first-stage code folds touch `L` rows, and the stage-0 fibers
   shrink by `L / 2^k`.
3. **The hiding slab**: sparse blinding pieces and a dense ZK-Ligero message (2.5), with tiles at
   public granularity. Expected 3.7-5.9x less hiding data.
4. Zero-valid padding (2.4) only if the coprocessors' work on padding instances becomes the cost
   to cut; broadcast padding already removes it from the commitment.
5. leanXMSS's table is not a slab layout: `dsig-keccak-gkr::prove_committed_with` (lane K's)
   commits `Input || Output` and opens its two boundary claims and the wiring claim with
   `pcs::open` directly. The same pieces (25 of 32 words a row, the permutations by their count,
   one `Keccak-f(0)` instance broadcast) apply there once the claims are linear; at most sizes
   that needs the row commitment of item 2 to pay (data 57%).

## 5. Lean

As planned in phase 1; what was built is section 7.3.

* `Dsig/Spine/ClaimBatch.lean` (spec-locked; relock with `scripts/check_lean_spec_lock.py
  --lock`): a claim becomes `(List (R × List R)) × R`, holding when
  `sum_k c_k mle z_k m = v`; `batchWeight` is `sum_i eta^i sum_k c_ik eqCube z_ik`;
  `mle_batchWeight`, `batchSum_eq_rlc` and `claim_batch_sound` restate with the same proofs (the
  weight is still linear in the claims). The falsifiers carry over; one more: a linear claim
  whose coefficients are dropped (all `c_k = 1`) accepts a wrong value on a concrete table.
* A new `Dsig/Spine/Tiling.lean`: covers and pieces, the tiled view of a segment, the identity
  `mle z (tiledView W) = sum_T weight_T z * mle (pi_T z) W` (by `mle_lift` and the product
  structure of `eqCube` over disjoint coordinate blocks), `prefix` with
  `sum_{l < n} eqCube z (lsbBits l) = prefix z n`, and teeth: a copy piece weighted by `prefix`
  instead of `1 + prefix` gives a wrong value; two overlapping pieces double an entry (which is
  why the canonical pieces are disjoint for the honest prover's completeness, not for soundness).
* The composition (`spine_sound`) is stated on the logical views: the coprocessors' contracts
  are about `P`, the slab proves linear claims on `W`, the tiling identity joins them.
* For 2.3 (a), lane O's opening model as described there.
* For 2.5, `ZkSpine.lean`'s `JointSpans` with the region of a segment-blinded claim being its
  blinding piece.

## 6. What I could not settle

* The commit cost of 2.3 (a) is a proxy (one row committed with `pcs::commit`, times the live
  rows), not the real encoder, which would encode the rows in one parallel pass and hash one
  leaf per position across them; lane O's FFT work is moving the baseline under it. The
  opening's share (the first stage's code folds) is not measured separately.
* Whether the opening's sum-check work should also follow `D`: with the row variables bound
  first it stays at `2^m`. A low-variables-first order would let every round skip the zero tail
  but forbids the row code. Which costs more depends on `R` and on O's fused sum-check.
* (Settled in phase 2.) A linear-claim batch pays a per-term setup (two `eq` tables of at most
  `2^10` entries) that shows at one thread on the tree, whose 87-108 pieces give a few hundred
  terms: 30.2 -> 33.3 ms at `tree 10` (section 7.6).
* The hiding numbers are sizes, not times; the blinding-piece size per claim (`c`) needs the span
  check on real points.

## 7. Phase 2: tiling in the slab (built, `6c2cd5ec`)

Recommendation 1 of section 4, as built. Tags as in the header.

### 7.1 What the slab commits

* **Axes.** `Layout::tiled(&[(name, &[Axis])])` takes each segment as axes above the 64 bits of a
  word, least significant first: `Axis { vars, live, pad }`, `pad` `Zero` (unused words, ports,
  state rows, the arena's tail) or `Repeat` (entries past `live` are copies of entry `live`, the
  padding instance). `Layout::new(&[(name, vars)])` is the special case of one whole axis per
  segment.
* **Pieces.** Each axis that is not whole is cut by the binary digits of `live` into aligned blocks
  at the canonical offsets, plus one copy cover for a `Repeat` axis; a segment's pieces are the
  products of its axes' covers, packed like segments into the committed table (`committed_vars`,
  `committed_words`). Both sides derive them from the axes; nothing about them is sent.
* **The logical table** is what the coprocessors read (`Bits`) and claim on, unchanged in shape.
  It is the tiled view of the committed table: a covered position reads its piece, and every
  other position (zero padding, the table past the last segment) reads zero. The prover checks
  that the logical table it was given is that view (`Layout::committed_table`, which refuses set
  padding or a padding lane that is not the padding instance: `SlabError::Padding`), so the
  coprocessors' claims are claims on the committed data.
* **Claims.** `Layout::terms(z)` turns a logical claim into the linear claim
  `sum_T c_T(z) W~(pi_T(z) ++ sel_T)`; `c_T` is `eq(z_top, sel_s)` (the segment the claim is
  lifted from) times `eq(z_a[free..], offset >> free)` per block axis and `1 + prefix(z_a, live)`
  per copy axis, `prefix` by an `O(vars)` recursion (`prefix_eq`).
* **No cut axis, no change.** A layout whose axes are all whole commits its logical table as is
  and a claim is its own single term, so every slab user other than `sem_vm` produces the same
  bytes as before (the batch's streamed prover is checked against the dense protocol on the
  identity view).
* **The opening** batches whenever there are two claims or more or the layout is tiled, so the
  `BinPcs` (or OuterLab71) opening proves one plain claim on the committed table.

### 7.2 The claim batch takes linear claims

* A `Term` is `coef * <m, w>` with `w(u, y) = prod_j lane_j[u_j] * eq(point, y)`: the six in-word
  variables in product form, one pair per variable (`eq` is `(1 + z_j, z_j)`; a word view is
  `(1, X^(2^j))`, which batches unchanged, test `word_view_terms_batch_like_bit_claims`), the word
  variables by an `eq` point. The verifier's weight is the product formula (`Term::weight_at`).
* The batch absorbs the claims as the coprocessors made them, `(z, v)`, and expands them through
  a public `ClaimView` (`Identity`, or the `Layout` bound with the commitment), so a tiled claim
  costs the transcript what a plain one did.
* Prover: one parallel pass gives every term's 64 lane values over its support (the aligned block
  its Boolean tail selects); the terms of a claim share one 64-entry weight table in the six
  in-word rounds; one pass builds `K'`, one `M`; each word round folds both tables and computes
  the next message in one pass. A batch is about 12 pool dispatches; the old one was about 55
  (two per claim, three per word round above the parallel threshold).

### 7.3 Lean

* `Dsig.Spine.ClaimBatch` (relocked): a claim is `LinClaim R = List (R × Weight R) × R`, a weight
  a list of pairs (`weightCube`, `weightPt`, `wval`); `claim_batch_sound` keeps its statement and
  bound `((K - 1)|S| + |S| 2n) |S|^n / |S|` for linear claims; `ofClaim_holds` embeds a plain
  claim (`wval_eqPairs`: `eq`'s pairs give the multilinear extension). Falsifiers: the moved value
  and the late values as before, and `falsifier_dropped_coefficients` (a two-term claim whose
  coefficients are dropped is false; a non-`eq` pair is a claim too).
* `Dsig.Spine.Tiling` (new, locked): `Cover.block f s` / `Cover.rep live`, a piece as one cover
  per axis; `mle_pieceAt` (one piece's extension is `pieceWeight · src~(piecePoint)`),
  `mle_tiledView` and `tiled_claim_iff` (a claim on the logical segment is the linear claim of
  its pieces on `W`, the claim batch's `LinClaim` with `eq` pairs). `eqAt` and `prefixW` are the
  verifier's recursions; `mle_eqInd`, `mle_lt`, `mle_ge` show they extend `[x = k]`, `[x < n]`,
  `[x >= n]`. `instance_wf` / `instance_identity`: a 1-bit word by 3 live lanes of 4, its three
  canonical pieces in an 8-entry `W`, the hypotheses met and the identity at a point over `Int`.
  Teeth: `tooth_misplaced_piece` (the lane-2 piece read at offset 2) and `tooth_copy_weight`
  (the copy weighted by `prefix`) give values that are not the logical segment's.
* Not modeled: the layout's segment selector factor (a lifted claim's `eq(z_top, sel_s)` is
  `mle_lift`, `Dsig.Spine.Batch`), and the composition of the coprocessors' contracts with the
  tiled view, which is `tiled_claim_iff` applied claim by claim.

### 7.4 Users

* `sem_vm` (transparent and OuterLab71): the trace shape carries `SemTileCounts` (exact activations,
  arena words, hash count), bound in the statement and checked against the powers of two; the
  hiding shape carries none (the oblivious envelopes still produce identical shapes, scenarios 7
  and 8). `build_plain_layout` cuts a region as words (`word_count` of `2^wv`) by lanes
  (activations, the padding lane repeated), a pointer segment as ports by the host's lanes, the
  sponge as 25 of 32 words by hashes (the zero-message instance repeated) by the two halves, the
  arena by its words; the entry, the multiplier and the OuterLab71 pad are whole. Lane R's field rows
  sit inside `word_count`, so they are live data.
* The OuterLab71 slab (`dsig-compress` wrap): `SlabOuterLabParams::for_layout` sizes the committed
  table; the commit state keeps the dense table; `verify_slab_outerlab_in` takes the view.
* Every other user (`sheetpan`, `xorand`, `zktls`, `passkey`, `voleith`, `layerless_spine`'s
  hiding slab, the slab's own coprocessor tests, Twist) uses whole segments: unchanged bytes.
  `dsig-agg::leanxmss` and `batch` do not commit through the slab (the leanXMSS table is
  `dsig-keccak-gkr`'s, opened with `pcs::open` directly), so they are controls here.

### 7.5 The claim batch at eight threads

[measured, bb2: KVM guest on AMD EPYC-Milan, 32 vCPUs; `--release`, `-C target-cpu=native`;
`prove_claim_batch` alone on a synthetic table with claims lifted onto sub-cubes of `2^(n-1)` ..
`2^(n-6)` bits, as coprocessors make them; min of 5; old = `5e2edee6`'s batch, new = this one,
built from one tree]

| table, claims | old, 1 thread | old, 8 threads | new, 1 thread | new, 8 threads |
|---|---|---|---|---|
| `2^23`, 18 | 23.9 ms | 48.9 ms | 24.7 ms | 25.2 ms |
| `2^24`, 14 | 44.9 ms | 72.9 ms | 42.7 ms | 38.0 ms |
| `2^26`, 19 | 199.1 ms | 243.3 ms | 198.8 ms | 96.3 ms |
| `2^27`, 13 | 324.8 ms | 372.1 ms | 314.3 ms | 130.6 ms |

Why the old one got slower with threads: on this guest an empty eight-thread dispatch costs
71-94 us back to back and 125-180 us after 200 us of serial work [measured, the same `par` in
both builds], and the old batch made about 55 of them (two passes per claim, each a dispatch
over the whole table that skipped the blocks off its support; three per word round above the
parallel threshold), and allocated a fresh pair of tables for every word round, touched first
inside the parallel fold. The new batch makes about 12 dispatches and allocates the round
buffers once.

Whole-process counts for the bench (table generation, the batch five times, and 1,000 empty
dispatches; `perf stat`, 8 threads) agree for the larger table: at `2^27` the old build takes
16,024 page faults and 13,712 context switches, the new one 7,311 and 9,703; at `2^23`, where
the table generation dominates, 8,776 / 11,810 against 9,352 / 11,125 [measured, one run each].

### 7.6 Before and after

[measured, bb2 (KVM guest on AMD EPYC-Milan, 32 vCPUs); `--release`, `-C target-cpu=native`;
`DSIG_THREADS` 1 or 8; `sem_vm_bus_profile` with `DSIG_SLAB_TRACE=1 DSIG_PCS_TRACE=1`. Before
and after are built back to back from one tree state (the shared tree at `6c2cd5ec`'s parent with
lanes K, O and R's work in it), differing only by this change, and run alternately. Commit and
claim batch: min of 6 runs over two sessions; opening and total: min of 3 with the PCS trace; verify:
median of 6. Load average 0.6-3.7. The plan rows are the shipped ones, with grinding; since a
proof is deterministic, its nonce search costs the same in every run and differs between the two
sides by luck alone, so it is shown apart ("grind", with the row's bits) and left out of "open"
and "prove".]

Bits and bytes (identical in every run):

| workload | committed table | proof, `Classical128` | opening | proof, `Qrom128` | opening |
|---|---|---|---|---|---|
| `tree 10` | `2^24 -> 2^24` | 312,000 -> 308,928 | 284,724 -> 281,612 | 400,238 -> 401,442 | 372,962 -> 374,126 |
| `tree 13` | `2^27 -> 2^27` | 477,062 -> 469,452 | 446,066 -> 438,416 | 645,504 -> 640,654 | 614,508 -> 609,618 |
| `merkle 512` | `2^23 -> 2^22` | 370,856 -> 329,920 (-11.0%) | 245,944 -> 204,984 (-16.7%) | 435,744 -> 365,540 (-16.1%) | 310,832 -> 240,604 (-22.6%) |
| `merkle 4096` | `2^26 -> 2^25` | 524,438 -> 470,042 (-10.4%) | 388,366 -> 333,946 (-14.0%) | 659,004 -> 582,792 (-11.6%) | 522,932 -> 446,696 (-14.6%) |

The tree's bytes move by query sampling (the table is the same size); the transparent shape adds
`8 (regions + 2)` bytes of counts.

Times in ms, `Classical128`:

| workload | threads | commit | claim batch | open | prove | verify | grind (bits) |
|---|---|---|---|---|---|---|---|
| `tree 10` | 1 | 55.1 -> 54.1 | 30.2 -> 33.3 | 73.9 -> 77.1 | 271.6 -> 273.4 | 2.3 -> 2.6 | 7.5 -> 243.6 (18) |
| `tree 13` | 1 | 431.9 -> 428.8 | 258.9 -> 245.6 | 584.2 -> 584.6 | 2159.2 -> 2141.0 | 3.1 -> 3.5 | 219.8 -> 114.7 (22) |
| `merkle 512` | 1 | 16.1 -> 12.0 | 18.2 -> 11.2 | 24.9 -> 13.1 | 237.3 -> 228.1 | 4.8 -> 4.7 | 329.9 -> 24.8 (20 -> 18) |
| `merkle 4096` | 1 | 219.4 -> 194.9 | 152.8 -> 85.4 | 304.4 -> 230.8 | 1791.8 -> 1621.0 | 5.6 -> 6.2 | 683.7 -> 9.3 (22 -> 18) |
| `tree 10` | 8 | 30.9 -> 34.8 | 38.9 -> 23.8 | 57.8 -> 56.4 | 261.2 -> 259.1 | 5.8 -> 6.4 | 3.9 -> 48.6 (18) |
| `tree 13` | 8 | 168.5 -> 169.3 | 236.0 -> 130.0 | 220.7 -> 204.0 | 1354.0 -> 1155.2 | 5.7 -> 8.6 | 31.8 -> 16.2 (22) |
| `merkle 512` | 8 | 16.0 -> 7.3 | 27.5 -> 8.5 | 22.8 -> 13.5 | 323.9 -> 279.6 | 4.9 -> 4.8 | 61.6 -> 9.9 (20 -> 18) |
| `merkle 4096` | 8 | 99.6 -> 89.0 | 177.9 -> 50.7 | 159.9 -> 119.6 | 1362.4 -> 1216.7 | 13.9 -> 17.0 | 115.0 -> 3.3 (22 -> 18) |

Times in ms, `Qrom128`:

| workload | threads | commit | claim batch | open | prove | verify | grind (bits) |
|---|---|---|---|---|---|---|---|
| `tree 10` | 1 | 54.9 -> 55.3 | 30.0 -> 33.2 | 73.2 -> 76.9 | 267.9 -> 275.9 | 2.6 -> 3.0 | 3.0 -> 33.5 (18) |
| `tree 13` | 1 | 429.4 -> 430.0 | 260.5 -> 244.7 | 593.3 -> 588.1 | 2159.5 -> 2134.9 | 3.8 -> 4.2 | 574.5 -> 621.8 (22) |
| `merkle 512` | 1 | 27.5 -> 15.0 | 18.2 -> 11.2 | 36.9 -> 16.5 | 258.3 -> 221.1 | 5.3 -> 5.4 | 8.4 -> 4.7 (18 -> 16) |
| `merkle 4096` | 1 | 209.8 -> 109.2 | 149.7 -> 86.6 | 295.1 -> 152.1 | 1776.9 -> 1474.9 | 6.6 -> 6.3 | 101.9 -> 27.1 (22 -> 20) |
| `tree 10` | 8 | 33.0 -> 32.7 | 37.1 -> 23.3 | 56.9 -> 57.5 | 269.6 -> 253.4 | 6.7 -> 8.1 | 1.8 -> 13.3 (18) |
| `tree 13` | 8 | 161.1 -> 165.6 | 252.2 -> 116.9 | 252.7 -> 212.5 | 1317.1 -> 1177.2 | 9.4 -> 10.4 | 85.1 -> 89.9 (22) |
| `merkle 512` | 8 | 20.8 -> 14.7 | 30.5 -> 8.6 | 34.0 -> 15.4 | 342.7 -> 292.4 | 7.3 -> 5.5 | 3.8 -> 2.6 (18 -> 16) |
| `merkle 4096` | 8 | 94.9 -> 56.8 | 186.3 -> 46.0 | 151.4 -> 88.5 | 1393.6 -> 1132.7 | 16.9 -> 17.2 | 28.0 -> 10.2 (22 -> 20) |

* **Merkle.** The committed table halves, the claim batch takes 0.25-0.62 of its old time, the
  opening (without grinding) 0.45-0.76, and the whole proof 0.81-0.96 (the coprocessors, which run
  over the logical table, are most of it). The commit halves at `Qrom128` but at `Classical128`
  `merkle 4096` falls only 11% (219.4 -> 194.9 ms): the plan row at `2^25` is rate 1/16 and the
  one at `2^26` rate 1/8, so the codeword is `2^29` symbols either way. That is the plan table's
  choice (it buys proof bytes), not tiling's. The rows' grinding falls with the table (22 -> 18
  bits at `Classical128`, 20 -> 18 at `merkle 512`): 16x and 4x fewer expected hashes, whatever
  one transcript's luck.
* **Tree.** Nothing shrinks; tiling costs the copy (`tile`: 1.3-2.2 ms at `tree 10`, 5.5-7.0 ms
  at `tree 13`, in the commit column's run but not in it) and, at one thread, about 3 ms of claim
  batch at `tree 10` (a few hundred terms' setup). At eight threads the new batch is 0.29-0.63
  of the old on every workload.
* **Verify** grows 0.3-0.6 ms at one thread (the verifier expands each claim into its terms).
  At eight threads it is two to three times the one-thread time on both sides and swings by run
  (13.8-18.1 ms before at `merkle 4096`, with an occasional 5.7): the pool's dispatch cost on this
  guest, in verifier code this change does not touch.
* **Control** (the same builds): `dsig-agg`'s `bench_leanxmss 700` does not commit through the
  slab or use the claim batch; its proofs are byte-identical (705,680 and 912,740 B) and its times
  agree within 1-4% (`Classical128`, one thread: 14,698.5 -> 15,303.4 ms; eight: 3,508.5 ->
  3,453.0 ms; min of 3), which is the noise of these runs.

### 7.7 Open

* The tree workloads need the row-interleaved first stage (section 2.3 (a), recommendation 2),
  which is lane O's `pcs.rs` and opening model; its constraint on O's fused sum-check (the first
  `k` rounds bind the top word variables) stands.
* The hiding slab is unchanged: a tiled layout given to `ZkSlabProver` commits its logical table
  as is (section 2.5, recommendation 3).
* The batch's per-term setup could share `eq` prefixes between the pieces of one claim (they take
  the same coordinates of `z` in the same order); worth it only if the tree's one-thread batch
  matters before the row commitment lands.
* A coprocessor that reads its segment's padding (none does today) must now find the padding
  instance or zeros there; `committed_table` refuses a table that does not.

### 7.8 Segments of several parts (2026-12-12, lane `lane-structure-2`)

A segment whose data is not one product of prefixes is a list of *parts*
(`Layout::tiled_parts`), each its own split of the segment's variables into axes; the segment's
pieces are its parts' pieces, and a position no part covers reads zero. An axis may hold data in
one entry only (`Pad::Only`, the cover `Block { free: 0, offset }`), which puts a part's lower axes
in an aligned block. The first user is a `sem_vm` region with field rows: its lane is a body of
words and, further up, an aligned block of eight-word slots of which five limbs and a prefix of
the slots are used, so it is the parts `[words by the body, lanes]` and
`[5 of 8 limbs, live slots, the block's index, lanes]` (`structure.md` 4.5, with the numbers).

* Parts must be shown disjoint, or the layout is refused (`LayoutError::Parts`): they agree on a
  run of upper axes and, below it, lie in disjoint ranges of entries. Disjointness is the honest
  prover's completeness (a position in two pieces reads their sum), not soundness.
* The descriptor of a segment of one part is unchanged; several parts are an all-ones count, the
  number of parts and each part's axes. `committed_table` checks a logical table against the
  parts (`conforms_parts`): a word no part covers is zero, a padding lane's word is the padding
  instance's.
* Lean: no statement changes. `mle_tiledView` takes any list of pieces, each with its own axes,
  and `Pad::Only` is `Cover.block 0 e`. Added: `partsPieces` (a lane of 8 words: a body of 3, and
  two slots of two words in the upper half of which the first word is live),
  `parts_instance_wf`, `parts_instance_identity`, `parts_uncovered_zero` (the gap and the slots'
  second words read zero for every committed table), and the teeth `tooth_wrong_block` (the slot
  part read as the lane's other block) and `tooth_parts_meet` (a word in two pieces reads the sum
  of two committed entries).
