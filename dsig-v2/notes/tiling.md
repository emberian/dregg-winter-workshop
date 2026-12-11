# Tiling: pay for the bits we use

2026-12-11, lane T, phase 1 (measure, design, prototype; no change to the slab or the PCS).
Tags: **[exact]** counted from the assembled tables (`panzk/crates/panzk-zkvm/examples/sem_vm_tiling.rs`)
or from a layout formula read in the code; **[measured]** with the machine, threads and runs
stated; **[est]** a model, not built. The prototype is the example above; run it with
`cargo run --profile test -p panzk-zkvm --example sem_vm_tiling [tree|merkle] [sizes] [bench [nogrind] [runs=N]] [qrom]`.

## 0. Summary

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
  opening bytes at `Classical128` fall 20% and 14% on Merkle (`expected_proof_bytes`), and the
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
* proof: the plan row's opening for one claim (`BinPcsParams::expected_proof_bytes`), about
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

**What it saves** [exact sizes; opening bytes are `expected_proof_bytes` at each size plus the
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

`panzk/crates/panzk-zkvm/examples/sem_vm_tiling.rs`. For each workload it builds the plain table,
cuts every segment into canonical pieces (policy `All`: every axis by its live extent; `Instances`:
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
* How many pieces a real linear-claim batch can take before the per-piece passes show; the
  prototype's split claims pay 0.05-0.2 ms per piece claim at one thread on bb2 and about 0.5 ms
  at eight.
* The hiding numbers are sizes, not times; the blinding-piece size per claim (`c`) needs the span
  check on real points.
