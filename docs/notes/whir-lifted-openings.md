# Lifted WHIR openings

`dsig_whir::lift` opens a committed table without encoding or hashing anything of the table's
size during the opening. It is LiftWHIR (Zhang, Zhang, Wei, Qin and Deng,
[ePrint 2026/1561](https://eprint.iacr.org/2026/1561)) over `dsig-whir`'s field
(`F_p`, `p = 2^61 - 2^54 + 1`, challenges in the degree-5 extension `E`), codes and rounds.

[Rust](../../dsig-v2/crates/dsig-whir/src/lift.rs) ·
[Lean reduction](../../dsig-v2/lean/Dsig/Crypto/LiftWhirSound.lean) ·
[Lean plan check](../../dsig-v2/lean/Dsig/ConcreteSecurity/WhirLift.lean) ·
[bench](../../dsig-v2/crates/dsig-whir/examples/lift_bench.rs)

## What changes

A plain opening of a `2^n` table folds the committed codeword once and then encodes and hashes
the folded polynomial on a domain that is still several times the table. That second oracle is
most of the opening's time.

A lifted commitment splits the table into `m = 8` rows by its three high variables. Each row
is a polynomial of `k = 2^(n-3)` coefficients, encoded alone. One Merkle tree covers all rows:
a leaf holds, for one folding position, the `2^2` values of every row, 32 base-field values.
After the root, out-of-domain points `α` are drawn from it and the commitment carries the
rows' values `c_i = P_i(α)` there.

To open at `z = (z_lo, z_hi)`:

1. the prover sends the rows' values `v_i = U_i(z_lo)`, and the verifier checks
   `sum_i eq(z_hi, i) v_i = y`;
2. the verifier draws `r` in `E^8`. The combined row `U_r = sum_i r_i U_i` costs one pass over
   the table, and its codeword is the same combination of the committed rows, so the verifier
   computes any position of it from an opened leaf;
3. WHIR runs on that word of dimension `k`, from its first sumcheck, on the claims
   `U_r(z_lo) = <r, v>` and `U_r(α) = <r, c>` combined by powers of a challenge.

At `n = 20` the oracle a plain opening encodes and hashes after its first fold is a polynomial
of `2^15` extension coefficients on `2^23` points; the lifted opening's is `2^15` coefficients
on `2^20` points. Both commitments encode `2^24` base-field cells, the lifted one in 8 shorter
transforms. A commitment is not blinded, and
is opened by reference any number of times: fixed and preprocessed columns, and batches of
claims on one commitment (the rows' values are sent per claim; the rounds are shared).

## Soundness accounting

Plans are sized under the proven regimes only: `JohnsonLinear` (Dao, Kominers and Thaler,
ePrint 2026/2056, Theorem 5.12, machine-checked in ArkLib) and unique decoding, with the
round-by-round floor of `[CDHZ25]` for 128 QROM bits at `2^64` queries. The paper's own tables
use a capacity conjecture (its Conjecture 2.4); nothing here does.

With `l` the list size of round 0 (the Johnson bound, which holds for interleaved words
unchanged), `err*` the mutual correlated agreement error of a line, `s` out-of-domain points
and `K` claims, the terms a lifted plan adds to or reads differently from a plain one are:

| Challenge | Term | In `schedule.rs` | Lean count |
|:--|:--|:--|:--|
| out-of-domain points `α` | `C(l, 2) ((k-1) / \|E\|)^s` | `OutOfDomain`, round 0 | `deepBad_count_le` |
| row challenge `r` | `(m-1) err* + (l+1) / \|E\|` | `Lift` | `notMutual_count_le`, `rowBad_count_le` |
| combining challenge | `l (K + s) / \|E\|` | `Combine` | `gammaBad_count_le` |

The points are drawn from all of `E`, so the first term has `|E|` where the paper, which
excludes the domain, has `|E| - N`. The row term enters the search for round 0's radius
(`choose_round`): a plain plan's radius is chosen against a single line and misses the row term
by `log2 (m - 1)` bits, so a plain plan is refused as a lifted one, in Rust (`check_canonical`)
and in Lean (`plain_plan_is_not_a_lifted_plan`).

`Dsig.Crypto.LiftWhir.lift_sound_pinned` is the reduction: outside the counted sets, a
polynomial within the agreement of the combined word that meets the combined claims is the
combination of the one candidate that has the commitment's out-of-domain values, and that
candidate's rows have the values the prover sent. Two facts enter it as hypotheses in the form
their own theorems have: the candidate list is complete (its size is the Johnson bound), and a
line has at most `e` exceptional coefficients.
`Dsig.ConcreteSecurity.Whir.liftedPlans_checked` evaluates every term of every shipped plan in
exact arithmetic against the budget: one plan for each table of `2^10` to `2^30` cells
(`dsig_whir::plans::LIFT_PLANS`), the three measured below among them. A test of the crate
holds its table to the rows Lean checks.

## Plans

`LiftParams::new(n)` reads its plan from a table, as the plain plans are read; `plan_table lift`
writes the table and the Lean rows from the search `LiftParams::optimized`. All 21 plans are
`JohnsonLinear`. Rows are at rate 1/16 up to `2^21` cells and at 1/4 above, the plain plans'
policy, so a commitment's rows take the memory a plain codeword of the table takes (`2^30`:
rate 1/2). `2^10` and `2^11` have rows of 128 and 256 coefficients at rate 1/2 and read every
leaf. A table smaller than `2^10` cells has no plan; the two users below lay it in `2^10`.

## Where it is used

A lifted commitment is not blinded and is opened by reference, so it fits a table that is
published once and opened for every proof. Both places in the tree that held a plain
commitment for that (`ProverState::open_transparent`) hold a lifted one now:

* `dsig_projection::folded::FoldedCheckpoint`, a group of published matrices laid in one table
  and opened once for a batch of projections; `dreggference-moe-verify`'s receipts carry its
  proofs. The 32-byte digest a verifier pins covers the root and the rows' out-of-domain values.
* `bonsai_model::four_russians_sumcheck::whir::WhirModelCheckpoint`, a checkpoint's joint weight
  table, opened once for a prefill block.

Their claims are on slots of the table: the high coordinates of a point are bits. A row's value
is its coefficients against the point's monomials, and the opening visits only the nonzero ones
(`mono_entries`), so a claim costs its slot's size times `2^ones` for every row, not the table's.

A group of the shape of one Qwen MoE layer (`segmented_release qwen-group`: a router and eight
active experts' three matrices each, 25 matrices, 38,010,880 weights, a table of `2^26` cells,
one batch of 25 projections), on one isolated core as below, one run each:

| | Plain | Lifted | |
|:--|--:|--:|--:|
| Commit the group | 30.09 s | 34.62 s | 1.15× |
| Prove the batch (its sum-checks and the opening) | 82.60 s | 28.10 s | 2.94× faster |
| Decode and verify | 14.80 ms | 15.63 ms | 1.06× |
| Proof | 627,864 B | 716,812 B | 1.14× |
| of which the opening | 592,298 B | 680,918 B | |
| Peak memory | 5.79 GiB | 4.47 GiB | 1.32 GiB less |
| Instructions, user, the whole run | 1,643.8 G | 801.7 G | |

The last proof before Solana (`dsig-lastproof`) is not a user and needs none of this: it is over
another field with its own code, and that code is already committed as rows, 64 to a leaf, with
the circuit's ten words encoded once a key (`SolanaLift.LastProof.Plan`: "WHIR on interleaved
words").

## Measurements

One commitment and one opening at one point, without blinding, 128 QROM bits at `2^64` queries,
16 bits of proof of work per query challenge. Plain is the shipped plan `WhirParams::new(n, false)`;
lifted is `LiftParams::new(n)`, 8 rows and first fold 2. The binary is
`cargo build --profile measure -p dsig-whir --example lift_bench` (sha256 `4c066b1cf8b880be…`,
built on hbox from the tree of this note's commit).

| n | Scheme | Plan: domains `2^`, folds, queries | Out-of-domain points | Round-by-round bits (floor 264.35) |
|--:|:--|:--|--:|--:|
| 16 | plain | [20,19], [5,3], [126,63] | 1 | 264.39 |
| 16 | lifted | [17,16], [2,3], [126,100] | 1 | 264.39 |
| 18 | plain | [22,21,20], [5,3,2], [127,64,51] | 1 | 264.35 |
| 18 | lifted | [19,18,17], [2,3,2], [127,101,72] | 1 | 264.44 |
| 20 | plain | [24,23,22], [5,3,4], [128,64,52] | 1 | 264.40 |
| 20 | lifted | [21,20,19], [2,3,4], [128,101,72] | 1 | 264.45 |

All six plans are `JohnsonLinear` at initial rate 1/16.

### One isolated core

persvati (Ryzen AI 9 HX PRO 370), one Zen 5 core held at 4.0 GHz by `bench-mode exec --cpu 2`,
`DSIG_THREADS=1`, 2026-12-23. Times are the least of 9 runs in milliseconds; the median of every
phase is within 0.3% of its least, except the lifted commitment at `n = 20` (1.4%).

| n | Scheme | Commit | Open | Verify | Proof bytes | Commitment bytes |
|--:|:--|--:|--:|--:|--:|--:|
| 16 | plain | 71.21 | 135.08 | 2.380 | 134,384 | 51 |
| 16 | lifted | 66.58 | 29.82 | 2.523 | 144,484 | 374 |
| 18 | plain | 320.69 | 748.40 | 3.116 | 193,540 | 51 |
| 18 | lifted | 304.98 | 166.99 | 3.491 | 210,994 | 374 |
| 20 | plain | 1,393.01 | 3,032.91 | 3.338 | 240,736 | 51 |
| 20 | lifted | 1,514.71 | 576.79 | 3.764 | 267,820 | 374 |

| n | Open, plain / lifted | Commit + open, plain / lifted | Commit, lifted / plain | Verify, lifted / plain | Proof bytes, lifted / plain |
|--:|--:|--:|--:|--:|--:|
| 16 | 4.53× | 2.14× | 0.93× | 1.06× | 1.075× |
| 18 | 4.48× | 2.27× | 0.95× | 1.12× | 1.090× |
| 20 | 5.26× | 2.12× | 1.09× | 1.13× | 1.112× |

User-space instructions of the opening alone (`perf stat -e instructions:u` of a process that
commits and opens, less one that only commits; both include the same set-up):

| n | Plain | Lifted | Plain / lifted |
|--:|--:|--:|--:|
| 16 | 2,236,459,586 | 457,855,686 | 4.88× |
| 18 | 13,198,654,773 | 2,627,554,727 | 5.02× |
| 20 | 54,133,210,744 | 10,137,332,364 | 5.34× |

The commitment carries the rows' 8 values at its one out-of-domain point (320 bytes) beside
the root. The first round costs the same bytes in both schemes: a leaf holds 32 base values
either way (a fold of 5, or 8 rows folded by 2) and the query counts are equal. The proof grows
in the later rounds: after a fold of 2 the second code has rate `2^-5` where the plain plan's,
after a fold of 5, has `2^-8`, so those rounds take 101 and 72 queries for 64 and 52. The 8 row
values add 320 bytes per claim.

### Larger tables

The same core and binary profile, `lift_bench --reps 3 22 24` and `--reps 2 26`, least in
milliseconds (every median within 2% of its least). From `2^22` cells both schemes commit at
rate 1/4.

| n | Scheme | Commit | Open | Verify | Proof bytes |
|--:|:--|--:|--:|--:|--:|
| 22 | plain | 1,615.66 | 5,077.78 | 6.540 | 392,680 |
| 22 | lifted | 1,839.02 | 1,020.15 | 7.423 | 459,154 |
| 24 | plain | 6,869.14 | 22,615.98 | 7.412 | 486,796 |
| 24 | lifted | 8,013.99 | 4,175.74 | 7.815 | 563,068 |
| 26 | plain | 28,185.68 | 79,416.57 | 8.360 | 592,548 |
| 26 | lifted | 33,516.24 | 18,631.48 | 8.980 | 664,208 |

| n | Open, plain / lifted | Commit + open, plain / lifted | Commit, lifted / plain | Proof bytes, lifted / plain |
|--:|--:|--:|--:|--:|
| 22 | 4.98× | 2.34× | 1.14× | 1.169× |
| 24 | 5.42× | 2.42× | 1.17× | 1.157× |
| 26 | 4.26× | 2.06× | 1.19× | 1.121× |

The lifted commitment is the slower one at these sizes, and the difference is one pass. By
`perf record` at `2^24` (8.12 s lifted, 6.90 s plain): the transforms are 3.84 s lifted and
4.36 s plain, and moving the rows' symbols into the leaves is 1.43 s lifted, where the plain
codeword's reordering is too small to show. A leaf takes four symbols from each of eight
codewords at a bit-reversed place, one cache miss each, 16.8 million of them at this size; the
plain code has fibers of 32. A reordering that stays in cache would take most of it back; it is not written.

### hbox

hbox (i9-12900), the box the binary was built on, 2026-12-23, with other lanes' builds running
throughout (load 33 to 82 on 24 threads), so these are not bench-box numbers: least of 31 runs
in milliseconds, and the least-of-7 of an earlier pass where it differs most.

| n | Threads | Plain commit | Lifted commit | Plain open | Lifted open | Open, plain / lifted |
|--:|--:|--:|--:|--:|--:|--:|
| 16 | 1 | 121.66 | 122.36 | 262.79 | 80.40 (53.52 in the first pass) | 3.27× (5.24×) |
| 18 | 1 | 490.60 | 378.19 | 875.36 | 237.39 | 3.69× |
| 20 | 1 | 1,916.89 | 3,076.83 | 6,664.95 | 1,217.01 | 5.48× |
| 16 | 8 | 132.92 | 107.82 | 295.68 | 66.02 | 4.48× |
| 18 | 8 | 440.08 | 476.09 | 1,411.84 | 387.03 | 3.65× |
| 20 | 8 | 1,240.19 | 2,071.10 | 4,578.50 | 885.73 | 5.17× |

The `n = 20`, 8-thread row is from the first pass (7 runs). Verification measured between 3.5
and 13 ms for both schemes there, with no stable order. Proof and commitment bytes are those of
the table above.

Reproduce: `lift_bench --reps R 16 18 20` for the times, `lift_bench --only PHASE n` under
`perf stat` for the counts.
