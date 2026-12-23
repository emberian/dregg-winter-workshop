# Outer wrap: 2-tier `Ring71` + Outer-Committed LaBRADOR + Exact-`l_2` Tail

Status of `crates/dsig-compress` and `crates/dsig-lattice-pcs` after retiring the split ring
`Ring64` (`X^64 + 1`) from the shipped prover/verifier and cutting over in place to the field
ring `Ring71 = Z_{p61}[X] / Phi_71(X) = GF(p61^70)` with outer-committed LaBRADOR, exact-`l_2`
JL tails on every round, blinded parity bridge counts, OS CSPRNG blinders, and `OnceLock` CRS
caching.

The measurements in "Measurements" were taken on 2026-12-23 with
`cargo run --profile measure -p dsig-compress --example bench_wrap 8 9 10` on an Apple M2 Max
(8 performance and 4 efficiency cores, 12 threads). They are one machine and one run a row: the
sizes are exact, the times are not a benchmark. The `ajtai_int8` table further down is older and
says where it is from.

## The level of the lattice step

The opening is sized for a `SecurityTier` (`dsig-lattice-pcs/src/ring71.rs`), and nothing picks one
by default: a caller names it, or names the `BinTarget` of the proof being wrapped and
`dsig_compress::tier_for_target` reads it off (`Standard128` for `Classical128`, `Qrom128`,
`Qrom148` and `Common128`; `Everyday80` for `BinTarget::Everyday80` alone). The tier fixes every
rank, so a proof made at one tier does not decode or verify at the other, and the parameter
descriptor every transcript absorbs carries it.

| | `Everyday80` | `Standard128` | where the figure comes from |
|---|---|---|---|
| root-Hermite ceiling `delta_0` on every matrix | `1.0045` | `1.003409` | the tier's definition |
| least BKZ blocksize reaching it | `335` | `499` | the `[Che13]` estimate `delta(beta)`, evaluated outside Lean |
| classical Core-SVP | `97.8` bits | `145.7` bits | `0.292 beta` (`[BDGL16]` sieve) |
| quantum Core-SVP | `86.1` bits | `128.2` bits | `0.257 beta` (`[CL21]` sieve) |
| fold challenge set | `C_{28,9}`, `2^130.33` | `C_{30,11}`, `2^137.69` | `Phi71Chal.chalSplitSet_length`; `TailExtraction.chalSet30_11Card` |
| degree-2 fold error, one draw | `2^-129.33` | `2^-136.69` | `2 / |C|`: `Phi71Field.outer_lab_fold_28_9_error` for `C_{28,9}`; for `C_{30,11}` only the count is in Lean |
| fold nonces a verifier accepts | `64` | `32` | `SecurityTier::fold_max_trials` |
| degree-2 fold error a round, nonces counted | `2^-123.33` | `2^-131.69` | `LaBinius71Reduction.outerLab_fold_grind64_sound` (`< 2^-123`) and `outerLab_grind64_not_below_2_124`; `TailExtraction.standard128_chal30_11_soundness_and_op2` |
| JL projections a round | `1` (`2^-128`) | `2` (`2^-256`) | the modular JL lemma, cited (`[BS23, Lemma 2.2]`), not proved |
| union bound of a four-round `SLB1` opening | `< 2^-121` | `< 2^-128.64` | `ring71::slb_soundness_terms`; `TailExtraction.standard128_slb_union_bound` adds the `Standard128` terms |

`Everyday80` is an 80-bit-class level on every row; the wrap at that tier is not a 128-bit
construction, whatever target the proof inside it has. The union-bound row is the accounting of the
`LaBinius71` (`SLB1`) opening; no such sum is written for the `OuterLab71` opening of `wrap.rs`,
whose rounds have the same per-round terms.

## What is built

The leanXMSS aggregate (`dsig-agg::leanxmss`) is a batched `Keccak-GKR`, a wiring sumcheck, and
one `BinPcs` opening of the committed `Input || Output` bit table. `dsig-compress` keeps the
statement, the hints, the GKR, and the wiring, and replaces the table's commitment and opening
with a `Ring71` lattice commitment and opening at the tier its caller names:

| step | module | what it does | bytes at 2^8 permutations (`l1=18, l2=2`), `Standard128` / `Everyday80` |
|---|---|---|---|
| commit | `dsig-lattice-pcs::commit_bits_packed_with_mask` | 2-tier `Ring71` commitment to the bit table + `320 * 2^l2` random signed parity masks (additions only on the leaf tier) | 2.1 KiB root (`k0 = 4`) / 1.6 KiB (`k0 = 3`) |
| batch | `dsig-compress::batch` | two GKR boundary claims and the wiring claim over `GF(2^320)` become one claim via degree-2 sumcheck | 1.6 KiB |
| bridge | `dsig-compress::bridge` | blinded integer counts `c'[v][t] = c[v][t] + 2 m[v][t]` (`34`-bit signed packed) + `mask_eval` in `Ext5`; parity check in `GF(2^320)` + one linear form over `Fp61` | 5.4 KiB (`l2 = 2`) |
| open | `dsig-lattice-pcs::prove_open_linear_with_mask` | 2-tier `Ring71` PCS + 3-round outer-committed LaBRADOR + exact-`l_2` JL tail + canonical Golomb-Rice final witness, with boolean zerocheck and merged round-0 mask trace check | 70.5 KiB / 56.8 KiB |

**Outer compressed proof at 2^8 permutations (`2^20` bits):** `79.5 KiB` at `Standard128`,
`65.3 KiB` at `Everyday80`. Neither is under 64 KiB at `l2 = 2`.

One Fiat-Shamir sponge runs end-to-end. Both commitment blinder seeds and bridge masks are
sampled from the OS CSPRNG (`XofRng::from_os()`); `prove_wrapped_with_rng` is available for
deterministic tests. `WrapParams` caches expanded `OuterLab71Params` in a process-wide `OnceLock`
keyed by `(bit_vars, mask_counts, tier)`: the first setup of a size took `90` to `150 ms`, a
repeat none.

### The blinded parity bridge

A lattice commitment lives over `Fp61` while the GKR/wiring claim is `b~(r) = value` over
`GF(2^320)`. Splitting the index as `x = u + 2^l1 v` gives `b~(r) = sum_v beta_v S_v` with
`S_v = sum_u b(u, v) alpha_u`, where bit `t` of `S_v` is the parity of
`c[v][t] = #{u : b(u, v) = 1, bit t of alpha_u = 1} <= 2^l1`.

To avoid publishing raw witness Hamming weights while preserving every parity bit, the prover
samples `320 * 2^l2` uniform signed masks `m[v][t] in [-2^31, 2^31]` (`BRIDGE_MASK_BITS = 32`),
binds their balanced base-`2^b_m` digits inside the same `Ring71` root commitment `root`, and
sends the blinded counts `c'[v][t] = c[v][t] + 2 m[v][t]` (`34` signed bits each,
`c'[v][t] mod 2 == c[v][t] mod 2`). After drawing `eta` in `Ext5`, the prover sends
`mask_eval = sum_{v,t} eta^(320 v + t) m[v][t]`. The verifier:

1. checks `-2 * 2^31 <= c'[v][t] <= 2^l1 + 2 * 2^31`, recovers `S_v` from `c'[v][t] & 1`, and
   checks `sum_v beta_v S_v = value` in `GF(2^320)`;
2. reduces the bit-table claim to the single linear form
   `sum_x b(x) W(x) = sum_{v,t} eta^(320 v + t) c'[v][t] - 2 * mask_eval`;
3. checks `sum_{v,t} eta^(320 v + t) m[v][t] = mask_eval` jointly inside round 0's `JL_COPIES = 3`
   trace equations (`ExtraTrace`, zero extra wire bytes), while round 0's JL projection enforces
   `|m[v][t]| << p61 / 4` so `c + 2 m - c'` cannot wrap modulo `p61`.

`BridgeClaim::weight_at` evaluates `W~(z)` with zero full-table allocation by splitting
`u = (u_lo [7 bits], u_hi [l1 - 7 bits])`, using 64-byte cache-line-aligned byte lookup tables
with runtime-detected AVX2 `vpaddq`, 3-instruction `<= 40 p` reduction, and 8-element batched
Karatsuba `Ext5` dot products.

### Retired `Ring64`

The old split ring `R_64 = Z_{p61}[X] / (X^64 + 1) ~= Fp61^64` (64 linear slots, `2^-58.4`
single-challenge LaBRADOR fold error, zero-divisor challenge differences, and `delta_0 = 1.013`
Module-SIS break on folded tiers) has been removed from the shipped prover and verifier.
`ring64.rs`, `lab_ring64.rs`, and `challenge.rs` are compiled only under `#[cfg(test)]` to keep
the historical zero-divisor regression test executable; `labrador.rs` has been removed.

## Measurements

### Proof sizes (KiB)

"Outer" is everything replacing the `BinPcs` commitment and opening (`root + batch + bridge +
opening`), at `l2 = 2`. Every size is the exact serialized length of a `WrappedProof` that
round-trips through `WrappedProof::from_bytes` and passes `verify_wrapped`. The `BinPcs` columns
are the same permutations under `BinPcs` at `Destination::Chain`, GKR included.

| permutations | BinPcs `Qrom128` total (its opening) | BinPcs `Classical128` total (its opening) | wrap `Standard128` total | its outer | its lattice opening | `Standard128`, 12-layer GKR | wrap `Everyday80` total | its outer | its lattice opening | `Everyday80`, 12-layer GKR |
|---|---|---|---|---|---|---|---|---|---|---|
| 2^8 | 189.0 (102.4) | 172.0 (85.4) | 166.1 | 79.5 | 70.5 | 130.3 | 151.9 | 65.3 | 56.8 | 115.0 |
| 2^9 | 219.3 (130.9) | 212.7 (124.2) | 174.2 | 85.8 | 76.7 | 136.5 | 158.6 | 70.2 | 61.6 | 121.0 |
| 2^10 | 260.7 (170.4) | 247.8 (157.5) | 181.1 | 90.7 | 81.5 | 140.8 | 165.3 | 75.0 | 66.3 | 125.6 |

The 24-layer GKR transcript is `86.6`, `88.5` and `90.3 KiB` at the three sizes and the 12-layer
one `44.9`, `45.9` and `46.8 KiB`; both forms ship it beside the outer proof.

The row to set beside a 128-bit `BinPcs` opening is `Standard128`'s outer: `79.5` against `85.4 KiB`
(`Classical128`) and `102.4 KiB` (`Qrom128`) at `2^8` permutations, `90.7` against `157.5` and
`170.4 KiB` at `2^10`. The wrap saves 7% of a `Classical128` opening at the small size and 42% at
the large one. `Everyday80`'s outer is 14 to 16 KiB smaller than `Standard128`'s and is the 80-bit
class.

Where the lattice opening's bytes go at `2^8` permutations (three `OuterLab` rounds at both tiers):

| component | `Standard128` (`8 x 2048`, `k0 = 4`, `k1 = 8`) | `Everyday80` (`16 x 1024`, `k0 = 3`, `k1 = 6`) |
|---|---|---|
| opening sumcheck (`Ext5`) with the `FastBool` projection | 2.2 | 2.2 |
| row evaluations (`Ext5`) | 0.3 | 0.6 |
| outer commitment `u_v` | 2.1 | 1.6 |
| outer LaBRADOR commitments `t_msg` | 26.1 | 19.3 |
| outer LaBRADOR cross terms `h_msg` | 8.3 | 9.4 |
| exact-`l_2` JL projections + 3 trace rings a round | 8.4 | 6.5 |
| final `l_2` witness (canonical Golomb-Rice packed) | 23.1 | 17.2 |
| **lattice opening total** | **70.5** | **56.8** |

### Timings (milliseconds, 12 threads, Apple M2 Max)

`prove` is one run; `verify` is the best of five. `setup` is the first expansion of a size's
matrices (cached afterwards).

| permutations | wrap `Standard128` prove / verify | wrap `Everyday80` prove / verify | `Standard128`, 12-layer GKR | `Everyday80`, 12-layer GKR | BinPcs `Qrom128` prove / verify | BinPcs `Classical128` prove / verify |
|---|---|---|---|---|---|---|
| 2^8 | 233 / 23.9 | 124 / 14.7 | 238 / 29.7 | 181 / 24.5 | 46 / 1.8 | 38 / 1.7 |
| 2^9 | 268 / 31.0 | 211 / 23.7 | 362 / 47.8 | 248 / 34.8 | 65 / 2.4 | 60 / 2.1 |
| 2^10 | 433 / 48.3 | 297 / 33.5 | 587 / 71.3 | 433 / 60.1 | 67 / 2.0 | 69 / 1.8 |

Nearly all of the wrap's verification is the lattice opening with the bridge weight: at `2^8`
permutations, `22.5` of `23.9 ms` at `Standard128` and `14.5` of `14.7 ms` at `Everyday80`
(GKR `0.4`, bridge parity `0.1`, batch below `0.1`). A `BinPcs` opening of the same table verifies
in about `2 ms`: the wrap buys bytes with verifier time, ten to twenty-five times as much here.

What the verifier's time rests on:

1. **Streaming 4-row byte-native `JlMatrix`** (`jl.rs`): zero-allocation `136`-byte TurboSHAKE256
   tiles driven by 8-way/4-way SIMD `keccak_p12_batch` and 256-entry 4-row LUTs. `Standard128`
   runs two projections a round where `Everyday80` runs one.
2. **Harvey lazy + Shoup-precomputed `Ring71` CRT NTT** (`ring71.rs`): 4-instruction branchless
   Shoup twiddle multiplies in `[0, 4p) < 2^63`, direct bit-reversed load of the 70 nonzero
   inputs, and Shoup-precomputed `1/71` and `1/128` scalings, the constants of `Ring71CrtData.lean`.
3. **Degree-2 `S_3` (`|S_3| = p61^3 ~= 2^182.97`) JL batching** (`ring71.rs`, `fold_rel.rs`,
   `outer_lab.rs`): multiplies the 3 JL duals by independent degree-2 challenges directly in
   coefficient domain (`add_mul_deg2_acc`), at `<= 2^-182.97` batching error.
4. **L1-tiled `BridgeClaim::weight_at`** (`bridge.rs`): 64-byte-aligned byte LUTs, 3-instruction
   `<= 40 p` reduction, and 8-element unreduced Karatsuba `Ext5` dot products.

## Module-SIS ranks (`delta_0` at or under the tier's ceiling on every matrix and round)

Every inner (`k0`, `k1`, `rank_a`) and outer (`rank_o`) commitment matrix is sized by
`sis_rank_ring71_for_tier` with the canonical-embedding geometry factor `71^(1/70) < 1.0629` and a
conservative 1/16-bit integer `log2`. `params::tests::every_matrix_and_round_meets_its_tier_delta0_across_all_scales`
recomputes `delta_0` in floating point for every size `nv in 12..=28`, both tiers, and `Bit`,
masked `Bit` and `GeneralFp` columns, against `1.0045` at `Everyday80` and `1.003409` at
`Standard128`; the rows below are what it prints (rank, then `delta_0`).

`Standard128`:

| `nv` | kind / mask | shape (`m x n_col`) | `k0` | `k1` | `OuterLab` rounds (`rank_a` / `rank_o`) |
|---|---|---|---|---|---|
| 20 (`2^8` perms) | Bit, 1280 masks | `8 x 2048` | 4 (`1.0029`) | 8 (`1.0034`) | r0: 7 (`1.0034`) / 6 (`1.0030`), r1: 10 (`1.0031`) / 8 (`1.0032`), r2: 12 (`1.0034`) |
| 21 (`2^9` perms) | Bit, 1280 masks | `16 x 2048` | 4 (`1.0031`) | 9 (`1.0032`) | r0: 8 (`1.0032`) / 6 (`1.0034`), r1: 10 (`1.0034`) / 9 (`1.0031`), r2: 13 (`1.0033`) |
| 22 (`2^10` perms) | Bit, 1280 masks | `16 x 4096` | 4 (`1.0032`) | 9 (`1.0032`) | r0: 8 (`1.0032`) / 6 (`1.0034`), r1: 11 (`1.0031`) / 9 (`1.0031`), r2: 13 (`1.0034`) |
| 24 | Bit, 1280 masks | `32 x 8192` | 5 (`1.0030`) | 10 (`1.0032`) | r0: 9 / 7, r1: 11 / 9, r2: 14 (`1.0033`) |
| 26 | Bit, 1280 masks | `64 x 16384` | 5 (`1.0031`) | 10 (`1.0033`) | r0: 9 / 7, r1: 12 / 10, r2: 14 / 12, r3: 18 (`1.0033`) |
| 28 | Bit, 1280 masks | `128 x 32768` | 6 (`1.0029`) | 11 (`1.0032`) | r0: 10 / 8, r1: 13 / 10, r2: 16 / 13, r3: 19 (`1.0033`) |
| 16 | GeneralFp (6 limbs) | `8 x 128` | 9 (`1.0031`) | 15 (`1.0033`) | r0: 14 (`1.0032`) / 11 (`1.0034`), r1: 17 (`1.0032`) |
| 18 | GeneralFp (6 limbs) | `16 x 256` | 9 (`1.0033`) | 16 (`1.0033`) | r0: 15 (`1.0032`) / 12 (`1.0033`), r1: 18 (`1.0033`) |
| 20 | GeneralFp (6 limbs) | `32 x 512` | 10 (`1.0032`) | 17 (`1.0033`) | r0: 16 / 13, r1: 19 / 16, r2: 22 (`1.0034`) |
| 24 | GeneralFp (6 limbs) | `128 x 2048` | 11 (`1.0033`) | 19 (`1.0032`) | r0: 17 / 14, r1: 21 / 18, r2: 24 (`1.0034`) |

`Everyday80`:

| `nv` | kind / mask | shape (`m x n_col`) | `k0` | `k1` | `OuterLab` rounds (`rank_a` / `rank_o`) |
|---|---|---|---|---|---|
| 20 (`2^8` perms) | Bit, 1280 masks | `16 x 1024` | 3 (`1.0038`) | 6 (`1.0045`) | r0: 6 (`1.0039`) / 4 (`1.0045`), r1: 7 (`1.0044`) / 6 (`1.0042`), r2: 9 (`1.0044`) |
| 21 (`2^9` perms) | Bit, 1280 masks | `16 x 2048` | 3 (`1.0039`) | 7 (`1.0039`) | r0: 6 (`1.0039`) / 5 (`1.0036`), r1: 7 (`1.0045`) / 6 (`1.0043`), r2: 9 (`1.0045`) |
| 22 (`2^10` perms) | Bit, 1280 masks | `32 x 2048` | 3 (`1.0044`) | 7 (`1.0042`) | r0: 6 (`1.0044`) / 5 (`1.0041`), r1: 8 (`1.0043`) / 7 (`1.0040`), r2: 10 (`1.0044`) |
| 24 | Bit, 1280 masks | `32 x 8192` | 4 (`1.0035`) | 7 (`1.0043`) | r0: 7 / 5, r1: 8 / 7, r2: 10 / 9, r3: 13 (`1.0042`) |
| 26 | Bit, 1280 masks | `64 x 16384` | 4 (`1.0038`) | 8 (`1.0040`) | r0: 7 / 5, r1: 9 / 7, r2: 11 / 9, r3: 13 (`1.0044`) |
| 28 | Bit, 1280 masks | `128 x 32768` | 4 (`1.0043`) | 8 (`1.0044`) | r0: 8 / 6, r1: 10 / 8, r2: 12 / 10, r3: 14 (`1.0044`) |
| 16 | GeneralFp (6 limbs) | `8 x 128` | 7 (`1.0039`) | 11 (`1.0045`) | r0: 10 (`1.0044`) / 9 (`1.0041`), r1: 13 (`1.0042`) |
| 18 | GeneralFp (6 limbs) | `16 x 256` | 7 (`1.0042`) | 12 (`1.0043`) | r0: 11 (`1.0043`) / 9 (`1.0043`), r1: 13 (`1.0044`) |
| 20 | GeneralFp (6 limbs) | `32 x 512` | 8 (`1.0040`) | 13 (`1.0042`) | r0: 12 / 10, r1: 14 / 12, r2: 17 (`1.0042`) |
| 24 | GeneralFp (6 limbs) | `64 x 4096` | 9 (`1.0040`) | 14 (`1.0044`) | r0: 13 / 11, r1: 16 / 13, r2: 18 / 16, r3: 21 (`1.0045`) |

## Soundness and what the Lean statements say

| stage / property | bound | Lean 4 theorem, and what its statement is |
|---|---|---|
| `Ring71 = F_{p61}[X] / Phi_71(X)` is a field | 0 (no zero divisors) | `Dsig.Crypto.Phi71Field.phi71_irreducible`, `Ring71.field` |
| Split challenge set `C_{28, 9}`: size and distinctness | `C(70,28) C(42,9) 2^37 = 2^130.33` | `Dsig.Crypto.Phi71Chal.chalSplitSet_length`, `chalSplitSet_nodup` |
| `Ring71` fold, one draw | `<= 2^-130` (degree 1), `<= 2^-129` (degree 2) | `Dsig.Crypto.Phi71Field.tier_fold_28_9_error`, `outer_lab_fold_28_9_error`: a nonzero polynomial of that degree over the field vanishes on at most that fraction of `C_{28,9}` |
| `OuterLab` fold with the verifier's 64 nonces | `< 2^-123`, and not below `2^-124` | `Dsig.Crypto.LaBinius71Reduction.outerLab_fold_grind64_sound`, `outerLab_grind64_not_below_2_124`. This is `Everyday80`'s figure; the header that gave `2^-129.33` as the fold's error was quoting one draw |
| `C_{30, 11}` with 32 nonces | `2 * 32 / |C| < 2^-131` | `Dsig.Crypto.TailExtraction.standard128_chal30_11_soundness_and_op2`: an inequality between two numbers. No theorem states the fold's soundness over `C_{30,11}` as `outerLab_fold_grind64_sound` does over `C_{28,9}` |
| Multiplication by a challenge modulo `Phi_71` | `||c u||_2 <= 113 ||u||_2`, `<= 124 ||u||_2` | `Dsig.Crypto.OuterLabSound.mulPhi71_sq_le_113` (any `c` with `||c||_1 <= 46`, `||c||_2^2 <= 64`) and `mulPhi71_sq_le_124` (`<= 52`, `<= 74`): theorems about the reduction by `Phi_71`, for every such `c` and every `u` |
| Block-fold residual (Cauchy-Schwarz) | `||w||_2 <= B_out + L_tot * U_tot` | `Dsig.Crypto.TailExtraction.outer_lab_fold_residual_bound`, over `Z[X] / (X^m ± 1)` with `l_1` bounds on the challenges. The deployed bound modulo `Phi_71` (operator-norm ceiling `113` or `124`) is `OuterLabSound.multi_ring_outer_lab_sis_bound` with `mulPhi71_sq_le_113` |
| Pre-tail relaxed two-transcript binding | `||d' f - d f'||_2 <= 8 L B_ext` | `Dsig.Crypto.TailExtraction.relaxed_two_transcript_binding_bound` |
| The rank criterion | `(log2 beta)^2 <= 4 (70 kappa) log2 q log2 delta_0`, in integers | `Dsig.Crypto.TailExtraction.sisRankOk71At`: a definition. It is the inequality `sis_rank_ring71_for_tier` solves; nothing in Lean relates it to the cost of lattice reduction |
| `Everyday80` ranks | least ranks `3, 6, 5, 7, 9` | `Dsig.Crypto.TailExtraction.sis_rank_ring71_tiers_everyday80`: for the five numbers `lb8 = 280, 400, 368, 432, 496` the criterion at `delta_0 <= 1.0045` holds at those ranks and fails one lower. That the five numbers bound a proof's norms is in its comment, not its statement |
| The same five at `Standard128` | ranks `4, 8, 7, 9, 12` pass, the `Everyday80` ranks fail | `Dsig.Crypto.TailExtraction.sis_rank_ring71_tiers_standard128`: the same five `lb8` at `delta_0 <= 1.003409`. A `Standard128` proof has larger norms than those five (its challenges are larger), so these are not its ranks; the table above is |
| Whole schedules | six `Everyday80` plans pass | `Dsig.Crypto.OuterLabSound.deployed_plans_nv_16_20_24_verified`: `planSoundnessCheck` recomputes each round's `beta_a_sq`, `beta_o_sq`, the no-wraparound bound and the `Everyday80` criterion from six literal schedules (`nv = 16, 20, 24`, masked `Bit` and `GeneralFp`). An `outer_lab.rs` test holds the same literals against what `OuterLabPlan::build_for_tier` builds. There is no `Standard128` counterpart yet |
| Bits of the two tiers | `86.1 / 97.8` and `128.2 / 145.7` | `Dsig.Crypto.TailExtraction.ring71_tier_core_svp_bits`: the products `0.257 * 335`, `0.292 * 335`, `0.257 * 499`, `0.292 * 499` against `80`, `128`, `128.2`, `145.7`. That `beta = 335` and `499` are the blocksizes reaching the two `delta_0` is the `[Che13]` formula, evaluated outside Lean |
| `Standard128` union bound | `< (2/3) 2^-128` | `Dsig.Crypto.TailExtraction.standard128_slb_union_bound`: the exact sum of ten fractions at four rounds, 32 nonces, `kappa_0 = 32`, `n = 24`, over the deployed prime `2^61 - 2^54 + 1`. Each fraction is a stated bound (Schwartz-Zippel degrees, set sizes, the JL lemma's `2^-128`); the theorem adds them |
| Blinded parity bridge (`c' = c + 2 m`): parity and no wraparound | `<= (320 * 2^l2 - 1) / |Ext5| < 2^-290` | `Dsig.Crypto.OuterWrap.blinded_bridge_parities`, `blinded_bridge_bad_challenges_le_ext5`, `regression unbounded mask flips parity mod p61` |
| Degree-2 `S_3` JL trace batching (`|S_3| = p61^3`) | `<= 2^-182.97` | `Dsig.Crypto.OuterLabSound.jl_trace_3copy_sound`, `deg2_gamma_batch_sound` |
| 256-row JL norm soundness (`||u||_2 <= 16 B_in / sqrt(30)`) | `<= 2^-128` a projection | cited (`[BS23, Lemma 2.2]`), not proved |

## `Ring71` `int8` / `int16` SIMD Ajtai commitment (`ajtai_int8.rs`)

`ajtai_int8.rs` implements `Int16Ajtai71` (5 signed 13-bit planes of the `70 x 70` `Phi_71`
multiplication matrix, exact for `|s| <= 2^10`) and `Int8Ajtai71` (8 unsigned byte planes,
exact for `|s| <= 2^14 - 1`) with runtime-detected `AVX-512 VNNI`, `AVX-VNNI`, `aarch64 NEON`
(`vdotq_s32` + `vmlal_s16`), and portable scalar fallback. `commit_fp` uses
`commit_slices_tiled_int16(..., Kernel::best())` as its default path and is pinned bit-for-bit
against `commit_fp_ntt` in `pcs_tests::general_fp61_simd_commit_matches_ntt_bit_for_bit_and_opens`.

Measured earlier via `bench_ajtai_int8` on an Intel Core i9-12900 (`16` P-core threads, `AvxVnni`
vs `Scalar` vs CRT/NTT), on `Everyday80` shapes; not re-measured here:

| scale | `commit_fp` (tiled SIMD) | `commit_fp_ntt` | pre-packed 64-col tile `AvxVnni` int16 / int8 | pre-packed 64-col tile `Scalar` int16 / int8 | pre-packed tile NTT |
|---|---|---|---|---|---|
| `2^16` (`8 x 128, k1=11`) | 39.6 ms | 3.1 ms | **0.63 ms** (`29.7x` scalar) / **0.79 ms** (`59.3x` scalar) | 18.71 ms / 46.84 ms | 0.25 ms |
| `2^18` (`16 x 256, k1=11`) | 97.9 ms | 8.6 ms | **1.22 ms** (`36.0x` scalar) / **1.70 ms** (`55.7x` scalar) | 43.93 ms / 94.72 ms | 0.32 ms |

Note the architectural trade-off on CPU: `AVX-VNNI` delivers a `30–59x` speedup over scalar
schoolbook GEMM, while on `Ring71` (`70 x 70 x 5 = 24,500` int16 MACs per ring multiply vs
`144` CRT slots) the Harvey/Shoup CRT NTT remains faster for small slice batches (`m_rows = 8..16`)
when the packed matrix is built on the fly (`commit_fp_ntt` is also exported for callers that
prefer NTT). On wide-batch GPU/NPU int8/int16 GEMM hardware (`S >= 64` slices with pre-packed
planes), the int8/int16 path avoids NTT transforms completely.

## What remains open

- **Inner GKR transcript recursion**: `dsig-compress` compresses the outer commitment and
  opening; the inner `Keccak-GKR` transcript (`86.6 KiB` for 24 layers, `44.9 KiB` for 12 at `2^8`
  permutations) is shipped in the clear beside it. Bringing the combined proof under the outer
  proof's size would require folding or recursing the GKR verifier itself.
- **Zero-knowledge lattice opening**: the bridge parity counts are blinded with OS-random even
  masks `c' = c + 2 m` and commitment blinders use OS randomness, but the lattice opening itself
  (row evaluations `row_evals` and final folded witness `z`) is binding rather than
  zero-knowledge.
- **Lean for `Standard128`**: the fold's soundness over `C_{30,11}` with 32 nonces,
  `multi_ring_outer_lab_sis_bound` at the ceiling `124` (the ceiling itself is
  `mulPhi71_sq_le_124`), and `planSoundnessCheck` at `Standard128` on the schedules
  `OuterLabPlan::build_for_tier` builds there. Today those are a count and a Rust test.
- **A union bound for the `OuterLab71` opening**: `slb_soundness_terms` sums the `LaBinius71`
  opening's terms; the two-tier `OuterLab71` opening this wrap uses has no written sum.
- **End-to-end extraction**: `OuterWrap.lean` proves composition and blinded bridge soundness;
  the JL lemma is cited and the full recursive extractor remains a hypothesis of
  `wrap_end_to_end_sound`.
