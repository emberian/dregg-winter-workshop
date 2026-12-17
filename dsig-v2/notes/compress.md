# Outer wrap: 2-tier `Ring71` + Outer-Committed LaBRADOR + Exact-`l_2` Tail

Status of `crates/dsig-compress` and `crates/dsig-lattice-pcs` after retiring the split ring
`Ring64` (`X^64 + 1`) from the shipped prover/verifier and cutting over in place to the field
ring `Ring71 = Z_{p61}[X] / Phi_71(X) = GF(p61^70)` with outer-committed LaBRADOR, exact-`l_2`
JL tails on every round, blinded parity bridge counts, OS CSPRNG blinders, and `OnceLock` CRS
caching.

All measurements below were collected with `RUSTFLAGS="-C target-cpu=native"` on a 16-core
(8P+8E, 24-thread) Intel Core i9-12900 Linux workstation (`avx2`, `avx_vnni`, `vpclmulqdq`)
pinned to its 8 physical performance cores (`16` P-core threads) and on `1` thread unless noted.

## What is built

The leanXMSS aggregate (`dsig-agg::leanxmss`) is a batched `Keccak-GKR`, a wiring sumcheck, and
one `BinPcs` opening of the committed `Input || Output` bit table. `dsig-compress` keeps the
statement, the hints, the GKR, and the wiring, and replaces the table's commitment and opening
with a 128-bit sound `Ring71` lattice commitment and opening:

| step | module | what it does | bytes (2^8 permutations, `l1=18, l2=2`) |
|---|---|---|---|
| commit | `dsig-lattice-pcs::commit_bits_packed_with_mask` | 2-tier `Ring71` commitment to the bit table + `320 * 2^l2` random signed parity masks (additions only on the leaf tier) | 1.6 KiB root (`k0 = 3`) |
| batch | `dsig-compress::batch` | two GKR boundary claims and the wiring claim over `GF(2^320)` become one claim via degree-2 sumcheck | 1.6 KiB |
| bridge | `dsig-compress::bridge` | blinded integer counts `c'[v][t] = c[v][t] + 2 m[v][t]` (`34`-bit signed packed) + `mask_eval` in `Ext5`; parity check in `GF(2^320)` + one linear form over `Fp61` | 5.4 KiB (`l2 = 2`) |
| open | `dsig-lattice-pcs::prove_open_linear_with_mask` | 2-tier `Ring71` PCS + 3-round outer-committed LaBRADOR + exact-`l_2` JL tail + canonical Golomb-Rice final witness, with boolean zerocheck and merged round-0 mask trace check | 54.8 KiB |

**Outer compressed proof at 2^8 permutations (`2^20` bits):** `1.6 + 1.6 + 5.4 + 54.8 = 63.3 KiB`
(**`< 64 KiB`**; `60.8 KiB` at `l2 = 1`, `l1 = 19` via `WrapParams::with_bridge_l2(256, 1)`).

One Fiat-Shamir sponge runs end-to-end. Both commitment blinder seeds and bridge masks are
sampled from the OS CSPRNG (`XofRng::from_os()`); `prove_wrapped_with_rng` is available for
deterministic tests. `WrapParams` caches expanded `OuterLab71Params` in a process-wide `OnceLock`
keyed by `(bit_vars, mask_counts)`, reducing repeated setup/verify CRS cost from `~74–99 ms`
to `0.000 ms`.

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

"Outer" is everything replacing the `BinPcs` commitment and opening (`root + batch + bridge + opening`).
Every size is the exact serialized length of a `WrappedProof` that round-trips through
`WrappedProof::from_bytes` and passes `verify_wrapped`.

| permutations (sigs) | BinPcs QROM | BinPcs classical | Ring71 wrap total (24L GKR) | Ring71 wrap outer (24L GKR) | of which lattice opening | Ring71 wrap total (12L GKR) |
|---|---|---|---|---|---|---|
| 2^8 (1) | 324.5 | 273.3 | **123.3** | **63.3** (`60.8` at `l2=1`) | 54.8 | **98.8** |
| 2^9 (2) | 396.1 | 334.7 | **129.6** | **67.7** (`65.3` at `l2=1`) | 59.1 | **104.0** |
| 2^10 (5) | 483.5 | 403.6 | **136.0** | **72.2** (`69.6` at `l2=1`) | 63.5 | **109.1** |

At `2^8` permutations the wrapped proof is **2.63x smaller** than QROM `BinPcs` (`123.3` vs
`324.5 KiB`; `3.28x` with 12-layer checkpointed GKR at `98.8 KiB`), and the outer compressed
proof alone is **`63.3 KiB < 64 KiB`** (down from `192.1 KiB` under the broken `Ring64` wrap —
a **3.03x** size reduction while upgrading from `2^-56` / `delta_0 = 1.013` to strict 128-bit
security).

Where the `54.8 KiB` lattice opening bytes go at `2^8` permutations (`shape = 16 x 1024`,
`b_t = 6, b_v = 7`, `lab_rounds = 3`):

| component | KiB |
|---|---|
| opening sumcheck (`Ext5`) | 2.4 |
| 16 row evaluations (`Ext5`) | 0.6 |
| outer commitment `u_v` (`k_v = 3` rings) | 1.6 |
| outer LaBRADOR commitments `t_msg` (`u_1` in r0–r1, direct `t` in r2) | 17.7 |
| outer LaBRADOR cross terms `h_msg` (`u_2` in r0–r1, direct `h` in r2) | 7.3 |
| exact-`l_2` JL projections + 3 trace rings across 3 rounds | 6.5 |
| final `l_2` witness (canonical Golomb-Rice packed) | 18.7 |
| **lattice opening total** | **54.8** |

### Timings (milliseconds)

Measured via `bench_wrap 8 9 10` (`RUSTFLAGS="-C target-cpu=native"`, `best of 5` verify,
workstation `uptime` load average `2.5–3.4` during 16P/1T runs):

| permutations | threads | setup cold / cached | prove (wrap) | prove (BinPcs QROM) | decode | verify (wrap) | verify (BinPcs QROM) |
|---|---|---|---|---|---|---|---|
| 2^8 (`l2=2`) | 16 (8P HT) | 74 / 0.000 ms | 538 ms | 200 ms | 0.3 ms | **14.4 ms** | 6.5 ms |
| 2^8 (`l2=2`) | 1 | 95 / 0.000 ms | 1458 ms | 318 ms | 0.3 ms | 57.8 ms | 6.3 ms |
| 2^9 (`l2=2`) | 16 (8P HT) | 0 / 0.000 ms | 994 ms | 235 ms | 0.3 ms | 23.4 ms | 6.7 ms |
| 2^10 (`l2=2`) | 16 (8P HT) | 0 / 0.000 ms | 1903 ms | 401 ms | 0.4 ms | 39.6 ms | 7.4 ms |

Verifier stage breakdown at `2^8` permutations (`l1 = 18, l2 = 2`):

| stage | 16P threads | 1 thread |
|---|---|---|
| Keccak-GKR (24 layers) | 4.5 ms | 4.2 ms |
| batch sumcheck | < 0.1 ms | < 0.1 ms |
| bridge parity check | 0.1 ms | 0.1 ms |
| bridge `weight_at` (`2^18`, AVX2 byte-LUT + batched Karatsuba) | 2.7 ms | 17.6 ms |
| `Ring71` lattice opening (Harvey/Shoup CRT + SIMD-Keccak JL + deg-2 `S_3` fusion) | 7.2 ms | 35.7 ms |
| **total verify** | **14.4 ms** | **57.8 ms** |

Key verifier optimizations that brought `Ring71` verification from `> 130 ms` (1T) down to
`57.8 ms` (1T) / **`14.4 ms`** (16P):

1. **Streaming 4-row byte-native `JlMatrix`** (`tail.rs`): replaces the 11.5 MiB single-threaded
   `XofRng` matrix with zero-allocation `136`-byte TurboSHAKE256 tiles driven by 8-way/4-way
   SIMD `keccak_p12_batch` + 256-entry 4-row AVX2 LUTs (`18.8 KiB` total L1D footprint).
2. **Harvey lazy + Shoup-precomputed `Ring71` CRT NTT** (`ring71.rs`): 4-instruction branchless
   Shoup twiddle multiplies in `[0, 4p) < 2^63`, direct bit-reversed load of the 70 nonzero
   inputs, and Shoup-precomputed `1/71` and `1/128` scalings — bit-identical to `Ring71CrtData.lean`.
3. **Degree-2 `S_3` (`|S_3| = p61^3 ~= 2^182.97`) JL batching** (`ring71.rs`, `fold_rel.rs`,
   `outer_lab.rs`): multiplies the 3 JL duals by independent degree-2 challenges directly in
   coefficient domain (`add_mul_deg2_acc`), eliminating `3 * N_0` forward CRT transforms in round 0
   and `4/5` of CRT transforms in rounds 1–2 while preserving `<= 2^-182.97` batching error.
4. **L1-tiled AVX2 `BridgeClaim::weight_at`** (`bridge.rs`): 64-byte-aligned byte LUTs,
   3-instruction `<= 40 p` reduction, and 8-element unreduced Karatsuba `Ext5` dot products.

## Module-SIS security (`delta_0 <= 1.0045` on every tier and round)

Every inner (`k0`, `k1`, `rank_a`) and outer (`rank_o`) commitment matrix is sized via
`sis_rank_ring71` using the canonical-embedding geometry factor `71^(1/70) < 1.0629` and
conservative 1/16-bit integer `log2`, asserting `delta_0 <= 1.0045` (`>= 128`-bit Module-SIS
security) across all scales `nv in 12..=26` for `Bit`, `Ternary`, masked `Bit`, and `GeneralFp`
columns (`params::tests::every_tier_and_round_meets_128bit_delta0_across_all_scales`):

| `nv` (table size) | kind / mask | shape (`m x n_col`) | `k0` (`delta_0`) | `k1` (`delta_0`) | `OuterLab` rounds (`rank_a` / `rank_o`, all `delta_0 <= 1.0045`) |
|---|---|---|---|---|---|
| 20 (`2^8` perms) | Bit, 1280 masks | `16 x 1024` | 3 (`1.0037`) | 6 (`1.0039`) | r0: 5 (`1.0041`) / 4 (`1.0043`), r1: 7 (`1.0039`) / 6 (`1.0041`), r2: 8 (`1.0045`) |
| 21 (`2^9` perms) | Bit, 1280 masks | `16 x 2048` | 3 (`1.0039`) | 6 (`1.0041`) | r0: 5 (`1.0043`) / 4 (`1.0045`), r1: 7 (`1.0041`) / 6 (`1.0042`), r2: 9 (`1.0041`) |
| 22 (`2^10` perms) | Bit, 1280 masks | `32 x 2048` | 3 (`1.0044`) | 6 (`1.0044`) | r0: 6 (`1.0039`) / 5 (`1.0040`), r1: 7 (`1.0045`) / 7 (`1.0040`), r2: 9 (`1.0044`) |
| 24 (`2^12` perms) | Bit, 1280 masks | `32 x 8192` | 4 (`1.0035`) | 7 (`1.0040`) | r0: 6/5, r1: 8/7, r2: 10/9, r3: 12 (`1.0043`) |
| 26 (`2^14` perms) | Bit, 1280 masks | `64 x 16384` | 4 (`1.0038`) | 7 (`1.0042`) | r0: 7/5, r1: 8/7, r2: 10/9, r3: 12 (`1.0045`) |
| 16 | GeneralFp (6 limbs) | `8 x 128` | 7 (`1.0039`) | 11 (`1.0041`) | r0: 10 (`1.0040`) / 9 (`1.0041`), r1: 12 (`1.0042`) |
| 18 | GeneralFp (6 limbs) | `16 x 256` | 7 (`1.0042`) | 11 (`1.0044`) | r0: 10 (`1.0044`) / 9 (`1.0043`), r1: 12 (`1.0045`) |
| 20 | GeneralFp (6 limbs) | `32 x 512` | 8 (`1.0040`) | 12 (`1.0043`) | r0: 11/10, r1: 13/12, r2: 16 (`1.0042`) |
| 24 | GeneralFp (6 limbs) | `128 x 2048` | 9 (`1.0040`) | 13 (`1.0044`) | r0: 12/11, r1: 15/13, r2: 17/16, r3: 20 (`1.0044`) |

## Soundness and Lean 4 verification

Every proof in the four modified crypto Lean modules builds cleanly under `lake build` with
zero `sorry`s:

| stage / property | error bound | Lean 4 theorem |
|---|---|---|
| `Ring71 = F_{p61}[X] / Phi_71(X)` is a field | 0 (no zero divisors) | `Dsig.Crypto.Phi71Field.phi71_irreducible`, `Ring71.field` |
| Split challenge set `C_{28, 9}` cardinality & distinctness | `|C_{28,9}| = C(70,28) C(42,9) 2^37 = 2^130.33` | `Dsig.Crypto.Phi71Chal.chalSplitSet_length`, `chalSplitSet_nodup` |
| `Ring71` fold error (tier fold deg 1, `OuterLab` deg 2) | `<= 2^-130` (tier), `<= 2^-129` (`OuterLab`) | `Dsig.Crypto.Phi71Field.tier_fold_28_9_error`, `outer_lab_fold_28_9_error` |
| Exact-`l_2` JL block-fold residual (Cauchy-Schwarz) | `||w||_2 <= B_out + sqrt(1 + (r-1) L^2) * B_ext` | `Dsig.Crypto.TailExtraction.outer_lab_fold_residual_bound` |
| Pre-tail relaxed two-transcript binding (`A(d' f - d f') = 0`) | `||d' f - d f'||_2 <= 8 L B_ext` | `Dsig.Crypto.TailExtraction.relaxed_two_transcript_binding_bound` |
| 128-bit `Ring71` tier ranks (`delta_0 <= 1.0045`) | `sisRankOk71` checked over `nv = 20..26` | `Dsig.Crypto.TailExtraction.sis_rank_ring71_tiers_128bit` |
| Blinded parity bridge (`c' = c + 2 m`) parity & no-wrap soundness | `<= (320 * 2^l2 - 1) / |Ext5| < 2^-290` | `Dsig.Crypto.OuterWrap.blinded_bridge_parities`, `blinded_bridge_bad_challenges_le_ext5`, `regression unbounded mask flips parity mod p61` |
| Degree-2 `S_3` JL trace batching (`|S_3| = p61^3`) | `<= 2^-182.97` | follows directly from `GF(p61^70)` being a field |
| 256-row JL norm soundness (`||u||_2 <= 16 B_in / sqrt(30)`) | `<= 2^-128` | cited (`[BS23, Lemma 2.2]`) |

## `Ring71` `int8` / `int16` SIMD Ajtai commitment (`ajtai_int8.rs`)

`ajtai_int8.rs` implements `Int16Ajtai71` (5 signed 13-bit planes of the `70 x 70` `Phi_71`
multiplication matrix, exact for `|s| <= 2^10`) and `Int8Ajtai71` (8 unsigned byte planes,
exact for `|s| <= 2^14 - 1`) with runtime-detected `AVX-512 VNNI`, `AVX-VNNI`, `aarch64 NEON`
(`vdotq_s32` + `vmlal_s16`), and portable scalar fallback. `commit_fp` uses
`commit_slices_tiled_int16(..., Kernel::best())` as its default path and is pinned bit-for-bit
against `commit_fp_ntt` in `pcs_tests::general_fp61_simd_commit_matches_ntt_bit_for_bit_and_opens`.

Measured via `bench_ajtai_int8` (`16` P-core threads, `AvxVnni` vs `Scalar` vs CRT/NTT):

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
  opening (`63.3 KiB < 64 KiB` at `2^8` perms, `14.4 ms` total verify); the inner `Keccak-GKR`
  transcript (`60.0 KiB` for 24L, `31.1 KiB` for 12L) is still shipped in the clear alongside
  the outer proof (`123.3 KiB` / `98.8 KiB` total). Bringing the *combined* GKR + outer proof
  under `64 KiB` would require folding or recursing the inner GKR verifier itself.
- **Zero-knowledge lattice opening for the guardrail turn**: while the bridge parity counts are
  now blinded with OS-random even masks `c' = c + 2 m` and commitment blinders use real OS
  randomness, the lattice opening itself (row evaluations `row_evals` and final folded witness
  `z`) is binding rather than zero-knowledge. Wrapping the HVZK guardrail turn still needs a
  hiding lattice opening (flooding or rejection sampling on the first fold + masked opening
  sumcheck).
- **Full end-to-end Lean extraction of the lattice layer**: `OuterWrap.lean` proves composition
  and blinded bridge soundness, and `TailExtraction.lean` / `Phi71Field.lean` / `Phi71Chal.lean`
  prove the ring field structure, challenge cardinalities, fold error bounds, block-fold Cauchy-Schwarz
  residual, pre-tail `8 L B_ext` binding norm, and 128-bit tier ranks, while the JL lemma itself
  is cited (`[BS23, Lemma 2.2]`) and the full recursive extractor remains a hypothesis of
  `wrap_end_to_end_sound`.
- **Tables above `2^26` bits** (`88` signatures) remain outside `OuterLab71Shape`.
