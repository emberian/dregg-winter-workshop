# Single-Plane Exact `LPN-PoUW` & Live GPU `PTQ1_0` Bounty Block-Chain

## 1. Summary

This note documents two coupled upgrades to `crates/dark-pouw`:

1. **Single-Plane Exact `LPN-PoUW`** (`src/lpn_pouw.rs`, `dark-pouw/lpn_pouw.comp`, `lean/Hfhss/LpnPouw.lean`): fuses three-custodian sparse-LPN masking over the Mersenne prime `M31 = 2^31 - 1` (`src/lpn_mask.rs`) with K-slab `GL_128(GF(M31))` Useful PoUW Mining over plane-independent `PTQ1_0` ternary weight commitments (`src/weight_binding.rs`). Computing in **one exact `M31` plane** eliminates the `5×–7×` Ozaki-II residue-plane multiplier, Garner CRT reconstruction, `B_hi * W` quotient lift, 3-party joint rounding (`0` decryption failure budget, full `[-128, 127]` `i8` activation headroom), and the LWE per-key sample cap.
2. **Multi-`TM` GPU Block-Chain, Exact Integer ASERT & `BountyPool` Escrow** (`dark-pouw/dpw_mine.comp`, `src/vulkan_miner.rs`, `src/chain.rs`, `src/bounty_pool.rs`, `src/cheater.rs`, `src/bin/dark_pouw_chain_bench.rs`): upgrades `VulkanMiner` with batch-aware `TM ∈ {16, 32, 64, 128}` row-tile pipelines and `F_WONLY` GPU denoising, wires both `VulkanMiner` and `LpnVulkanMiner` into live block mining (`mine_block_gpu`, `mine_block_lpn_gpu`) with deterministic fixed-point ASERT difficulty retargeting, and couples consensus verification (`PTQ1_0` root + full/off-diagonal/Kronecker rank admissibility) with pre-decrypt settlement (`Settled` / `SettledLpn`) in an escrow/slashing `BountyPool`. (`bounty_pool.rs` was removed on 2026-12-08: no binary, program or other crate used it. The measurements below are historical; the chain verifier in `chain.rs` remains and is consumed by the layerless spine.)

All GPU results below were measured on an **AMD Radeon RX 6750 XT** (Mesa RADV, Vulkan 1.3.289, `shaderIntegerDotProduct`) hosted on an **Intel Core i9-12900** (24 threads) using real **Ternary-Bonsai-2.5-27B** layer-0 weights (`mlp.[gate|up]_proj` `5120 × 34816` and `mlp.down_proj` `17408 × 5120`, `lq = 12`). CPU comparisons were measured on a **32-core AMD EPYC-Milan** server (`RUSTFLAGS="-C target-cpu=native"`). Raw data is archived in `validation/results/dark_pouw_gpu_chain_and_lpn.json`.

---

## 2. Single-Plane Exact `LPN-PoUW` Architecture

### 2.1 Protocol & Security Invariants

`LPN-PoUW` reuses `crate::lpn_mask` verbatim (`LpnPublic`, `LpnWeightHint`, `LpnCustodian`, `LpnSettleKey`, `SettledLpn`, `reconstruct`), preserving all four hardened security invariants:
- **Pair-coheld settlement probes**: each custodian pair `S_p = {p, (p + 1) mod 3}` holds `4` secret probes over `GF(M31)` unseen by custodian `(p + 2) mod 3`; any single corrupt custodian colluding with the miner still faces an honest pair rejecting any forged `Y` except with probability `<= M31^-4 < 2^-123`.
- **Sealed output masking**: before Custodian 0 sees the settled output, pair `{1, 2}` masks it as `Y + m_{12} mod M31` (and Custodian 1 subtracts `m_{12}` from its correction share), preventing right-inversion of `X'` on `N >= K` projections (`gate|up`).
- **Monotone call & batch counters**: every input sharing carries a distinct `call` digest; `LpnOfflineShare::mask` consumes masks linearly, and `LpnSettleKey` retires permanently on its first rejection.
- **Plane-independent `PTQ1_0` binding**: `LpnJob` commits only the `16 × 128` `M31` `A`-strips of `X'_pad` (`a_root`) and binds `Header::root = TurboSHAKE256(a_root || w_root || dims)` against `RegisteredPtq1Weight` (`Ptq1WeightTree`) before deriving `GL_128(GF(M31))` low-rank masks `(E_L, E_R, F_L, F_R)`.

### 2.2 Vulkan `M31` Limb Decomposition (`dark-pouw/lpn_pouw.comp`)

For each K-slab `l`, one workgroup computes `M_{i,l,j} = A'_{i,l} W_{l,j} + P_{i,l} F_{R,j} mod M31` (`A' = X'_pad + E_L E_R`, `P_l = A'_l F_{L,l}`) across `TM ∈ {16, 32, 64, 128}` (`NT = 256` for `TM <= 64`, `NT = 512` with two 64-row hash passes for `TM = 128`, keeping LDS `<= 50.8 KiB < 64 KiB`):
- **Half 1 (`A'_l W_l`)**: each `31`-bit residue `a ∈ [0, M31)` is split into **5 unsigned `u7` limbs** (`a_0..a_3 ∈ [0, 127]`, `a_4 ∈ [0, 7]`), each fitting directly in signed `int8`, multiplied against decoded `PTQ1_0` trits `{-1, 0, 1}` via **5 signed `dotPacked4x8AccSatEXT(int, int, int)`** calls per 4 depths. Across all 128 depths, `|w_lo| = |s_0 + 2^7 s_1 + 2^14 s_2| <= 268,435,200 < 2^29` and `|w_hi| = |s_3 + 2^7 s_4| <= 130,944 < 2^17` (exact in `int32`), scaled once by group scale `q` (`|(w_lo + (w_hi << 21)) q| < 2^45`) and folded via exact Mersenne `red31_i64` into `p_acc`.
- **Half 2 (`P_l F_{R,j}`)**: both unsigned `31`-bit operands are split into **4 unsigned `u8` limbs** (`0..255`), multiplied via **16 unsigned `dotPacked4x8AccSatEXT(uint, uint, uint)`** calls grouped into 7 diagonals `s = b_a + b_b ∈ 0..6` using exact Mersenne wrap shifts `{0, 8, 16, 24, 1, 9, 17}` (`2^31 ≡ 1 mod M31`), accumulated into `p_acc` (`< 2^50 < 2^64`) and folded once per slab via `red31_u64`.
- **GPU Denoising (`F_WONLY`)**: skips Half 2 and hashing to compute `(A' - A) W mod M31` in Half 1 only (`5` `v_dot4`s), paired with one skinny CPU `(sum_l P_l) F_R mod M31` product.
- **Tickets**: `TurboSHAKE256` consensus default (`1034`-byte tail = 8 `Keccak-p12` perms per `16 × 16` `M31` sub-tile across 1 plane vs `5 × 2 = 10` perms across 5 planes) and `NhUniversalTurboShake` (`4`-round Toeplitz-NH over `256` `u32` words + 1 `Keccak-p12` perm, `5×` fewer Keccak perms than 5-plane NH).

GPU outputs (`C'` and `MineStats` — best ticket, coordinates, winners, subtiles) were checked **bit-for-bit against `mine_lpn_cpu`** on real `gate_up` and `down` weights at `T ∈ {4, 16}` for both `TurboShake256` and `NhUniversalTurboShake`: **100% bit-exact** (`all_gpu_cpu_bit_exact: true`).

---

## 3. Formal Verification (`lean/Hfhss/LpnPouw.lean`)

`lean/Hfhss/LpnPouw.lean` typechecks cleanly under Lean 4 (`lake env lean Hfhss/LpnPouw.lean`) with **0 `sorry`** and standard axioms only (`propext`, `Quot.sound`, `Classical.choice` for existential witness extraction):

| Theorem | Claim |
|---|---|
| `m31_slab_bijection_left` / `_right` | `U ↦ A + U E_R` and `V ↦ W + F_L V` are two-sided bijections over `Mat (Fin m31)` for `E_R, F_L ∈ GL_r(GF(M31))` |
| `m31_marginal_tile_uniform` | Exact `countP` uniformity over `GF(M31)` + concrete `GL_2(GF(M31))` inverse (`m31_er_concrete_invertible`) |
| `lpn_pouw_slab_reassoc_m31` | `A' W + P F_R ≡ A' (W + F_L F_R) (mod M31)` whenever `P ≡ A' F_L (mod M31)` |
| `lpn_pouw_skinny_denoise_m31` / `_gpu_denoise_m31` | Both skinny `C' - (A F_L) F_R - E_L (E_R B')` and GPU `C' - D W - P F_R` recover `A W (mod M31)` and agree identically (`lpn_pouw_skinny_eq_gpu_denoise`) |
| `u7_five_limb_recompose`, `half1_u7_acc_bounds`, `half2_u8_recompose_mod_m31`, `red31_fold_exact` | Exactness and zero-overflow bounds of `lpn_pouw.comp`'s 5-limb `u7`, 4-limb `u8` 7-diagonal Mersenne shifts, and double-fold `red31` |
| `lpn_pouw_winning_tile_subtile_m31`, `lpn_pouw_pair_coheld_sound`, `m31_four_probes_exceed_123_bits` | Winning-tile sub-tile consistency and `< 2^-123` pair-coheld forgery bound against Miner + any single corrupt custodian `c : Fin 3` |
| `lpn_pouw_e2e_exact`, `lpn_pouw_e2e_wrong_output_rare` | Full composition from 3-custodian LPN masking + K-slab mining + GPU denoising + `m_{12}` masking to exact integer `X W` |
| falsifiers | `rejects_m31_noninvertible_er_collides`, `rejects_missing_denoise_term_wrong_m31`, `rejects_single_probe_set_forged_by_corrupt_custodian`, `rejects_lpn_pouw_output_wraps_without_range_check` |

---

## 4. End-to-End Benchmarks: 5-Plane MLWE `PTQ1_0` vs. 1-Plane `LPN-PoUW`

All rows verified exact against cleartext `X * W` (`exact: true`) and all `PTQ1_0` blocks passed `Q5` and `GF(M31)` admissibility (`full >= 127`, `off32 >= 24`, `kron16 >= 12`). Historical benchmark rows below measured `MLWE5` at `d_LWE = 2048` (`Q5 = 2^39.49`; current deployed `D_LWE5 = 2560` clears 168.6b quantum); `LPN-PoUW` uses deployed `n1 = 1024`, `t = 437` (`K = 5120`) and `t = 1681` (`K = 17408`), `-130.0` dual bits.

### 4.1 AMD Radeon RX 6750 XT (Mesa RADV, real Ternary-Bonsai-2.5-27B weights)

Host load during run: `10.09 → 16.07` (24 threads). Offline hint precomputation (once per weight): `gate_up` MLWE5 `7.90 s` (`285.2 MB/cust`) vs LPN `1.82 s` (`142.6 MB`); `down` MLWE5 `5.56 s` (`41.9 MB/cust`) vs LPN `1.05 s` (`21.0 MB`).

| Weight (`K × N`) | `T` (`TM`) | MLWE5 Online | MLWE5 Mine (Full / NH) | MLWE5 Den / CRT+Lift+Set | LPN Online (Off/party) | LPN Mine (Full / NH) | LPN Den / Set | **Online Speedup** | Full / NH Kernel | Wire (MLWE5 / LPN) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `gate_up` (`5120 × 34816`) | `4` (`16`) | `989.8 ms` | `49.18 / 15.85 ms` | `20.9 / 303.7 ms` | **`99.8 ms`** (`12.3 ms`) | `56.18 / 15.37 ms` | `7.3 / 1.8 ms` | **`9.92×`** | `0.88× / 1.03×` | `1.22 / 0.80 MB` |
| `gate_up` (`5120 × 34816`) | `16` (`16`) | `867.1 ms` | `48.92 / 15.79 ms` | `22.3 / 299.7 ms` | **`109.1 ms`** (`25.8 ms`) | `56.57 / 15.47 ms` | `10.8 / 4.8 ms` | **`7.95×`** | `0.86× / 1.02×` | `4.87 / 3.21 MB` |
| `gate_up` (`5120 × 34816`) | `128` (`128`) | `1798.9 ms` | `65.38 / 37.56 ms` | `91.8 / 856.9 ms` | **`529.7 ms`** (`288.8 ms`) | `202.08 / 102.23 ms` | `99.7 / 48.7 ms` | **`3.40×`** | `0.32× / 0.37×` | `38.93 / 25.69 MB` |
| `gate_up` (`5120 × 34816`) | `512` (`128`) | `5040.5 ms` | `208.20 / 135.79 ms` | `291.0 / 2739.6 ms` | **`1556.4 ms`** (`816.3 ms`) | `763.66 / 373.09 ms` | `256.9 / 166.7 ms` | **`3.24×`** | `0.27× / 0.36×` | `155.71 / 102.76 MB` |
| `down` (`17408 × 5120`) | `4` (`16`) | `437.4 ms` | `47.90 / 12.00 ms` | `11.2 / 113.6 ms` | **`66.7 ms`** (`7.0 ms`) | **`32.49 / 7.68 ms`** | `5.2 / 0.6 ms` | **`6.56×`** | **`1.47× / 1.56×`** | `0.51 / 0.92 MB` |
| `down` (`17408 × 5120`) | `16` (`16`) | `455.8 ms` | `47.00 / 11.90 ms` | `14.0 / 138.4 ms` | **`76.3 ms`** (`13.9 ms`) | **`32.36 / 7.23 ms`** | `6.9 / 1.6 ms` | **`5.97×`** | **`1.45× / 1.65×`** | `2.05 / 3.67 MB` |
| `down` (`17408 × 5120`) | `128` (`128`) | `795.1 ms` | `53.92 / 28.27 ms` | `47.8 / 247.5 ms` | **`281.5 ms`** (`93.9 ms`) | `120.09 / 46.42 ms` | `40.6 / 5.4 ms` | **`2.83×`** | `0.45× / 0.61×` | `16.38 / 29.36 MB` |
| `down` (`17408 × 5120`) | `512` (`128`) | `2017.8 ms` | `123.27 / 78.23 ms` | `152.6 / 727.5 ms` | **`1170.9 ms`** (`450.8 ms`) | `385.97 / 193.38 ms` | `107.9 / 23.4 ms` | **`1.72×`** | `0.32× / 0.41×` | `65.54 / 117.44 MB` |

**Architectural tradeoff (candid analysis):**
- At MTP decode batches (`T ∈ {4, 16}`, `TM = 16`), `LPN-PoUW` is **`5.97×–9.92×` faster end-to-end** (and `1.45×–1.65×` faster in raw GPU kernel time on `down`, `1.02×–1.03×` on `gate_up` NH), because one launch replaces five launches, `A`-only commitment replaces five-plane commitment, and `CRT + quotient lift + 3PC rounding` disappears completely.
- At compute-bound prefill batches (`T ∈ {128, 512}`, `TM = 128`), `LPN-PoUW` still wins end-to-end by **`1.72×–3.40×`** even though its raw GPU kernel takes `1.6×–3.7×` longer than 5-plane MLWE: Half 1 (`A' W`) uses only `5` `v_dot4`s per 4 depths (matching MLWE5's `5` `W` `v_dot4`s), whereas Half 2 (`P F_R`) multiplies two full `31`-bit matrices (`16` unsigned `v_dot4`s vs `5` in MLWE5).
- Wire bytes: `LPN-PoUW` cuts wire traffic by **34%** on wide output projections (`gate_up`, `N = 34816`) because `Y` is `4 B/entry` vs MLWE5's `8 B/entry` (`5 B` `Y5` + `3 B` lift `Z`), while on wide-input `down` (`K = 17408 > N`) three `4 B` custodian messages (`12 B/entry`) exceed MLWE5's single `5 B` ciphertext body (`1.79×`).

### 4.2 32-Core AMD EPYC-Milan CPU (`-C target-cpu=native`)

Load during run: `6.70 → 17.59` (32 threads). On CPU, SIMD `i32 × i8 -> i64` `gemm_at_w` makes single-plane `LPN-PoUW` strictly faster in **both** mining kernel time (`1.39×–3.81×`) and total online latency (`2.52×–11.22×`) across every `T`:

| Weight (`K × N`) | `T` | MLWE5 Online (Mine Full / NH) | LPN Online (Mine Full / NH, Off/party) | **Online Speedup** | Full / NH Kernel |
|---|---:|---:|---:|---:|---:|
| `gate_up` (`5120 × 34816`) | `4` | `2399.7 ms` (`247.0 / 304.4 ms`) | **`213.8 ms`** (`177.8 / 173.8 ms`, `9.3 ms`) | **`11.22×`** | `1.39× / 1.75×` |
| `gate_up` (`5120 × 34816`) | `16` | `2541.9 ms` (`278.3 / 254.9 ms`) | **`231.3 ms`** (`171.2 / 168.2 ms`, `19.3 ms`) | **`10.99×`** | `1.63× / 1.51×` |
| `gate_up` (`5120 × 34816`) | `128` | `4606.0 ms` (`1757.8 / 1864.5 ms`) | **`836.6 ms`** (`544.6 / 489.6 ms`, `132.7 ms`) | **`5.50×`** | **`3.23× / 3.81×`** |
| `gate_up` (`5120 × 34816`) | `512` | `9386.2 ms` (`3953.1 / 4360.5 ms`) | **`3061.2 ms`** (`1994.8 / 1796.1 ms`, `499.6 ms`) | **`3.07×`** | `1.98× / 2.43×` |
| `down` (`17408 × 5120`) | `4` | `1472.0 ms` (`172.8 / 162.2 ms`) | **`143.3 ms`** (`114.3 / 106.8 ms`, `6.5 ms`) | **`10.27×`** | `1.51× / 1.52×` |
| `down` (`17408 × 5120`) | `16` | `1482.3 ms` (`180.9 / 187.9 ms`) | **`174.9 ms`** (`119.9 / 107.1 ms`, `14.5 ms`) | **`8.48×`** | `1.51× / 1.75×` |
| `down` (`17408 × 5120`) | `128` | `2516.7 ms` (`1002.8 / 1044.5 ms`) | **`553.1 ms`** (`352.0 / 304.2 ms`, `83.2 ms`) | **`4.55×`** | **`2.85× / 3.43×`** |
| `down` (`17408 × 5120`) | `512` | `4456.4 ms` (`1740.9 / 1986.2 ms`) | **`1770.3 ms`** (`1094.1 / 973.4 ms`, `271.8 ms`) | **`2.52×`** | `1.59× / 2.04×` |

---

## 5. `PTQ1_0` Honest-vs-Adversary Economics Parity

Across both `VulkanMiner` (5-plane MLWE) and `LpnVulkanMiner` (1-plane `LPN-PoUW`), median of 7 alternating rounds on RX 6750 XT (and 3 rounds on 32-core EPYC-Milan):

| Platform / Weight / `M` | MLWE5 Hon vs `A=0` Kernel | **MLWE5 `c_eff` (kern / tot)** | LPN Hon vs `A=0` Kernel | **LPN `c_eff` (kern / tot)** | Inadmissible Rejected (`stacked-H`, `H_128`, `perm`, `low-rank`, `zero`) |
|---|---:|---:|---:|---:|---|
| RX 6750 XT `gate_up` `M=16` | `49.35 vs 49.56 ms` | **`0.9957` / `1.0077`** | `55.74 vs 55.71 ms` | **`1.0005` / `1.0342`** | **100% rejected** |
| RX 6750 XT `gate_up` `M=128` | `66.37 vs 66.18 ms` | **`1.0029` / `1.0034`** | `201.81 vs 201.77 ms` | **`1.0002` / `0.9985`** | **100% rejected** |
| RX 6750 XT `down` `M=16` | `47.34 vs 47.47 ms` | **`0.9973` / `0.9810`** | `29.12 vs 29.41 ms` | **`0.9901` / `1.0217`** | **100% rejected** |
| RX 6750 XT `down` `M=128` | `54.23 vs 54.06 ms` | **`1.0031` / `0.9875`** | `114.77 vs 114.75 ms` | **`1.0002` / `1.0029`** | **100% rejected** |
| EPYC-Milan `gate_up` `M=16` | `241.67 vs 238.34 ms` | `1.0139` | `187.20 vs 186.62 ms` | `1.0032` | **100% rejected** |
| EPYC-Milan `down` `M=128` | `1025.35 vs 1055.67 ms` | `0.9713` | `404.02 vs 404.16 ms` | `0.9996` | **100% rejected** |

- **Zero GPU advantage for legal `A = 0` mining**: across all 8 GPU configurations, `max c_eff_kernel = 1.0031` (`<= 1.02`), confirming that skipping activation addition saves negligible work when `W` is committed as a dense, structurally admissible `PTQ1_0` weight.
- **100% rejection of inadmissible strategies**: stacked-$H$ (`A = B = 0`), Walsh-Hadamard `H_128` (full rank 128, off-diag 32, Kronecker unfolding rank `1 < 12`), permutation matrices (full rank 128, off-diag rank `<= 10 < 24`), rank-32 weights, and zero weights are all unconditionally rejected by `verify_ptq1_block` and `verify_lpn_block`.

---

## 6. Live 20-Block GPU Chain Simulation (ASERT + `BountyPool`)

Using `down` (`17408 × 5120`, `T = 16`, `TM = 16`, NH fast mode) alternating 1-plane `LPN-PoUW` and 5-plane MLWE `PTQ1_0` jobs:
- **ASERT parameters**: target spacing `200 ms`, halflife `1000 ms` (5 blocks), anchor initialized `4.0×` easier than equilibrium (`0x0003030303030300`).
- **Convergence**: on RX 6750 XT, as early blocks mined in 1 nonce (`100 ms < 200 ms` spacing), ASERT tightened target monotonically across heights `1..18` down to `0x0001109212121211` (`1.41×` eq, causing `h=12, 14, 16, 18` to require `2, 2, 2, 4` nonces), then relaxed cleanly to `0x0001392363636362` (`1.6246×` eq; `1.5156×` eq on EPYC CPU).
- **Per-block RX 6750 XT GPU times**: 1-nonce `LPN-PoUW` block mine **`15.1–15.8 ms`**, GPU denoise **`3.9–4.4 ms`**; 1-nonce 5-plane MLWE `PTQ1_0` block mine `20.1–21.9 ms`, GPU denoise `8.7–13.9 ms`. Total 20-block wall time (including 3-custodian encryption/masking, commitment, proof generation, verification, settlement, decryption, and 4 adversarial attack tests): **`8.74 s`** on RX 6750 XT (`19.36 s` on 32-core EPYC).
- **Escrow, Slashing & Conservation**: 20/20 highest-`reward/MAC` jobs settled with exact cleartext output; 4/4 injected attacks (height 2: forged `LPN` `Y`; height 5: forged `MLWE5` `Y5`; height 10: tampered winning tile; height 15: self-chosen loose target) rejected **before decryption** and slashed (`400` burned from attacker bond); 19 expired decoy jobs refunded to clients; exact ledger conservation held at every block.

---

## 7. Reproduction

```bash
# 1. Compile SPIR-V variants (dpw_mine TM in {16, 32, 64, 128}; lpn_pouw TM in {16, 32, 64}, Vulkan 1.3 dot4)
for tm in 16 32 64 128; do
  glslangValidator -V --target-env vulkan1.3 -DDPW_DOT4 -DTM=$tm ../dark-pouw/dpw_mine.comp -o /tmp/spv/dpw_mine_tm${tm}_dot4.spv
done
for tm in 16 32 64; do
  glslangValidator -V --target-env vulkan1.3 -DDPW_DOT4 -DTM=$tm ../dark-pouw/lpn_pouw.comp -o /tmp/spv/lpn_pouw_tm${tm}_dot4.spv
done

# 2. Run unit tests + Lean proof verification
cargo test --manifest-path crates/dark-pouw/Cargo.toml --lib 'lpn_pouw::tests'
cargo test --manifest-path crates/dark-pouw/Cargo.toml --lib 'chain::tests'
cargo test --manifest-path crates/dark-pouw/Cargo.toml --lib 'vulkan_miner::tests'
(cd lean && lake env lean Hfhss/LpnPouw.lean)

# 3. Run GPU benchmark (Mesa RADV) or CPU benchmark
RUSTFLAGS="-C target-cpu=native" cargo build --release --manifest-path crates/dark-pouw/Cargo.toml --bin dark_pouw_chain_bench
VK_DRIVER_FILES=/usr/share/vulkan/icd.d/radeon_icd.x86_64.json \
  crates/dark-pouw/target/release/dark_pouw_chain_bench --mode gpu --spv-dir /tmp/spv --ts 4,16,128,512 --reps 7 --chain-blocks 20 --json gpu.json
crates/dark-pouw/target/release/dark_pouw_chain_bench --mode cpu --synthetic --ts 4,16,128,512 --reps 3 --chain-blocks 20 --json cpu.json
```
