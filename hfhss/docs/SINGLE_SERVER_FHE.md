# Single-Server Non-Interactive Matrix-FHE (`C_127^(7)` 30-Bit RNS-CKKS)

`crates/dark-pouw/src/single_server_fhe.rs` implements **zero-committee, zero-round-trip multi-layer encrypted transformer execution** on a single untrusted server over the Gaussian-period ring
`R = Z[X, W] / (X^n + 1, O_W)` (`O_W = C_127^(7)`, `deg(O_W) = 18`, `N_RLWE = 18 n`) using hardware-native 30-bit RNS primes (`p_j < 2^30`, `p_j = 1 mod 127 * 2n`).

---

## 1. Why Single-Server Leveled Matrix-FHE Works Without Degree-2M Exact Bootstrapping

Earlier exact-integer BFV/BGV explorations hit a hard wall on deep nonlinear circuits because exact digit-retain bootstrapping modulo a multi-bit plaintext modulus requires a degree-`2,064,385` Hermite interpolation polynomial. Following **Terrazzo** (`ePrint 2026/1870`, Gentry–Lee Matrix-FHE with slice-tiled execution and expansion-free plaintexts), **MOAI** (`ePrint 2025/991`, consistent column/channel packing and rotation-free inner-product reductions), and **THEMIS/Sylph** (`ePrint 2026/2264`, exact integer GEMM over ciphertext coefficients):

1. **Zero-Rotation, Zero-Limb Plaintext-Weight GEMMs (`coeff_gemm_residues`):**
   - Each channel ciphertext packs `9 n` real token slots (`18` independent sequences of length `n / 2`; at `n = 1024`, `9,216` tokens per pass).
   - Because RLWE decryption `(b, a) -> b + a s` is `Z`-linear, multiplying `k` channel ciphertexts by a quantized `int8` matrix `W` (`k x n_out`) executes as one single-limb 32-bit integer GEMM per active 30-bit RNS prime (`0` key switches, `0` slot rotations, `0` ring expansion, and **`0` RNS limbs consumed** on `W_1, W_2, W_Q, W_K, W_V`).
2. **2-Limb-Per-Layer Scale-Grafted Gated FFN / Bilinear SwiGLU (`eval_ffn_layer`):**
   - `U = X W_1 + b_1` and `V = X W_2 + b_2` remain at `scale = Delta * w_quant` (`0` `ModDown`s).
   - Token-wise Hadamard gating `G = U ⊙ V` runs one `R`-sized `s^2` relinearization and drops `k_drop` primes (`1` 30-bit limb in `Fast30`, `2` limbs in `Flooded60`), landing at elevated intermediate scale `~ Delta * w_quant^2` (giving `w_quant^2 ~ 9,216x` finer intermediate rounding precision than rescaling `U, V` early).
   - Down-projection `G W_out` multiplies by the scale-grafting integer `s_int = round((Delta * q_div) / (G.scale * w_quant))` before dropping `k_drop` limbs, locking the output scale back onto `Delta` so residual addition `Enc(H W_out + b_out) + Enc(X)` accumulates **zero cross-layer scale drift** across consecutive layers with **zero client interaction**.
3. **MOAI-Style Rotation-Free Cross-Channel Attention Inner Products (`eval_causal_attn_layer`):**
   - Causal sequence shifts `X -> X^{5^{-tau}}` execute via zero-level Galois key switches (`0` data limbs consumed).
   - Cross-channel dot products `S^{(tau)} = sum_{c=0}^{d_head - 1} Q_c ⊙ K^{(tau)}_c` and value aggregations `sum_{tau} S^{(tau)} ⊙ V^{(tau)}_c` sum in 128-bit registers across channels/offsets *before* a single hoisted relinearization + `ModDown`, requiring **zero slot rotations** for inner-product reductions (`3 * k_drop` limbs per attention sub-layer; `5 * k_drop` limbs per full Attention + Gated-FFN layer).
4. **Non-Ping-Ponging Deterministic Canonical-Norm Budget Tracking (`CkksChannelCt`):**
   - Using the exact Gaussian-period embedding bounds `||Phi||_inf = 42.8155` and `||Phi^{-1}||_inf = 1.04001`, plus a public worst-case bound on the secret norm from the key distribution, `CkksEngine` tracks `slot_err_bound` natively in canonical slot space (`tau(a * b) = tau(a) ⊙ tau(b)` with factor `1.0`) and checks `total_coeff_bound < Q_lvl / 2` before every rescale and decryption.

---

## 2. `IND-CPA^D` Security at the Client Output Boundary (`ePrint 2020/1533`)

Raw approximate CKKS decryption `(Delta * m + e_eval) / Delta` is **not** `IND-CPA^D` secure: in `R = Z[X, W]/(X^n + 1, O_W)` where `q_0 = 1 mod 127 * 2n` splits `R` into `18 n` linear evaluation points, a **single** unrounded decryption of a known plaintext recovers `e_eval` bit-for-bit and recovers `100%` of `sk.s` via pointwise NTT division `(fwd_r(round(dec * scale)) - b[0]) * a[0]^{-1} mod q_0` (demonstrated live in `c127_bootstrap::tests::unrounded_decrypt_coeffs_leaks_full_secret_key_in_one_query_while_indcpad_blocks_it` and `single_server_fhe::tests::negative_unrounded_channel_decrypt_leaks_secret_key_projection_while_flooded60_and_grid_block_it`).

`single_server_fhe.rs` closes this channel with three explicit `IndCpaDBoundary` modes:

| Boundary Policy | Mechanism | Target Regime |
| --- | --- | --- |
| **`OneShotEphemeral`** | Only accepted by `EphemeralSessionClient::decrypt_once_indcpad(self, ...)` (moves `self` by value, rejects sessions that encrypted `> 1` input, and immediately volatile-zeroizes `sk.s` & `sk.s_eval` via `Drop`); statically rejected on borrowed `&SecretKey` decryptors | Single-client / single-batch private inference (`Fast30`, `Delta ~ 2^30`) where the session key is never reused |
| **`NoiseFlooding { stat_sec_bits }`** | Uses strictly **client-computed** `ClientChannelBudget` (`compute_circuit_budget`, ignoring all server-returned ciphertext metadata), reconstructs exact 512-bit integers `c_int` via Garner CRT (`BigSigned8`, sign chosen by mask), and adds constant-time order-4 B-spline integer noise `U_1 + U_2 + U_3 + U_4 - 2(W - 1)` (`U_i` uniform on `[0, W)`, `W = 2^w >= 2^stat_sec_bits * e_max * sqrt(0.8 * channels * 18 * ring_n)`, `e_max = floor(client_err_bound) + 1`) with a branch-free two's-complement add, **over `Z` before `f64` conversion** | Multi-query / shared-key outputs (`Standard128Flooded60`, double-limb `Delta ~ 2^60` over pure 30-bit primes) |
| **`QuantizedGrid { step }`** | Validates canonical RNS residues `< p_j` and expected `(channels, level)`, verifies `client_budget.slot_err_bound / expected_scale < 0.25 * step` purely from client circuit bounds, and rounds onto `k * step` | Outputs whose ideal values lie on the specified lattice with a certified rounding margin |

---

## 3. `[Measured]` 32-Core CPU Benchmarks (historical 13-prime `n = 1024` chains: `130.5`-Bit Classical Core-SVP)

Measured via `cargo run --release --example single_server_fhe_bench` on a 32-core AMD EPYC host (32 worker threads, background load average `8.4–9.4`; the historical benchmark profile measures **`130.5`-bit classical / `118.5`-bit quantum Core-SVP** at `n = 1024`, `N_RLWE = 18,432`, `13` x 30-bit primes, `log2(Q P) = 389.9` bits, verified with `spikes/compact_mlwe_lwe_estimate.py`):

| Benchmark Suite (`0` Custodians, `0` Client RTTs) | Active Tokens |Dims (`d_model / d_ff`) | RNS Limbs (`in -> out`) | Server Total (`ms/tok`) | Upload / EVK / Download | Empirical Err / Headroom | Accuracy vs. Quantized Plaintext |
| --- | ---: | --- | :---: | ---: | --- | --- | --- |
| **1. `4`-Layer Gated-FFN / Bilinear-SwiGLU** (`Fast30`, `OneShotEphemeral`) | `9,216` (`18 x 512`) | `64 / 128` | `11 -> 3` (`-8` of `11+2`) | **`9.59–11.01 s`** (**`1.04–1.19 ms/tok`**) | `47.25` / `9.43` / `27.00 MiB` | `15.61b` / **`60.80b`** (`58.43b` worst-case) | `max_err = 4.18e-4`, `rel_l2 = 3.16e-4`, **`cos = 0.999999969`** |
| **2. `2`-Layer Causal-Attn (`W=4`) + Gated-FFN** (`Fast30`, MOAI `0`-rot dots) | `9,162` (`18 x 509`) | `32 / 64` (`d_h = 16`) | `12 -> 2` (`-10` of `12+1`) | **`13.80 s`** (**`1.51 ms/tok`**) | `25.31` / `41.13` / `9.00 MiB` | `13.35b` / **`31.40b`** (`0.25b` worst-case) | `max_err = 3.67e-4`, `rel_l2 = 3.25e-4`, **`cos = 0.999999963`** |
| **3. Historical two-layer flooding run** (`Flooded60`, `sigma = 2^16 * B`) | `9,216` (`18 x 512`) | `64 / 128` | `11 -> 3` (`-8` of `11+2`) | **`6.32 s`** (**`0.69 ms/tok`**) | `47.25` / `9.43` / `27.00 MiB` | `13.62b` / **`31.55b`** (`29.70b` worst-case) | `max_err = 1.73e-3`, `rel_l2 = 2.10e-3`, **`cos = 0.999997806`** |

The production filter accepts up to 11 total 30-bit primes at `n = 1024` (`PqSecurityClass::Standard128Compact`) and 21 at `n = 2048` (`PqSecurityClass::Standard128Deep`); `SingleServerProfile::standard128_compact` / `standard128_deep` construct only chains inside a class, and `check_policy` refuses a longer chain at either degree under every `ProfilePolicy` outside test builds (the historical 13-prime constructor `historical_13prime_n1024` exists only under `#[cfg(test)]`). For uniform ternary secrets, CBD(1) errors, and up to $2^{24}$ samples, the smaller of the primal uSVP and dual estimates at these endpoints is 130.8 and 139.8 quantum bits, respectively, using $0.257\beta$ and deducting $\log_2(18n)$ for automorphisms. These are model estimates. The 13-prime profile at `n = 1024` falls below the 128-bit quantum threshold. The historical `sigma = 2^16 B` run has about 5.9 bits of joint margin over 64 × 18,432 coefficients. The flooding sampler is constant-time: each coefficient reads exactly 8 XOF words, sums four masked 128-bit draws, and is added to `c_int` by one carry chain over 512-bit two's complement; the centred Garner reconstruction computes both signs and selects by mask. The residual timing surface is the hardware `div` latency of the `%` reductions inside Garner. The earlier exact Karney sampler remains only as a `#[cfg(test)]` reference.

Why the width is joint and still `sqrt(N)`: for the order-4 B-spline `B_W`, exact enumeration gives `W^2 H^2(B_W, B_W + 1) <= 0.3928 < 0.4` for every `W >= 16` (decreasing towards the continuous limit `0.3895`; test `bspline4_hellinger_shift_constant_is_certified_by_exact_enumeration`). Cauchy-Schwarz over unit steps gives `H^2(B_W, B_W + e) <= 0.4 e^2 / W^2`, Hellinger affinity multiplies over the `N = channels * 18 * ring_n` independent coordinates, and the statistical distance between the flooded output and its simulation is at most `sqrt(0.8 N) e_max / W <= 2^-stat_sec_bits`. The noise is bounded (`|z| <= 2 W`), so the modulus check adds no tail factor. Its standard deviation is `W / sqrt(3)`.

The historical flooding row measures scalar Gaussian noise at a smaller width. Precision and decryption timing for the joint-vector B-spline policy require a separate measurement.

Per-layer server latency shrinks monotonically as `ModDown` drops top RNS primes (e.g., Suite 1 on 32 threads: Layer 0 `3.70 s` at `lvl 11->9` -> Layer 1 `2.61 s` at `lvl 9->7` -> Layer 2 `1.88 s` at `lvl 7->5` -> Layer 3 `1.37 s` at `lvl 5->3`). Client encryption takes `74–144 ms` and client decryption takes `22–45 ms`.

---

## 4. Honest Architecture Comparison: Single-Server FHE vs. `DPW_NONLIN=0` vs. `DPW_NONLIN=1` 3PC

| Dimension | Single-Server Matrix-FHE (`single_server_fhe.rs`) | `DPW_NONLIN=0` Sovereign (`0`-Committee) / Thin-Client (`3`-Custodian) | `DPW_NONLIN=1` Malicious 3PC (`Ext2(p61) x Ext2(m61)`) |
| --- | --- | --- | --- |
| **Trust Assumption** | **Zero committee (`1` untrusted server)**; confidentiality relies strictly on `>= 128`-bit RLWE (`N = 18,432`) | **Sovereign (`0`-committee):** `1` untrusted miner (`Settled` pre-decrypt), `0` custodians.<br>**Thin-client:** `<= 1` of `3` corrupt custodians (`ePrint 2025/1781` MPC rounding) | **Honest majority (`<= 1` of `3` corrupt custodians)**; if `2` of `3` collude, privacy is lost |
| **Interactivity Between Layers** | **`0` client round-trips** across all provisioned layers; **`0` inter-server rounds** | **`1` round-trip per linear block** (sovereign client or 3-custodian `threshold_decrypt` evaluates exact nonlinearities locally) | **`0` client round-trips**, but **`109–179` inter-custodian network rounds/layer** (`3.19 GB` online on 27B Layer 0) |
| **Nonlinearities Supported** | Degree-2 polynomial / bilinear SwiGLU & quadratic sliding-window attention; exact `RMSNorm` / `Softmax` or `> 8` layers requires bootstrapping (`ePrint 2026/1870`) | **Exact arbitrary nonlinearities** (`RMSNorm`, `SiLU`, full `Softmax`, Gated-DeltaNet, MTP sampling) in `fp32`/`bf16` | **Exact spline/protocol nonlinearities** (`RMSNorm`, guard-bucket `SiLU`, `8k` Softmax, parallel-prefix Gated-DeltaNet; `0/4` greedy mismatch on 64L 27B) |
| **Throughput & Latency Regime** | **High-batch throughput** (`9,216` tokens packed/pass: `0.69–1.51 ms/tok` on 32c CPU for `d=32..64`, `2–4` layers); single-token latency equals full-batch latency (`6.3–13.8 s` CPU) | **Fastest single-sequence LLM inference**: `11.80 TOPS` GPU `PTQ1_0` / `9.92x` `M31` `LPN-PoUW`, full **64L Bonsai-27B in `13.19 s/tok`** on RX 6750 XT | **Full 64L 27B without client work**, `64.8 s` Layer-0 (48 tok) / `92.2 ms/tok` Gated-DeltaNet decode across 3 LAN/WAN procs |
| **Active Verifiability** | `verify_before_indcpad_decrypt` checks the returned ciphertext before `sk` is read: exact `(channels, level)`, canonical residues, and with a client-secret `FreivaldsProbeConfig` a transcript (`VerifiedEvalEnvelope`) whose plaintext-weight GEMM stages pass ring Freivalds probes (`<= (2/p)^probes` per limb) and whose tensor stages are recomputed exactly. Relinearization, key switching and `ModDown` are `Opaque` stages: counted, refused under `require_full_coverage`, not checked | **Active pre-decrypt settlement (`< 2^-182` `p61*M61` / `< 2^-123` `LPN-PoUW`)** + on-chain `PTJ1` single-column fraud proofs | **Active `< 2^-121.97` `Ext2` SPDZ MACs** aborting before opening any corrupted wire |
| **When to Choose** | Zero-trust single-server APIs, batched 2–4 layer encrypted adapters/classifiers/blocks where running a 3-party committee or per-layer client loop is unacceptable | Full-depth 27B+ frontier LLM inference when either the client has local CPU/RAM for activations (sovereign) or a 3-custodian threshold-decrypt bridge is available | Full-depth 27B+ non-interactive client sessions with exact nonlinearities and verifiable unlearning (`1,072 B` `ErasureReceipt`) under a 1-of-3 custodian committee |

### Explicit Scope & Limitations of `single_server_fhe.rs`
1. **Leveled depth ceiling (no server-side CKKS `EvalMod` bootstrap yet):** Without server-side `CtS -> EvalMod -> StC` bootstrapping (`ePrint 2026/1870`), depth is bounded by the initial RNS chain (`3` gated FFN layers on the 11-prime `n = 1024` chain; `2` full Attention+FFN layers or `3` gated FFN layers at 60-bit scale on the 21-prime `n = 2048`, `N = 36,864` chain).
2. **Polynomial activations & variance control:** Because exact `RMSNorm` division is not evaluated inside the leveled polynomial circuit, multi-layer blocks require residual-normalized (`1 / sqrt(d)`) weights and polynomial/bilinear gating (`(X W_1 + b_1) ⊙ (X W_2 + b_2)` and quadratic attention) so cleartext activation norms remain bounded across layers.
3. **Server integrity.** The output policies assume an honestly evaluated circuit. An ephemeral key limits key reuse. Flooding assumes the client-derived error budget applies to the returned ciphertext. `verify_before_indcpad_decrypt` (Section 6) closes this for circuits made only of plaintext-weight GEMMs and tensors (for example a linear adapter or classifier head, verified end to end under `require_full_coverage`). For circuits with relinearization, key switching or `ModDown`, those steps stay unverified and an active server can still shift the error past the client budget there.

---

## 5. Per-Request `OneShotEphemeral` 1-Limb Ingress Uplift & 1-Scalar `RMSNorm` Refresh

`crates/dark-pouw/src/partial_uplift.rs` (formalized in `lean/Hfhss/PartialUplift.lean`) reduces client upload and enables real `RMSNorm` across multi-layer `Fast30` blocks when keys are strictly scoped to one request (`OneShotEphemeral`, consumed by value and volatile-zeroized on drop):

1. **Gap-Rich 1-Limb Ingress Uplift (`ModRaise -> KS -> Trace_X -> CoeffToSlot_W -> Chebyshev EvalWrapStrip`):**
   - The client samples a sparse subring encapsulation secret `s_sparse = s_0(X) · 1_{O_W}` (Hamming weight `h = 32..64`, where `1_{O_W} = -sum_w eta_w` acts as the exact identity in `O_W`, eliminating the `rho_W = 14` basis expansion) alongside the full `18 n`-dimensional working key `s_dense`.
   - Encrypting gap-rich `INT5`/`INT6` activations (`|Delta_in · m + e_0| / q_0 <= 1 / (8 pi)`) modulo only the bottom 30-bit prime `q_0` cuts upload bandwidth by **`10×`–`18×`** (`17.3 KiB/ch` at `n = 256`, `67.5 KiB/ch` at `n = 1024`, `135.0 KiB/ch` at `n = 2048` vs `2.43 MiB/ch` at 18 limbs).
   - `ModRaise` from `q_0` to `Q_L` yields exact integer wrap `|I| <= floor(h / 2) + 1 <= h + 1` (`PartialUplift.lean::modRaise_wrap_bound`). After key-switching `s_sparse -> s_dense` at `Q_L`, `Trace_X` (`0` depth) and a 1-limb hoisted `CoeffToSlot_W` move coefficients into slots, where an even Chebyshev polynomial plus double-angle squarings strips the wrap.
   - **Default `EvalWrapStrip` is `P_12` (`K = 12`, `9` limbs, `WrapStripSpec::for_sparse_h32`)**, max error `1.05e-4` against `sin(2 pi x) / (2 pi)`. Each coefficient's wrap is `b_0 / q_0` plus a sum of `h` uniforms on `[-1/2, 1/2]`; the Chernoff bound `wrap_clip_log2_bound` gives `Pr[|I| > 12] <= 2^-48.8` per coefficient and `<= 2^-29.6` for a whole 16-channel `n = 2048` ciphertext. `for_sparse_h32_deterministic` (`K = 17 = floor(h / 2) + 1`, `P_12` + 5 squarings, `10` limbs, max error `3.7e-6`) cannot clip at all. The old `P_6` (`K = 5`, `7` limbs) is `for_sparse_h32_p6_clipping`: the wrap sum has standard deviation `sqrt(h / 12) = 1.63`, so `|I| > 5` is a `3.1`-sigma event (about `2e-3` per coefficient, hundreds of coefficients per 8-channel `n = 2048` ciphertext), consistent with the maximum `|I| = 8` in the measured runs below.
   - Limb budget (`uplift_block_limbs`, checked before the block runs): `P_12` on the `18+3` chain leaves room for `[GDN, RMSNorm, GDN]` (`18 -> 17 -> 8 -> 3 -> 1`); `P_6` keeps the 3-GDN cadence (`18 -> 17 -> 10 -> 2 -> 1`) at the cost of tail clipping. Tail-free 3-GDN blocks need one more data limb than the certified 21-prime chain provides.
2. **1-Scalar Bottleneck `RMSNorm` Refresh & 4-Layer Reset Cadence (`256 -> 16` WAN hops):**
   - `inner_product_hoisted_limbs(&u, &u, ...)` extracts `s = sum_c u_c^2` across all `d_model` channels into **1 single ciphertext** (`5,120×` smaller than vector bootstrapping at `d_model = 5120`, `0` slot rotations, `1` limb).
   - Supports both **1-scalar multiplicatively blinded client micro-assist** (`Enc(alpha^2 · (mean(u^2) + eps))`, `1` limb on `u`) and **0-RTT server-side refresh** (Chebyshev-3 + 2-step Newton-Raphson polynomial on `1` ciphertext: `1.77 s`, `cos = 0.999974` at `n = 256, d = 16`; plus a ROSETTA-style `4 × 32` adaptive segmented piecewise-linear LUT achieving `1.995e-4` max relative error over `[0.04, 4.0]`).
   - Running `[GDN_0 -> RMSNorm -> GDN_1 -> RMSNorm -> GDN_2]` (`8` limbs: `10 -> 2`) followed by 1-limb egress `ModSwitch` (`2 -> 1`) and client Softmax resets FHE noise to `0` at every `i % 4 == 3` boundary (`PartialUplift.lean::cadence4_envelope_depth_independent`), reducing 64-layer WAN hops from `256` to `16`.
   - Measured on 32-core EPYC Milan ([`validation/results/partial_uplift_c127_bench.json`](../validation/results/partial_uplift_c127_bench.json)):
     - Production `n = 2048` (`18+3`, `139.8`-bit PQ, `h = 32`, `d = 8/16`, measured with `P_6`): `18.0×` upload compression (`1,080 KiB` vs `19,440 KiB`), `max |I| = 8 <= 17`, uplift `71.9 s` (`cos = 0.9824`), 3-GDN + 2-RMSNorm `5.86 s` (`cos = 0.9836`), 1-limb decrypt `15.5 ms`. The `P_6` tail clipping explains part of the `0.98` cosine. The tail-free `P_12` suite (`prod_n2048_18p3_h32_p12_2gdn_1rmsnorm` in `examples/partial_uplift_c127_bench.rs`) has not been measured yet.
     - Compact `n = 256` (`18+3`, `h = 32`, `d = 8/16`): `18.0×` upload compression (`135 KiB` vs `2,430 KiB`), uplift `27.5 s` (`cos = 0.9993`), 3-GDN + 2-RMSNorm `1.94 s` (`cos = 0.9992`), 1-limb decrypt `2.66 ms`.

---

## 6. Pre-Decrypt Verification Against an Actively Malicious Server

`single_server_fhe::verify_before_indcpad_decrypt(ring, client_input, client_budget, envelope, probe)` returns a `VerifiedCiphertext`, the only input `EphemeralSessionClient::decrypt_verified_indcpad` / `decrypt_once_verified_indcpad` accept, and those refuse a budget other than the one the ciphertext was checked against.

1. **Shape (always):** channel count and level equal the client's `ClientChannelBudget`, and every residue of every limb is canonical (`< p_j`).
2. **Transcript (with a `FreivaldsProbeConfig` whose seed the server never sees):** `VerifiedEvalEnvelope.stages` is a DAG over node `0` (the client's own input ciphertext) that must end at the returned ciphertext.
   - `EvalStage::Linear { input, w_i8, k_out, output }`: per limb and per component, `probes` checks of `sum_o r_o <rho, y_o> == sum_c (W r)_c <rho, x_c>` with fresh client-secret `r`, `rho`. A wrong output passes one probe with probability `<= 2/p` (`p > 2^29`); `4` probes give `< 2^-112` per limb. Cost `O((k_in + k_out) * 18 n)` per probe instead of `O(k_in * k_out * 18 n)`.
   - `EvalStage::Tensor { lhs, rhs, d0, d1, d2 }`: the ring tensor in the evaluation representation is pointwise, so it is recomputed exactly.
   - `EvalStage::Opaque { output }`: relinearization, key switching, `ModDown` and bias steps. Only canonical form is checked; `require_full_coverage` refuses them.

Refuting test: `single_server_fhe::tests::verify_before_indcpad_decrypt_catches_a_malicious_server` (one changed GEMM residue, a forged tensor component, non-canonical residues, wrong level or channel count, a transcript detached from the output, opaque steps under full coverage, and a budget swap at decryption).

---

## 7. Track 2 `@ fhe(K; ν)` Tropical Noise Carrier

`c127_coeff_gemm::C127TropicalNoiseCarrier { limbs: K, nu, budget_bits }` is the static grade of a ciphertext wire: `K` 30-bit data limbs left and `nu = ceil(log2(coeff_err_bound))` (`None` is `Inf`). `nu` follows the tropical semiring of `dsig-hypergraph::coeffects::WidthGrade` (`max` join, `+` sequence, `Finite(0)` unit, `Inf` absorbing), so `width_grade_bits()` hands over directly as `WidthGrade::Finite(nu)`. Helpers: `join`, `seq(bits)`, `after_plain_gemm(W)` (`+ ceil(log2 max_col_l1(W))`), `after_add` (`max + 1`). `budget_bits` is the largest `nu` with `2^nu + scale * ||Phi^-1|| * msg_bound < Q_K / 2`.

`ClientChannelBudget::verify_tropical_grade(ring, phi_inv_inf, claimed)` accepts a statically propagated grade only if it names the budget's `K`, its `nu` is at least the budget's own (a smaller static bound would be unsound), it is finite, and it fits `budget_bits`. Refuting test: `c127_coeff_gemm::tests::tropical_noise_carrier_grades_and_budget_verification`.
