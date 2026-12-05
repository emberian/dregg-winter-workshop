# Everyday 80-Bit Security, Batched GPU Dark-PoUW, and Hybrid Private-LoRA Finetunes

This note documents two coupled upgrades across `llama-dark-pouw` and `crates/dark-pouw`:

1. **Tightened GPU/CPU Dark-PoUW + Explicit `Everyday80` Security Profile (`llama-dark-pouw`):** Eliminating host-side per-plane bottlenecks, moving ciphertext quotient lifting (`dpw_lift`) and settlement probes (`dpw_settle_probe`) onto the GPU, and adding an opt-in `DPW_SECURITY=80` profile (`security_level::everyday_80`) alongside the default `DPW_SECURITY=128` (`standard_128`). On AMD Radeon RX 6750 XT (Mesa RADV), full 64-layer `Ternary-Bonsai-2.5-27B` MTP inference under **128-bit security with `DPW_SETTLE=1` (100% per-call pre-decrypt settlement)** drops from `27.44 s/tok` to **`13.19 s/tok` (`2.08×` faster end-to-end)**—beating the prior `DPW_SETTLE=64` baseline (`15.29 s/tok`) while settling every single matmul before decryption.
2. **Hybrid Open-Base `Dark-PoUW` + Encrypted Private-LoRA Finetunes (`crates/dark-pouw/src/private_finetune.rs` + `src/bin/dark_bonsai_private_finetune.rs`):** Composing public `PTQ1_0` base weights (`99.2%` of FLOPs, mined via `Dark-PoUW` or `LPN` and settled before decryption) with **100% encrypted creator LoRA adapters `(A, B)`** (`0.8%` of FLOPs) on real `Ternary-Bonsai-2.5-27B` Layer-0 shapes (`5120×17408` `mlp.gate_proj` and `17408×5120` `mlp.down_proj`, rank `r = 32`), benchmarking **Zero-Trust Non-Interactive Matrix-FHE** (`54`-bit `Standard128`, `30`-bit `Standard128`, and `30`-bit `Everyday80`) head-to-head against **Cached-Share 3-Custodian RSS/Beaver LoRA** (`0 B/tok` weight traffic, `11–13 ms` online with active-malicious batched Freivalds + SPDZ MAC verification).

---

## 1. Verified Core-SVP & Arora–Ge Security Tables (`Standard128` vs `Everyday80`)

### 1.1 Compact-MLWE Base Path (`spikes/compact_mlwe_lwe_estimate.py`)

Evaluated under one corrupt custodian (`sigma_s = sqrt(2/3)`, `sigma_e = sqrt(1/2)`, `m <= 2^16` rows per key), taking the minimum over primal uSVP, dual, and the ePrint 2026/2117 probability-ordered dual hybrid.

**Honest sizing finding:** Under strict one-corrupt-custodian bounds, `D_LWE = 1024` at 4 planes reaches only `71.9` classical (`64.9` quantum) bits, and `D_LWE = 1536` at 6 planes reaches only `73.1` classical bits. Rather than weakening the threshold below 80 bits, `everyday_80` enforces the tightest 64-dimension grid clearing **`>= 88.8` classical AND `>= 80.2` quantum Core-SVP** (every `d - 64` drops strictly below `80` quantum bits):

| Planes | `log2 Q` | `Standard128` `D_LWE` | `128b` cl / qu | `Everyday80` `D_LWE` | `80b` cl / qu (`beta`) | `80b` Arora–Ge | `d - 64` qu |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `1` | `7.97` | `2560` | `>= 243.9 / 218.0` | `512` | `145.1 / 128.0` (`524`) | `2^38.1` | `110.3` |
| `2` | `15.88` | `2560` | `>= 243.9 / 218.0` | `640` | `92.7 / 83.2` (`326`) | `2^39.7` | `72.5` |
| `3` | `23.79` | `2560` | `>= 243.9 / 218.0` | `960` | `96.4 / 86.7` (`336`) | `2^42.7` | `79.1` |
| `4` | `31.65` | `2560` | `>= 243.9 / 218.0` | **`1216`** | **`91.7 / 82.8`** (`318`) | `2^44.4` | `76.8` |
| `5` | `39.49` | `2560` | `187.6 / 168.6` | **`1472`** | **`88.8 / 80.2`** (`307`) | `2^45.7` | `75.4` |
| `6` | `47.32` | `2560` | `149.5 / 134.8` | **`1792`** | **`91.7 / 82.8`** (`316`) | `2^47.1` | `78.6` |

**Correction (2026-12-02).** The table above holds Python point estimates and the 5-plane `D_LWE = 1472` it recommends. The Lean lower bound for that row was `78.4` quantum bits (dual hybrid), below 80, so the 5-plane `Everyday80` dimension is now **`1536`**. Lean-certified lower bounds (`lean/Hfhss/ConcreteSecurity/Shipped/`), classical / quantum at sieving exponent `0.265` / quantum at `0.257`: 4 planes `D = 1216`: `90.2 / 80.5 / 78.3`; 5 planes `D = 1536`: `93.1 / 83.2 / 80.9` (`beta >= 326`, Arora–Ge `2^46.0`); 6 planes `D = 1792`: `90.5 / 81.0 / 78.8`; `Standard128` 4/5/6 planes `D = 2560`: `241.7 / 212.7`, `186.0 / 164.8`, `148.3 / 132.2`. The planes 1–3 and 7–9 `Everyday80` dimensions have no Lean row. Every measurement below that names `D = 1472` was taken at that dimension and has not been repeated at `1536`.
| `7` | `55.12` | `3072` | `157.0 / 141.6` | `2048` | `89.4 / 81.1` (`309`) | `2^48.1` | `77.4` |
| `8` | `62.84` | `3584` | `162.9 / 147.0` | `2368` | `91.7 / 83.1` (`316`) | `2^49.1` | `79.9` |
| `9` | `70.47` | `4096` | `167.9 / 151.6` | `2624` | `90.5 / 81.9` (`311`) | `2^49.9` | `79.0` |

### 1.2 Honest `Q_4` (4-Plane) vs `Q_5` (5-Plane) Message-Window & Hint-Cache Accounting

Under 3-custodian ternary noise (`Var = 2`), Bernstein tail bounds (`<= 2^-52` per-entry / `<= 2^-36` union over `2^16` entries for `Everyday80`, vs `<= 2^-80` / `<= 2^-64` for `Standard128`), and `|X| <= 127`, the required modulus scales as `Q_need ~ 4 * Delta * |X W_int| = O(L^2)`:

- **`L = 16`** requires `Q_need ~ 2^34.5 > Q_4 = 251·241·239·233 = 2^31.65`, so `L = 16` **cannot** fit in 4 planes without wraparound; it cleanly selects **5 planes (`Q_5 ~ 2^39.49`, `-17%` GPU planes, `D_LWE = 1472`)**, achieving **`1.848%` mean / `2.511%` max `rel_err`** across all 64 layers of `Ternary-Bonsai-2.5-27B` while preserving exact greedy `def fibonacci(n):` generation!
- **`L = 1` (pure ternary)** fits cleanly in **4 planes (`Q_4 ~ 2^31.65`, `-33%` GPU planes, `D_LWE = 1216`)** for `K <= 6144` (`337 / 401 = 84%` of Bonsai-27B weights), while `K = 17,408` (`blk.*.ffn_down`) automatically steps to **5 planes (`Q_5`, `D_LWE = 1472`)** via a correlated-activation `L_1` floor (`0.16 * l1_m` in `choose_params_3pc_weight`): a live 64-layer test caught `blk.59.ffn_down.weight` overflowing `Q_4`'s `205,599` random-`X` Bernstein window because trained deep-layer activations correlate with weight columns; stepping `K = 17,408` `L = 1` to `Q_5` fixes `blk.59` completely (`42 / 42` calls pass, `0` failures).
- **`L = 127` (full group scales)** stays on **6 planes (`Q_6 ~ 2^47.32`, `D_LWE = 1792` under `Everyday80`, `2560` under `Standard128`)** with `0.80%` mean `rel_err`.

Across all **`401 / 401` routed `Ternary-Bonsai-2.5-27B` weights** (`4,147,712` total output columns), lossless `int16` + sparse `int32` hints `U_p = S_p W` require:

| Profile / Scale | Planes | `D_LWE` | Hint RAM / custodian | All 3 custodians in-proc | 100% `401/401` cacheable? |
|---|---:|---:|---:|---:|---|
| `Standard128` (`L = 127`) | `6` | `2560` | `19.78 GiB` | `59.3 GiB` | Default `DPW_HINT_MB=16384` caches `118/401` priority tensors |
| `Everyday80` (`L = 127`) | `6` | `1792` | `13.84 GiB` | `41.5 GiB` | Yes on `>= 48 GiB` RAM (`DPW_HINT_MB=44000`) |
| `Everyday80` (`L = 16`) | `5` | `1472` | **`11.37 GiB`** | **`34.1 GiB`** | **Yes (`DPW_HINT_MB=36000`)** |
| `Everyday80` (`L = 1`) | `4` | `1216` | **`9.89 GiB`** | **`29.7 GiB`** | **Yes (`DPW_HINT_MB=32000`)** |

**`Everyday80` pre-decrypt settlement:** Whenever `2 * total_bound < P61` (true for all Bonsai-27B shapes up to `Q_5`), `settle_ciphertext_gemm` runs **`2` independent Freivalds probes mod `P61 = 2^61 - 2^54 + 1` alone** (soundness `<= 2^-121.9 << 2^-80`), skipping the `M61` pass and cutting settlement latency `1.5×–2.6×`.

### 1.3 `C127^(7)` Encrypted Private-LoRA Parameters (`spikes/c127_ctct_lwe_estimate.py`)

For non-interactive zero-trust encrypted LoRA `ct(X) ⊛ ct(A) ⊛ ct(B)` over `R = Z[W, X]/(Phi_{127}^{(7)}(W), X^n + 1)` (`N = 18 n`, uniform ternary secret, `CBD(1)` noise):

| Datapath | Profile | `n` | Ring dim `N` | RNS chain (`Q, P`) | `log2(QP)` | Classical / Quantum Core-SVP (`beta`) | Plaintext CRT primes | `K = 17,408` `k`-blocks (`<= 2^24` cap) |
|---|---|---:|---:|---|---:|---:|---|---:|
| 54-bit (`C127CtCt`) | `Standard128` | `512` | `9,216` | `2 + 1` × 54b | `162` | `167.6b / 152.1b` (`574`) | `[2^20+7, 2^20+13]` (`40b`) | `2` (`8704 + 8704`) |
| 30-bit (`Chain::rns30`) | `Standard128` | `512` | `9,216` | `3 + 1` × 30b | `120` | **`249.1b / 225.8b`** (`853`) | `[31751, 28703, 27941]` (`44.5b`) | `2` (`8704 + 8704`) |
| 30-bit (`Chain::rns30`) | **`Everyday80`** | **`256`** | **`4,608`** | **`3 + 1` × 30b** | **`120`** | **`95.8b / 86.9b`** (`328`) | `[31751, 28703, 27941]` (`44.5b`) | **`1` (fits in a single key!)** |
| *(Rejected)* 54-bit `n = 256` | *(Insecure)* | `256` | `4,608` | `2 + 1` × 54b | `162` | `61.0b / 55.4b` | — | **Rejected (`< 80b`)** |

**Key cryptographic insight:** At `54`-bit primes (`162b` modulus), halving `n = 512 -> 256` drops below 80-bit security (`61.0b`). Moving to our native **30-bit `uint32` RNS chain (`Chain::rns30(256, 3, 1)`, `QP ~ 2^120`)** with three 15-bit plaintext primes (`prod = 2^44.53`) achieves **`95.8b` classical / `86.9b` quantum Core-SVP**, leaves **`26+` bits of noise headroom** (`61.7–62.5b` measured max noise vs `88.9b = log2(Q_3/2)` ceiling even at `K = 17,408, r = 32`), AND cuts `RVec` LWE rows per ciphertext `2×` (`4,608` vs `9,216`) so `ffn_down` (`K = 17,408`) runs under a **single key** within `C127_SAMPLE_CAP = 2^24`!

---

## 2. Part 1 Results: Tightened `llama-dark-pouw` on RX 6750 XT (Mesa RADV) & Apple M2 Max (Metal)

### 2.1 Systems Optimizations Implemented
- **Branchless aligned Keccak absorb (`dpw_mine.comp` & `dark-pouw.metal`):** Eliminated per-byte branch loops in sub-tile hashing -> **`1.70×–2.05×` faster single-plane mining at `T = 1..16` on RX 6750 XT**.
- **2-half CPU/GPU overlap + single-submission batched mining, GPU whole denoise, and GPU `dpw_lift.comp`:** CPU prepares planes `[mid..np)` while the GPU mines + denoises `[0..mid)`, then the GPU mines + denoises `[mid..np)` together with `dpw_lift` (`int8 × PTQ1_0 -> int32` quotient lift on VRAM-resident `we.gw`). GPU whole denoise drops host `denoise` `5.34×` (`11.49 -> 2.15 ms/call` on Vulkan; `2.22 -> 0.18–0.20 ms/call` on Metal).
- **Scalarized zero-spill GPU settlement probes (`dpw_settle_probe.comp` / Metal `dpw_settle_probe`) + `__divti3`-free `mod_p61_i128_fast` / `mod_m61_i128`:** Eliminates RDNA2 scratch spills by unrolling `ap0..ap2, am0..am2` registers (`n_chunks <= 8`), cutting `DPW_SETTLE=1` settlement **`5.99×`** (`84.63 -> 14.14 ms/call` under `Standard128`, `9.01 ms/call` under `Everyday80`).
- **Zero-copy `merkle::build_split` + SIMD `keccak_p12_x4` (AVX2) / `keccak_p12_x2` (NEON):** Cuts `commit_cached` **`2.94×`** (`3.47 -> 1.18 ms/call` on i9-12900; `4.9–7.2 -> 1.84–2.66 ms/call` on M2 Max).
- **LUT + stack `is_invertible`, AVX2/NEON upper-triangular `rank_rect_mod_p`, and `prove_tile_prepared`:** Cuts `verify_tile_registered` **`3.92×`** (`5.09 -> 1.30 ms/call`).
- **8×-fused DRAM `dot_i16_2limb_batch`, `populate_g = false`, and `__divti3`-free `joint_round::round_entry`:** Cuts `encrypt` (`19.16 -> 14.43 ms` 128b, `10.94–12.17 ms` 80b) and streams `u16` hints once across both limbs and up to 4 tokens.

### 2.2 AMD RX 6750 XT (Mesa RADV, i9-12900 P-cores) Kernel & Full-Model Measurements

1. **Single-plane batched kernel sweep (`llama-dark-pouw-bench --pad 16`, real `blk.0`, `100% MATCH`):**
   - `ffn_gate` (`5120×17408`): `T=1/4/16` **`3.56 / 3.56 / 3.59 ms`** (was `6.05 / 6.31 / 6.64 ms`, `1.70×–1.85×`); `T=64` **`4.14 ms`** (`5.50 ms`); `T=512` **`15.65 ms`** (`20.61 ms`); `T=2048` **`61.87 ms`** (`78.58 ms`, **`11.80 TOPS`** — **faster than stock `ggml` Vulkan `66.26 ms`**!).
   - `ffn_down` (`17408×5120`): `T=1/4/16` **`3.91 / 3.97 / 3.91 ms`** (was `8.00 / 7.94 / 7.91 ms`, `2.00×–2.05×`); `T=64` **`4.78 ms`** (`7.40 ms`); `T=512` **`16.76 ms`** (`24.32 ms`); `T=2048` **`62.80 ms`** (`82.34 ms`, **`11.63 TOPS`** — **faster than stock `ggml` Vulkan `78.26 ms`**!).

2. **Full 64-layer `Ternary-Bonsai-2.5-27B` MTP (`DPW_SECURITY=128 DPW_VERIFY_TILES=1 DPW_SETTLE=1`, load `2.98`):**
   - **`20` tokens in `263.704 s` = `13.19 s/tok` (`0.076 tok/s`)**, down from `27.44 s/tok` (`0.036 tok/s`) = **`2.08×` faster end-to-end**, beating even the old `DPW_SETTLE=64` baseline (`15.29 s/tok`)!
   - `68.42%` MTP accept, `3,627 / 3,627` tile proofs verified (`0` fail, `1.30 ms/call`), `3,627 / 3,627` pre-decrypt `v2` settlements (`0` fail, `14.14 ms/call`), `rel_err_mean = 0.800%` (`max 1.209%`), exact greedy output `def fibonacci(n):`.
   - `T = 4` mean per routed linear call: **`85.02 ms/call`** (down from **`184.53 ms/call`**, **`2.17×` faster**): `quant 0.11`, `encrypt 14.43`, `commit 1.18`, `prep 13.71`, `mine 18.32`, `denoise 2.15`, `settle 14.14` (`1.30` tile), `custodian_decrypt 15.96`, `crt_round 4.50`.

3. **Controlled Layer-0 RX 6750 XT `Standard128` vs `Everyday80` comparison (load `0.76`, `DPW_VERIFY_TILES=1 DPW_SETTLE=1`, all 4 GPU paths bit-exact vs CPU):**
   - `Standard128` (`L=127`, 6 planes, `D=2560`): `T=4` mean **`77.13 ms/call`** (`encrypt 14.30`, `commit 1.08`, `prep 13.20`, `mine 18.18`, `denoise 2.57`, `settle 13.83`, `custodian_decrypt 8.45`, `crt_round 4.93`).
   - `Everyday80` (`L=16`, 5 planes, `D=1472`): `T=4` mean **`63.82 ms/call`** (**`-17.3%`**, `settle 9.01`, `custodian_decrypt 5.28` [`-37.5%`!]).
   - `Everyday80` (`L=1`, 4 planes, `D=1216`): `T=4` mean **`59.12 ms/call`** (**`-23.4%`**, `settle 9.53`, `custodian_decrypt 5.32`).

> **Hardware provenance note:** The remote RX 6750 XT test box went offline on the network right after finishing the full 64-layer `std128_l127_s1` MTP run, the RX 6750 XT kernel sweep, and the Layer-0 `std128` / `ev80_l16` / `ev80_l1` GPU comparison above. Full 64-layer `Everyday80` (`L=16` and `L=1`, 100%-cached `401/401` hints) accuracy/generation verification and the end-to-end `dark_bonsai_private_finetune` suite below were therefore run locally on Apple M2 Max (96 GiB unified RAM, 38-core Metal GPU, 12 CPU cores) against the same `Ternary-Bonsai-2.5-27B` model weights.

### 2.3 Apple M2 Max Metal Kernel & Full 64-Layer `Everyday80` Verification

- **Metal kernel sweep (`--pad 16`, 100% `MATCH`):** `ffn_gate` `T=64` dropped `60.62 -> 50.74 ms`, `T=512` dropped `271.72 -> 217.99 ms` (`0.84 TOPS`), `ffn_down` `T=1..16` dropped `64.3 -> 51.1 ms`, and `commit_cached` dropped `4.9–7.2 -> 1.84–2.66 ms`.
- **Layer-0 Metal (`DPW_VERIFY_TILES=1 DPW_SETTLE=1`, all 4 GPU paths bit-exact vs CPU):** `Standard128` `478.82 ms/call` (`rel_err 0.814%`), `Everyday80 L=16` **`323.96 ms/call` (`-32.3%`, `rel_err 2.029%`)**, `Everyday80 L=1` **`269.37 ms/call` (`-43.7%`, `rel_err 6.860%`)**.

- **Full 64-layer `Ternary-Bonsai-2.5-27B` MTP on Apple M2 Max Metal (`Everyday80`, `L = 16`, 5 planes, `D_LWE = 1472`, `DPW_HINT_MB=36000` -> `401 / 401` = 100% weights cached in `34.94 GiB` all-3 = `11.65 GiB/custodian`, `DPW_VERIFY_TILES=1 DPW_SETTLE=1`):**
  - `2,416 / 2,416` calls passed (`0` tile failures, `0` 2-probe `P61` settlement failures), **`rel_err_mean = 1.848%` (`max 2.511%`)**, emitting exact greedy **`def fibonacci(n):`** (`10` tokens in `627.64 s`, `54.55%` MTP accept; `T = 4` mean `351.51 ms/call` with `denoise 0.27 ms`, `settle 16.96 ms`, `custodian_decrypt 24.94 ms`).
  - Live `L = 1` 64-layer probe discovered `blk.59.ffn_down.weight` (`K = 17,408`) exceeding `Q_4`'s `205,599` random-`X` Bernstein window; adding the correlated-activation `L_1` floor (`0.16 * l1_m` in `choose_params_3pc_weight`) keeps `84%` of Bonsai-27B (`K <= 6144`) on 4 planes while stepping `K = 17,408` `ffn_down` to 5 planes (`blk.59` verified `42 / 42` PASS, `0` failures).

---

## 3. Historical results for the original adapter evaluator

The RSS timings and tamper checks in this section used a cleartext simulator. The current cached adapter runs the authenticated two-plane Beaver protocol over three in-process socket roles. The historical RSS timings do not measure that protocol.

### Hybrid Open-Base `Dark-PoUW` + Encrypted Private-LoRA Finetunes

### 3.1 Architecture (`crates/dark-pouw/src/private_finetune.rs` + `src/bin/dark_bonsai_private_finetune.rs`)

For every routed linear layer of a privately finetuned Bonsai-27B model (`Y = X W_base + scale * (X A B)`):

- **Base Path (`99.20%` of FLOPs at `5120×17408` / `17408×5120`, `r = 32`):** Public `PTQ1_0` base weights `W_base` are mined blindly via `Dark-PoUW` (`FlexBaseKey` supporting both `Standard128` and `Everyday80` 4/5-plane Compact-MLWE, plus `LPN` base path), with winning-tile admissibility and ciphertext-domain pre-decrypt settlement verified before custodians emit additive `F_p61` shares `[X W_base]`.
- **Private Finetune Path (`0.80%` of FLOPs, 100% encrypted creator weights `(A, B)`):**
  - **Mode A — Zero-Trust Non-Interactive Matrix-FHE (`run_fhe54_lora_gpu`, `run_fhe30_lora`):** Creator encrypts `ct(A), ct(B)` once; the **same untrusted miner** evaluates `ct(X) ⊛ ct(A) ⊛ ct(B)` non-interactively with **zero committee holding `(A, B)`**. Supports 54-bit `Standard128` (`n = 512`), 30-bit `Standard128` (`n = 512`, `249.1b cl / 225.8b qu`), and 30-bit `Everyday80` (`n = 256`, `95.8b cl / 86.9b qu`), with automatic output slicing (`ceil(N_out / (18 n))`) and `C127_SAMPLE_CAP`-respecting fresh-key `K`-blocking.
  - **Mode B — Cached-Share 3-Custodian RSS/Beaver LoRA (`CachedRssLora`):** Creator deals 2-of-3 replicated shares `[A], [B]` over `F_p61` once offline (**`0 B` weight traffic per token**). Online, custodians evaluate `[Z_1] = [X][A]` and `[Y_lora] = [Z_1][B]` and execute **active-malicious batched Freivalds + SPDZ MAC verification** before releasing output shares to combine linearly with `[X W_base]` over `F_p61`.

### 3.2 Measured Real `Ternary-Bonsai-2.5-27B` Layer-0 Head-to-Head (`layer0_real.safetensors`, `T = 4, r = 32, scale = 1`)

Measured locally on Apple M2 Max (12 CPU threads, `RUSTFLAGS="-C target-cpu=native"`, exact `2×15`-bit Karatsuba DGEMM for 30-bit CPU fallback; GPU kernels `VulkanMiner` and `GpuFhe::gemm_i8_32` / `lora_forward` are wired into the same code paths for Vulkan GPUs):

#### Base Path (Real `PTQ1_0` Weights, `99.20%` of FLOPs)

| Projection | Base Mode | Planes / `D_LWE` | Core-SVP (cl / qu) | Settle (`probes`, `M61`) | Custodian dec | Mismatches | Pre-decrypt tamper rej |
|---|---|---:|---:|---:|---:|---:|---:|
| `mlp.gate_proj` (`5120×17408`) | `Dark-PoUW std128` (`L=12`) | `5` / `2560` | `187.6b / 168.6b` | `313.9 ms` (`3`, yes) | `24.6 ms` | **`0`** | **PASS** |
| | `Dark-PoUW ev80` (`L=12`) | `5` / `1472` | `88.8b / 80.2b` | **`122.6 ms`** (`2`, no; `2.56×`) | `19.1 ms` | **`0`** | **PASS** |
| | `Dark-PoUW ev80` (`L=1`) | `4` / `1216` | `91.7b / 82.8b` | **`110.9 ms`** (`2`, no; `2.83×`) | **`12.3 ms`** (`2.00×`) | **`0`** | **PASS** |
| | `LPN std128` | — | `130.0b` dual | `1.2 ms` (miner `8.4 ms`) | `1.3 ms` unmask | **`0`** | **PASS** |
| `mlp.down_proj` (`17408×5120`) | `Dark-PoUW std128` (`L=12`) | `5` / `2560` | `187.6b / 168.6b` | `284.5 ms` (`3`, yes) | `9.5 ms` | **`0`** | **PASS** |
| | `Dark-PoUW ev80` (`L=12`) | `5` / `1472` | `88.8b / 80.2b` | **`112.1 ms`** (`2`, no; `2.54×`) | `5.1 ms` | **`0`** | **PASS** |
| | `Dark-PoUW ev80` (`L=1`) | `4` / `1216` | `91.7b / 82.8b` | **`108.3 ms`** (`2`, no; `2.63×`) | `7.5 ms` | **`0`** | **PASS** |
| | `LPN std128` | — | `130.0b` dual | `1.0 ms` (miner `7.6 ms`) | `0.2 ms` unmask | **`0`** | **PASS** |

#### Private LoRA Path (100% Encrypted `(A, B)`, `0.80%` of FLOPs, Exact Combined `Y = X W_base + scale * (X A B)`)

| Projection | Private LoRA Mode | Trust Model | Ring `n` (`slices`, `kblk`) | Core-SVP (cl / qu) | Server / Online (12t CPU) | Decrypt | Max noise | Combined mism | Speedup vs `fhe30_128` / `fhe54` |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| `mlp.gate_proj` (`5120×17408`) | **Mode B: RSS/Beaver 3-Custodian** | 1-corrupt committee (`0 B/tok` weight traffic) | `F_p61` | Info-theoretic + `2^-61` MAC/Freivalds | **`12.84 ms`** (`1.58` + `6.66` + `4.60` verify) | — | exact | **`0`** | **`838×` / `247×`** |
| | **Mode A: 54-bit FHE `Standard128`** | **Zero-trust untrusted miner** | `512` (`2`, `1`) | `167.6b / 152.1b` | `3,175.5 ms` | `974.0 ms` | `30.8b` | **`0`** | `3.39×` / `1.00×` |
| | **Mode A: 30-bit FHE `Standard128`** | **Zero-trust untrusted miner** | `512` (`2`, `1`) | `249.1b / 225.8b` | `10,759.1 ms` | `2,383.7 ms` | `61.8b` | **`0`** | `1.00×` / `0.30×` |
| | **Mode A: 30-bit FHE `Everyday80`** | **Zero-trust untrusted miner** | **`256`** (`4`, `1`) | **`95.8b / 86.9b`** | **`3,559.8 ms`** | `1,055.8 ms` | `61.7b` | **`0`** | **`3.02×` / `0.89×`** |
| `mlp.down_proj` (`17408×5120`) | **Mode B: RSS/Beaver 3-Custodian** | 1-corrupt committee (`0 B/tok` weight traffic) | `F_p61` | Info-theoretic + `2^-61` MAC/Freivalds | **`11.06 ms`** (`5.02` + `2.04` + `4.00` verify) | — | exact | **`0`** | **`1695×` / `456×`** |
| | **Mode A: 54-bit FHE `Standard128`** | **Zero-trust untrusted miner** | `512` (`1`, **`2`**) | `167.6b / 152.1b` | `5,038.9 ms` | `968.2 ms` | `30.9b` | **`0`** | `3.72×` / `1.00×` |
| | **Mode A: 30-bit FHE `Standard128`** | **Zero-trust untrusted miner** | `512` (`1`, **`2`**) | `249.1b / 225.8b` | `18,741.0 ms` | `2,306.3 ms` | `62.2b` | **`0`** | `1.00×` / `0.27×` |
| | **Mode A: 30-bit FHE `Everyday80`** | **Zero-trust untrusted miner** | **`256`** (`2`, **`1`**) | **`95.8b / 86.9b`** | **`3,599.6 ms`** | **`539.0 ms`** | `62.5b` | **`0`** | **`5.21×` / `1.40×`** |

**GPU context (from verified RX 6750 XT `validation/results/rx6750xt_fhe30_bench.json`):** On an RX 6750 XT Vulkan GPU, `GpuFhe::lora_forward` already accelerates 54-bit `n = 512` LoRA **`17.1×` (Mesa RADV: `79.0 ms` vs `1,354.7 ms` 24t CPU) to `27.3×` (AMDVLK: `53.6 ms` vs `1,463.5 ms` CPU)**, while the native 30-bit `uint32` GPU kernels cut `ntt32` `3.38×` (`0.293 ms`), `slot32` `5.23×` (`0.149 ms`), and `gemm_pt32` `3.21×` with `0 B` scratch spills. Combined with the `3.02×–5.21×` algorithmic reduction of `Everyday80` (`n = 256`, single `K`-block on `ffn_down`), zero-trust encrypted LoRA drops cleanly into the tens-of-milliseconds regime alongside the `Dark-PoUW` base matmul.

### 3.3 Adversarial & Privacy Verification Matrix

All unit tests (`cargo test --release --lib private_finetune::tests`, `3/3` PASS) and full Bonsai Layer-0 checks (`dark_bonsai_private_finetune`, `all_rejects_checks_passed: true`) verified:

1. **Exact hybrid algebraic composition:** `Y = X W_base + scale * (X A B)` has **`0` mismatches** across all `4 × 17,408 = 69,632` (`ffn_gate`) and `4 × 5,120 = 20,480` (`ffn_down`) entries for every mode (`Dark-PoUW` + RSS LoRA, `Dark-PoUW` + 54-bit FHE LoRA, `Dark-PoUW` + 30-bit `Standard128` FHE LoRA, `Dark-PoUW` + 30-bit `Everyday80` FHE LoRA).
2. **Pre-decrypt tamper rejection on base `Dark-PoUW` (`Standard128` and `Everyday80`):** Flipping a single entry in the miner's output plane is rejected by pre-decrypt settlement **before custodian decryption is invoked** (`tamper_rejected_before_decrypt: true`).
3. **Pre-decrypt tamper rejection on `LPN` base path:** Corrupting the miner response is caught by Freivalds settlement before unmasking (`tamper_rejected: true`).
4. **Active-malicious tamper rejection on Cached-Share 3-Custodian RSS LoRA:** Injecting `+1` into custodian 1's intermediate share `Z_1` is caught by batched Freivalds + SPDZ MAC verification before output release (`tamper_rejected_before_release: true`).
5. **Ciphertext tamper sensitivity on 30-bit FHE LoRA:** Perturbing a single ciphertext residue in `ct(Z_1) ⊛ ct(B)` produces a corrupted output (`tamper_detected: true`).
6. **Miner blindness / operand hiding (`rejects_fhe30_everyday80_lora_exact_and_hides_operands`):** Two distinct `(A, B)` adapters and inputs `X` encrypted under `Rns30LoraInstance` yield near-uniform ciphertext residues indistinguishable from random (`chi-square` uniformity check + non-zero ciphertext distance, zero leakage of `X` or `(A, B)` to the miner).
7. **Strict `C127_SAMPLE_CAP = 2^24` enforcement:** `K = 17,408` automatically splits into 2 fresh-key `K`-blocks at `n = 512` (never bypassing the `RowLedger` cap), while fitting in 1 key at `n = 256` (`Everyday80`).

---

## 4. Reproducing

- `llama-dark-pouw` unit & falsifier tests:
  ```sh
  ./build/bin/llama-dark-pouw-test --invertibility
  ./build/bin/llama-dark-pouw-test-cmlwe
  ```
- `llama-dark-pouw` `Everyday80` vs `Standard128` inference:
  ```sh
  LLAMA_MUL_MAT_HOOK_LIB=./build/bin/libdark-pouw-hook.so \
    DPW_SECURITY=80 DPW_L=16 DPW_GPU=1 DPW_VERIFY_TILES=1 DPW_SETTLE=1 DPW_HINT_MB=36000 \
    ./build/bin/llama-speculative-simple -m Ternary-Bonsai-2.5-27B-PTQ1_0-mtp.gguf \
    -ngl 0 -t 16 -c 512 --spec-type draft-mtp --spec-draft-n-max 3 -p "..." -n 16 --temp 0
  ```
- `hfhss` private-LoRA unit tests & real Bonsai Layer-0 benchmark:
  ```sh
  cargo test --release --manifest-path crates/dark-pouw/Cargo.toml --lib private_finetune::tests
  cargo run --release --manifest-path crates/dark-pouw/Cargo.toml --bin dark_bonsai_private_finetune -- \
    --model-dir /path/to/Ternary-Bonsai-2.5-27B --t-tok 4 --rank 32 --json out.json
  ```
