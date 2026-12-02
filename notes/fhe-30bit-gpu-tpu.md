# 30-Bit Leveled Matrix-FHE: Security Hardening, RX 6750 XT Vulkan Datapath, and Deviceless TPU XLA/Mosaic Compilation

This note records the verified implementation, formal proofs, hardware GPU benchmarks, and deviceless Google `libtpu` compiler audit for the 30-bit ($p_j < 2^{30}$) leveled $C_{127}^{(7)}$ Matrix-FHE architecture.

---

## 1. Security Hardening & Dead-Code Purge

- **Dead code removed:** Deleted obsolete continual-learning binaries (`qwen35_private_lora_generate.rs`, `qwen35_dark_continual.rs`), stripped the dead continual-learning bridge from `benches/src/qwen35_bridge.rs`, and replaced the degree-2,064,385 Hermite `digit_retain_poly` dead-end in `crates/dark-pouw/src/c127_bootstrap.rs` with leveled 30-bit RNS-CKKS single-prime `ModDown` rescaling.
- **Runtime CPU feature probing:** `validation/src/lib.rs` (`buildinfo_json`) now queries `is_x86_feature_detected!` / `is_aarch64_feature_detected!` at runtime instead of emitting hardcoded cross-architecture feature strings.
- **RLWE nonce reuse & Arora–Ge sample caps:**
  - `c127_ctct_lora::SecretKey` and `C127CtCt` now bind a monotone `BatchCounter`, a durable `RowLedger` enforcing `C127_SAMPLE_CAP = 2^24` LWE samples, and `(t, batch_id)` domain separation across `keygen`, `seed_a`, and `seed_e`. Verified by the regression test `rejects_fixed_benchmark_never_reuses_nonce_or_secret_across_batches_or_t_and_enforces_cap`.
  - `TmClientSecret` (`validation/src/custody.rs`) and `TmSubringCt` (`benches/src/lib.rs`) require `TmRng` and durable locked+fsynced `RowLedger` backing in production (with explicit `ephemeral_for_test()` constructors for tests and `SplitMix64` restricted to `#[cfg(test)]`).
  - `PT6_JOINT_KEY_ROW_CAP` (`crates/dark-pouw/src/subring_ct_pt.rs`) is tightened from `2^40` to `2^24`, keeping even the 2-corrupt-custodian (`D = 3`) Arora–Ge / XL cost above 128 bits (`XL >= 2^195` at $\omega = 2$).
- **Lean 4 formal alignment:** `lean/Hfhss/ConcreteSecurity/{SamplerLink, Combinatorial, Audit}.lean` align with uniform-ternary Tier-1 shares (`var_s = 4/3`, `var_e = 4/3`, `pt6JointCap = 2^24`), and `lean/Hfhss/C127Rescale30.lean` proves exact signed `u7 × i8` accumulator bounds (`132,104` safe steps; `132,105` saturates), 30-bit `int32` addition safety ($p_j < 2^{30} \implies x + y < 2^{31}$), and exact `ModDown` rescaling bounds (all `#print axioms` pinned with `#guard_msgs`).

---

## 2. 30-Bit Leveled RNS-CKKS & Composable Layouts

- **30-bit RNS chain (`Chain::rns30`, `c127_bootstrap.rs`, `c127_ctct_lora.rs`):** Primes satisfy $p_j < 2^{30}$ and $p_j \equiv 1 \pmod{127 \cdot 2n}$. Each quantized layer divides out $\Delta \approx 2^{29..30}$ via one `rescale_mod_down_rvec` (`ModDown`) step with zero client round-trips and zero key-switching keys.
- **Exact $C_{127}^{(7)}$ canonical embedding (`C127CkksEncoder`, `c127_coeff_gemm.rs`):** The $18 \times 18$ Gaussian-period matrix $\Phi_{l,w} = \omega_{(l+w)\bmod 18}$ satisfies $\Phi^* \Phi = 127 I_{18} - 7 J_{18}$, yielding exact closed-form $\Phi^{-1}_{w,l} = (\overline{\omega_{(l+w)\bmod 18}} - 7)/127$ with $\|\Phi^{-1}\|_2 = 1.0$. Conjugate pairing packs $9n$ real token slots (`18` sequences × `n/2` tokens) per channel ciphertext so a single Galois automorphism $X \mapsto X^{5^{-\tau}}$ shifts all 18 sequences causally by $\tau$ tokens simultaneously.
- **Zero-`TMod`-lift causal conv & end-to-end server composition (`CkksEngine`):** Channel-scalar causal convolution operates directly on small integer taps ($|k| \le 8$) without lifting through $\mathbb{Z}_t$ or suffering $\gamma_W = 239$ blowup. End-to-end server composition (`causal_conv_slots -> dual matmul_plain + rescale -> bilinear gate U ⊙ V -> down-proj + hoisted ct×ct LoRA`) passes in Rust unit tests with 0 client round-trips, including at 128-bit secure $n = 1024, L = 6$.

---

## 3. CPU SIMD & RX 6750 XT Vulkan Overhaul

### Architecture Upgrades
- **CPU SIMD (`crates/dark-pouw/src/limb_gemm.rs`):** Replaced the L1-thrashing outer-product loop with cache-blocked (`TB = 32, NB = 64, KC = 256`), runtime-dispatched x86-64 AVX2 and AArch64 ASIMD register-tiled microkernels.
- **Signed `u7 × i8` dot4 + 2D Infinity Cache swizzling (`gemm_pt.comp`, `gemm_pt32.comp`):** Residues decompose into unsigned 7-bit chunks in `[0, 127]` (valid positive `int8`), multiplied directly against signed `int8` weights `[-128, 127]` via `dotPacked4x8AccSatEXT`—eliminating the `+128` weight bias, the `S128` buffer, and the `colsum()` pass. Workgroups are swizzled into row-tile super-strips (`SWIZZLE_R = 8`) so the active working set stays resident in the RX 6750 XT's 96 MB Infinity Cache.
- **Native 30-bit `uint32` GPU datapath:** Added 8 `uint32` shaders (`common32.glsl`, `ntt32`, `slot32`, `gemm_pt32`, `gemm_i8_32`, `bconv32`, `ks32`, `xof_a32`), removed `assert!(ring.l == 2)` in `GpuFhe::new`, added on-GPU `seed_a` expansion in `upload_rvec`, deleted the 151 MB staging-buffer zeroing pass on `download()` in `vulkan_ffi.rs`, and replaced unconditional per-dispatch global barriers with RAW/WAW/WAR hazard tracking (`run_rw`) + gated per-dispatch profiling (`profile_dispatches`).

### Measured RX 6750 XT Benchmarks (AMDVLK & Mesa RADV)

Archived verbatim in `validation/results/rx6750xt_fhe30_bench.json`. Measured on an idle AMD Radeon RX 6750 XT (`gpu_busy_percent = 0`, 40 CUs, 12 GB GDDR6, 96 MB Infinity Cache, host 24-thread Intel Core i9-12900).

#### Bit-Exactness Verification
- **30-bit `uint32` GPU gate (`L = 6` data + `2` special primes, `n = 512`):** 9/9 checks (`ntt32` fwd/rt, `slot32` fwd/rt, `gemm_pt32`, `gemm_i8_32`, `bconv32` 6→2, `ks32` 6-digit, `xof_a32`), **1,477,158 / 1,477,158 words exact (0 mismatches)** on both AMDVLK and Mesa RADV.
- **54-bit GPU gate (`c127_gpu_fhe_bench`, `n = 512`):** **199 comparisons (644,367,821 words), 0 mismatches, 11/11 fault mutations detected** on both AMDVLK and Mesa RADV.

#### Performance Comparison (`n = 512`)

| Benchmark | AMDVLK (Vulkan 1.4.313) | Mesa RADV (Vulkan 1.3.289) | Notes |
|---|---:|---:|---|
| 30-bit `gemm_pt32` (`5120×5120`, `9216` tok, 1 limb, `swz=1`) | `424.28 ms` | `398.95 ms` | Unswizzled baseline (`2.416 TOP` int8) |
| 30-bit `gemm_pt32` (`5120×5120`, `9216` tok, 1 limb, `swz=8`) | **`160.66 ms`** | **`266.03 ms`** | **`2.64×` IC-swizzle speedup (AMDVLK); `15.04 TOP/s` sustained int8** |
| 54-bit `gemm_pt` (`5120×5120`, `9216` tok, 2 limbs × 2 comps) | `2065.32 ms` | `2412.96 ms` | `516.3 ms`/comp-limb (`3.21×` slower than 30-bit `gemm_pt32`) |
| 30-bit `ntt32` R2 rows (`4.72M` residues) | **`0.293 ms`** | **`0.320 ms`** | `3.38×` faster than 54-bit `ntt` (`0.99 ms`) |
| 30-bit `slot32` R2 (`4.72M` residues) | **`0.149 ms`** | **`0.191 ms`** | `5.23×` faster than 54-bit `slot` (`0.78 ms`) |
| 6-prime batch barriers (serialized → hazard-aware) | `12 → 1` (`0.221 → 0.178 ms`) | `12 → 1` (`0.226 → 0.178 ms`) | `12×` fewer pipeline barriers (`1.24–1.27×` speedup) |
| 54-bit `lora_forward` (server whole, 1 submission, `K_1=8, r=8`) | **`53.57 ms`** (`27.3×` CPU) | **`79.00 ms`** (`17.1×` CPU) | `1463.5 ms` / `1354.7 ms` 24-thread CPU |
| Output ciphertext download (`75.5 MB`) | `27.20 ms` (`2.78 GB/s`) | `26.90 ms` (`2.81 GB/s`) | Zero host-side staging memset overhead |
| Scratch VRAM spills (`DPW_VK_PIPELINE_STATS=1`) | **0 B** on all 6 30-bit kernels (`ntt32`, `slot32`, `bconv32`, `ks32`, `gemm_pt32`, `gemm_i8_32`) & `slot` | **0 B** scratch spill & 0 spilled VGPRs/SGPRs on **all 15 kernels** | `slot_conv` (160 B) and `gemm_pt` (272 B) residual on AMDVLK only |

---

## 4. Deviceless Google `libtpu` XLA/Mosaic Compilation (`v5e:1x1` & `v6e:1x1`)

> **Provenance note:** All TPU figures below come from **real deviceless Google `libtpu` (`jax 0.12.1`) AOT compilation** (`validation/results/tpu_matrix_fhe_30bit.json`), NOT wall-clock execution on physical TPU hardware. Mosaic `tpu_custom_call` kernels do not expose internal cycle counts in XLA HLO (`est_us = None`), so paired pure-XLA baselines are compiled alongside them to report XLA's compiler-modeled `estimated_cycles` (`v6e` clock rate inferred from published peak ops).

### Design & Bit-Exact Verification
- Planar major-axis limbs (`[5, ...]` for `u7` planes, `[L, ...]` for RNS limbs), all contracted and output dimensions multiples of `256` (100% MXU fill on both `v5e` `128×128` and `v6e` `256×256`), and zero 64-bit types anywhere (pure `s8 × s8 → s32` MXU + `int32`/`float32`-quotient VPU reduction).
- **7/7 `interpret=True` reference tests passed with 0 mismatches** against arbitrary-precision Python integer arithmetic (`gemm_pt30_{pallas,xla}`, `ct_ct_tensor30_{pallas,xla}`, `bat_wdft30_{pallas,xla}`, `switch_big30_pallas`).
- **14/14 deviceless `libtpu` compilations succeeded** with **0 `pallas_lint` issues**, **0 64-bit ops**, and **0 standalone HBM relayout copies**.

### Compiler Memory & Cycle Audit (`v5e:1x1` and `v6e:1x1`)

| Gen | Kernel | Config | Roofline Bound (`us`) | HBM Temp Spill (`B`) | Max Scoped VMEM (`B`) | Code Size (`B`) | Compiler Est (`us`) | Bound / Est |
|---|---|---|---:|---:|---:|---:|---:|---:|
| `v5e` | `gemm_pt30_pallas` | `N5120_K5120_P9216` | `6131.8` | **`0`** | `3,407,872` | `1,341,952` | *(Mosaic)* | — |
| `v5e` | `gemm_pt30_xla` | `N5120_K5120_P9216` | `6131.8` | `754,991,104` | `10,166,272` | `5,380,096` | `6881.47` | **`89.1%`** |
| `v5e` | `ct_ct_tensor30_pallas` | `M1024_K256_N1024` | `34.1` | **`0`** | `3,837,952` | `1,513,984` | *(Mosaic)* | — |
| `v5e` | `ct_ct_tensor30_xla` | `M1024_K256_N1024` | `34.1` | `0` | `2,162,688` | `6,524,416` | `87.79` | `38.8%` |
| `v5e` | `bat_wdft30_pallas` | `E256_P4096` | `34.1` | **`0`** | `4,624,384` | `1,534,976` | *(Mosaic)* | — |
| `v5e` | `bat_wdft30_xla` | `E256_P4096` | `34.1` | `0` | `2,031,616` | `7,106,048` | `92.79` | `36.7%` |
| `v5e` | `switch_big30_pallas` | `A6_B2_R256_C4096` | `71.6` | **`0`** | `4,415,488` | `2,504,704` | *(Mosaic)* | — |
| `v6e` | `gemm_pt30_pallas` | `N5120_K5120_P9216` | `1313.0` | **`0`** | `3,407,872` | `1,286,144` | *(Mosaic)* | — |
| `v6e` | `gemm_pt30_xla` | `N5120_K5120_P9216` | `1313.0` | `754,991,104` | `23,592,960` | `5,637,120` | `1625.18` | **`80.8%`** |
| `v6e` | `ct_ct_tensor30_pallas` | `M1024_K256_N1024` | `7.3` | **`0`** | `3,870,720` | `1,380,864` | *(Mosaic)* | — |
| `v6e` | `ct_ct_tensor30_xla` | `M1024_K256_N1024` | `7.3` | `4,227,072` | `4,718,592` | `2,662,912` | `42.58` | `17.1%` |
| `v6e` | `bat_wdft30_pallas` | `E256_P4096` | `7.3` | **`0`** | `4,091,904` | `1,375,744` | *(Mosaic)* | — |
| `v6e` | `bat_wdft30_xla` | `E256_P4096` | `7.3` | `8,421,376` | `5,353,472` | `3,228,160` | `45.08` | `16.2%` |
| `v6e` | `switch_big30_pallas` | `A6_B2_R256_C4096` | `36.7` | **`0`** | `4,427,776` | `2,513,920` | *(Mosaic)* | — |

Key compiler findings:
1. **Zero HBM temporary spills across all 8 Pallas/Mosaic compilations (`v5e` and `v6e`):** Fusing `s8 × s8 → s32` MXU accumulation with in-VMEM `int32` Barrett/float32-quotient reduction eliminates **720 MiB (`754,991,104 B`)** of intermediate HBM traffic on `gemm_pt30` (both `v5e` and `v6e`) and **4.0–8.0 MiB** of intermediate HBM traffic on `v6e` `ct_ct_tensor30` and `bat_wdft30`, while using `< 4.5 MiB` of each chip's `128 MiB` VMEM.
2. **Datapath-rate MXU utilization:** Even the unfused XLA baseline models **`89.1%`** of `v5e` peak int8 MXU throughput (`6.88 ms` for `5120×5120×9216` tokens, 1 limb) and **`80.8%`** of `v6e` peak (`1.63 ms`), with zero 64-bit ops and zero standalone HBM relayout copies.
