# Real-Life `Qwen/Qwen3.5-0.8B-Base` End-to-End Inference Over Audited 3-Custodian `Dark-PoUW`

## 1. Executive Summary & Cryptographic Audit Remediation

This note records unvarnished, zero-synthetic end-to-end execution measurements of **`Qwen/Qwen3.5-0.8B-Base`** (`1.5 GB` `BF16` safetensors checkpoint + `248,320`-vocabulary byte-level BPE `tokenizer.json`) over **`Dark-PoUW` (`crates/dark-pouw`)** composed with **3-custodian verifiable `DPF` Taylor splines (`crates/dark-nonlin`)**. Raw machine-verified JSON timings and byte counts are archived in `validation/results/qwen35_dark_pouw_e2e.json`.

Before recording final benchmarks, four adversarial security audit findings were fixed and locked down with regression `#tooth` tests:

1. **Secret RLWE Encryption Nonce `seed_e` Disjoint from Public `seed_a` (`ring_fhe.rs`, `subring_ct_pt.rs`)**:
   - *Vulnerability*: RLWE noise `e` was previously expanded from `seed_a`, which is transmitted in the clear inside `SeededActCt` / `SeededPt6ActCt`, allowing public recomputation of `e` and linear-algebraic key recovery of `s`.
   - *Fix*: `SeededActCt::encrypt`, `SeededPt6ActCt::encrypt`, and `SeededPt6ActCt::encrypt_3custodian_shares` require an independent secret encryption nonce `seed_e: [u8; 32]` (or per-custodian `[Digest; 3]`) absorbed under `ds::NOISE` and never stored in ciphertext structs or wire encodings (`bug1_rlwe_secret_noise_seed_e_hidden_and_fresh_across_encryptions`).
2. **Full-Matrix `TurboSHAKE256` Binding in Public `B61Ext5` Freivalds (`proof_freivalds.rs`)**:
   - *Vulnerability*: `freivalds_mod_p61_ext5` previously hashed only `256` strided entries of `c_q`, leaving non-stride coordinates unbound to the Fiat-Shamir challenge vector `v`.
   - *Fix*: `freivalds_mod_p61_ext5` absorbs 100% of `c_q` (`8 * m * n` little-endian bytes in 4 KiB blocks) into `TurboSHAKE256(ds::FREIVALDS)` prior to squeezing `v in B61Ext5^n` (`bug2_freivalds_full_matrix_hash_rejects_non_stride_planted_fault`).
3. **Domain-Separated `TurboSHAKE256` CSPRNG & Pure-Integer Share Arithmetic (`dark-nonlin`)**:
   - *Vulnerability*: `spline3pc.rs` and `rmsnorm.rs` sliced multiple masks/seeds/triples from shared PRG state, derived correlated Beaver shares (`bc0 = 7 * ba[0]`, `bc1 = 11 * bb[1]`), and scaled secret shares in `f64`.
   - *Fix*: Implemented RFC 9861 `turboshake256` (`rate = 136`) with injective length-prefixed `(seed, label, counter)` framing (`ts256_domain_bytes`, `ts256_domain_words`, `ts256_fp61_vec`) across disjoint domain tags for dealer masks, DPF seeds, transcript blinds, SPDZ MAC keys/challenges, square tuples, and 8-element independent `Fp61` Beaver triples, with 100% integer `i128`/`Fp61` arithmetic on secret shares (`bug3_turboshake256_domain_separation_and_uncorrelated_beaver_triples`).
4. **3-Custodian Threshold RLWE Key Shares & Distributed Decryption Back to Shares (`subring_ct_pt.rs`)**:
   - Replaced single-client `N_ring = 2,304` decryption per projection with 3-custodian sparse-ternary additive key shares `s = s_0 + s_1 + s_2` (`keygen_pt6_3custodian`, `||s_p||_1 <= 570`), threshold encryption (`b_p = m_p * Delta - s_p * a + e_p mod Q_PT6`), and 1-round Rotating-Dealer `Z_{Q_PT6} -> Z -> F_{p61}` joint rounding (`distributed_decrypt_6planes_3pc`) directly back to 3-of-3 uniform `Fp61` shares (`custodian_3pc_threshold_rlwe_encrypt_and_distributed_decrypt_to_shares`).

---

## 2. Primary Workload: 3-Custodian Layer-0 `Qwen3.5-0.8B-Base` SwiGLU MLP + 24-Layer Next-Token Completion

`crates/dark-pouw/src/bin/qwen35_dark_pouw_e2e.rs` executes:
$$y = W_{\text{down}} \cdot \Big(\operatorname{SiLU}\big(W_{\text{gate}} \cdot \operatorname{RMSNorm}(h)\big) \odot \big(W_{\text{up}} \cdot \operatorname{RMSNorm}(h)\big)\Big)$$
using real cached `BF16 -> symmetric INT8` `Qwen/Qwen3.5-0.8B-Base` Layer-0 weights (`3584 x 1024` `gate_proj` & `up_proj`, `1024 x 3584` `down_proj`, `0 B` weight upload) on a 40-token packed residual batch `h` (`rows_pad = 2432`, `r = 128`, `Q10` oblivious activation scale) spanning three real English prompts, then propagates `h + y` through all remaining `Qwen3.5-0.8B-Base` layers (`1..24` + `final_norm` + `248,320`-vocab tied LM head).

### 2.1 Prompt Tokenization, Fidelity & Next-Token Predictions (`Apple M2 Max`, 12 threads)

| Prompt ID | English Prompt (`m_tok = 40` total) | Toks | Cleartext `BF16/f32` Top-1 (`248,320` vocab) | 3PC + `Dark-PoUW` Top-1 (`248,320` vocab) | `248k` Logit Cosine |
|---|---|---:|---|---|---:|
| `france_capital` | `"The capital of France is"` | 5 | `" Paris"` (`id=11751`, `16.2758`) | `" Paris"` (`id=11751`, `16.2776`) | **`0.99999587`** |
| `pqc_lwe` | `"In post-quantum cryptography, Learning With Errors relies on"` | 12 | `" the"` (`id=279`, `18.1022`) | `" the"` (`id=279`, `18.1069`) | **`0.99999213`** |
| `clinical_audit` | `"Clinical audit note: Patient troponin is elevated and ECG shows ST-segment elevation consistent with acute myocardial"` | 23 | `" inf"` (`id=3996`, `21.5137`) | `" inf"` (`id=3996`, `21.4997`) | **`0.99999636`** |

- **Layer-0 SwiGLU Output Fidelity (`40 x 1024`)**: Cosine similarity vs cleartext `BF16/f32` = **`0.99981992`**, max absolute element difference = **`0.004785`**.
- **Miner-View Ciphertext Indistinguishability (`40,960` `Z_{Q_PT6}` samples)**: 256-quantile Pearson $\chi^2 = 245.80$ ($\text{df} = 255$, $z = -0.41$), quantile Shannon entropy $H = 7.99570 / 8.00000\text{ bits}$; plane-0 $\text{GF}(251)$ $\chi^2 = 266.87$ ($\text{df} = 250$), $H = 7.96686 / 7.97154\text{ bits}$.

---

## 3. Stage-by-Stage Wall-Clock, WAN Bandwidth & Cheater Ratio Breakdown

### 3.1 Per-Projection Pre-Committed Target Mining vs `Stacked-H_{i,l}` Cache-Reuse Cheater (`r = 128`, 9-Plane Exact-`Z` Lift)

Difficulty target $T = 45,148,868,444,817$ ($\mathbb{E}[\text{winners}] = 6$ across $2,451,456$ lottery subtiles per 9-plane projection) was pre-committed into $\sigma$ prior to sampling $\eta$. All three projections hit winning tickets on $\eta = 1$:

| Projection | Padded Dims $(M, K, N)$ | Nonces | Winners (Hon / Cheat) | Bare 6p GEMM (`ms`) | Honest 9p Solve (`ms`) | `Stacked-H_{i,l}` Cheat (`ms`) | Effective Cost Ratio $c_{\text{eff}}$ | Full-Hash `B61Ext5` Freivalds (`ms`) | 3PC Dist. Decrypt (`ms`) |
|---|---|---:|---|---:|---:|---:|---:|---:|---:|
| `layers.0.mlp.gate_proj` | `2432 x 1024 x 3584` | 1 | `5 / 1` | `548.80` | `1320.08` | `1001.58` | **`1.318x`** | `80.59` | `796.55` |
| `layers.0.mlp.up_proj` | `2432 x 1024 x 3584` | 1 | `4 / 4` | `545.48` | `1323.49` | `1025.19` | **`1.291x`** | `79.37` | `774.65` |
| `layers.0.mlp.down_proj` | `2432 x 3584 x 1024` | 1 | `5 / 8` | `564.72` | `1287.37` | `1131.61` | **`1.138x`** | `66.78` | `225.76` |
| **SwiGLU Linear Total** | `3` projections (`7.35M` subtiles) | 3 | `14 / 13` | `1659.00` | `3930.95` | `3158.39` | **`1.245x`** | `226.74` | `1796.96` |

**Cache-Physics Observation on Rectangular Aspect Ratios**: On wide-output projections (`1024 -> 3584`), the `Stacked-H_{i,l}` cheater (`A = B = 0`) achieves $c_{\text{eff}} \approx 1.30\times$ by pinning `PackedB(F_R)` (`128 x 3584`) in cache. On wide-contraction `down_proj` (`3584 -> 1024`), $c_{\text{eff}}$ tightens to **`1.138x`** because `H_stack` requires $3.5\times$ more $E_{L,i} G_l$ setup blocks (`(2432 * 3584 / 128) = 68,096` blocks) while honest `PackedB(B')` (`3584 x 1024`) shrinks $3.5\times$ and stays cache-resident, and skinny denoising (`2 * M * N * r`) shrinks $3.5\times$ (`120.4 ms` vs `239.5 ms`).

### 3.2 Full End-to-End Stage Ledger (3-Custodian Layer-0 SwiGLU MLP, `40` Tokens)

| Stage | Wall-Clock (`ms`) | Share of E2E (`%`) | Wire / Key Material |
|---|---:|---:|---|
| 3PC Verifiable `RMSNorm` (`40 x 1024`, `DPF` `rsqrt` + `B61Ext5` SPDZ MAC) | `39.12` | `0.22%` | `18.24 KiB` (`18,240 B` DPF keys) |
| 3PC Verifiable `SiLU` (`143,360` gates, `DPF` `EvalFull` + `B61Ext5` SPDZ MAC) | `9552.27` | `53.83%` | `62.34 MiB` (`1.56 MiB/tok`, `391x` < `25.6 GB` Beaver LUT) |
| 3PC `Fp61` Beaver Hadamard `SiLU(gate) * up` (`143,360` triples) | `72.71` | `0.41%` | Pairwise `TurboSHAKE256` seeds |
| 3PC Rotating-Dealer Fixed-Point Rescaling (`Q40/Q48 -> Q10`, `gate -> Z_{2^32}`) | `112.57` | `0.63%` | `0 B` public opening to dealer |
| 3PC Threshold RLWE Share Encryption (`b_p = m_p * Delta - s_p * a + e_p`) | `270.51` | `1.52%` | **`1.055 MiB`** (`1,105,984 B` upload; `W = 0 B`!) |
| Miner `seed_a` PRG Expansion (`9` planes) | `213.17` | `1.20%` | Derived from `2 x 32 B` `seed_a` |
| Miner Strip Merkle Commitment (`TurboSHAKE256`) | `75.26` | `0.42%` | `3 x 32 B` Merkle roots |
| Miner `GL_128(GF(p_t))` Rank-128 Noise Expansion | `620.55` | `3.50%` | Header-seeded (`0 B`) |
| Miner Fused Tiled `INT8` GEMM + `TurboSHAKE256` Ticket Hashing | `2711.19` | `15.28%` | `7,354,368` lottery subtiles |
| Miner `4 n^2 r` Skinny Associative Denoising | `599.20` | `3.38%` | In-memory plane correction |
| Miner `WinningTileProof` Generation (`B61Ext5` Sumcheck + Merkle) | `1.86` | `0.01%` | **`20.75 KiB`** (`21,244 B` flat / `21,343 B` dCBOR) |
| Public `WinningTileProof` Verification | `1.77` | `0.01%` | `< 0.60 ms` per projection |
| Public 9-Plane `u128` Exact-`Z` Garner CRT Reconstruction | `1450.36` | `8.17%` | **`114.00 MiB`** (`119,537,664 B` 6-plane `C` download) |
| Public Full-Matrix `B61Ext5` Freivalds Settlement (`0` SK calls, `< 2^-304`) | `226.74` | `1.28%` | Absorbs 100% of `C_p61` bytes |
| 3PC Distributed RLWE Decryption (`c_b + s_p * c_a` + Joint `Po2` Rounding) | `1796.96` | `10.13%` | Returns 3-of-3 `Fp61` shares (`0` clear leak) |
| **End-to-End Total (`40` tokens across `3` real English prompts)** | **`17,744.23`** | **`100.00%`** | **`1.055 MiB` up / `114.00 MiB` down (`0 B` weights)** |

### 3.3 Multi-Layer Hybrid Macro-Cycle (`Layers 20..24` + `LM-Head`) & Full 24-Layer Extrapolation

Executing an entire 4-layer `Qwen3.5-0.8B-Base` hybrid macro-cycle (`3` Gated-DeltaNet blocks + `1` Full-Attention GQA/Partial-RoPE block = `28` linear projections) plus an `8,192`-column `LM-Head` slice (`29` live `Dark-PoUW` projections, `61,198,848` lottery subtiles hashed) yielded:
- **End-to-End 4-Layer + `LM-Head` Accuracy**: `100%` bit-exact equivalence (`cos = 1.00000000`) between decrypted `Dark-PoUW` projections and cleartext `W8A8` `INT8 x INT8` (`max_fhe_err = 7,129 / 524,288 = 1.36%` of noise budget); full `248,320`-vocab logit cosine `0.998279` (`" Paris"`), `0.997648` (`" the"`), and `0.998267` (`" inf"`).
- **Per-Layer Average & 24-Layer Full-Model Ledger (`Apple M2 Max` portable `arm64`)**: `14.56 s/layer` (9-plane `B61Ext5`) / `8.82 s/layer` (6-plane `Tier-1`), `1.758 MiB/layer` RLWE upload (`42.19 MiB` across all 24 layers, `0 B` weights), `232.90 MiB/layer` 6-plane download (`5.46 GiB` across 24 layers; `+182.4 s` and `+3.37 GiB` for all `30.31` chunks of the full `248,320`-vocab tied `LM-Head`).
- **Bottleneck Shifting (`3PC SiLU` vs `Dark-PoUW` GEMM)**: Within the 3-custodian SwiGLU block, 143,360 verifiable 4096-bucket `DPF` `EvalFull` + SPDZ MAC checks account for **`53.8%`** (`9.55 s`, `238.8 ms/token`) of wall-clock vs **`22.2%`** (`3.93 s`, `98.3 ms/token`) for 9-plane `Dark-PoUW` mining (`7.1x` faster `INT8` tile GEMM on `AVX2` `vpmaddwd`: `91.18 GMAC/s` on `Intel Core i9-12900` vs `13.31 GMAC/s` portable `arm64` on `Apple M2 Max`).

---

## 4. Wire Framing Shootout: RFC 8949 `dCBOR` (`cbor.rs`) vs Flat Binary (`flat_wire.rs`)

| Payload Type | `dCBOR` (`cbor.rs`) Bytes | `dCBOR` Enc / Dec (`us`) | Flat LE (`flat_wire.rs`) Bytes | Flat LE Enc / Dec (`us`) | Size Delta & Speedup |
|---|---:|---:|---:|---:|---|
| `WinningTileProof` (`r = 128`) | `7,093 B` | `14.29 / 4.33` | `7,060 B` | `0.83 / 6.08` | **`-0.47%` bytes, `17.1x` faster encode** |
| `SeededPt6ActCt` (`40 x 1024`, `u48` body) | `368,687 B` (`uint[]`) | `263.46 / 258.00` | `245,804 B` (`u48-LE`) | `22.29 / 30.46` | **`-33.33%` bytes, `11.8x` enc / `8.5x` dec** |

All 13 release-mode algebraic and `#tooth` tamper-rejection tests (`5` in `dark-nonlin`, `8` in `dark-pouw`) pass with zero warnings on both `Apple M2 Max` (`arm64`) and `Intel Core i9-12900` (`AVX2` `x86_64`).
