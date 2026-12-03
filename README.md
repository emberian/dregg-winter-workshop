# hfhss

[![Live Verifier](https://img.shields.io/badge/Live_Verifier-emberian.github.io%2Fhfhss-f59e0b?style=flat-square)](https://emberian.github.io/hfhss/)
[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-38bdf8?style=flat-square)](LICENSE-APACHE)

Rust, Lean 4, and Vulkan/Metal implementations for blind encrypted LLM inference (`Dark-PoUW` and exact `M31` `LPN-PoUW`), active-malicious 3PC over `Ext2(p61) × Ext2(m61)`, smudging-free threshold decryption, encrypted LoRA / bilinear GLU evaluation, and 3-of-3 attested erasure receipts. Untrusted GPU workers evaluate ternary (`PTQ1_0`) matrix multiplications on encrypted activations, and every linear output is settled against registered weight commitments before any secret key touches it.

- **Live browser verifier (`183 KiB` Rust WASM):** [emberian.github.io/hfhss](https://emberian.github.io/hfhss/)
- **Threat model & security parameters:** [`docs/SECURITY_MODEL.md`](docs/SECURITY_MODEL.md)
- **Single-server FHE notes:** [`docs/SINGLE_SERVER_FHE.md`](docs/SINGLE_SERVER_FHE.md)
- **Paper:** [`paper-dark-pouw/main.pdf`](paper-dark-pouw/main.pdf)

New zero-custodian and LPN profiles ship with two first-class parameter tiers: **`Everyday80`** (`>= 80`-bit quantum Core-SVP, default) and **`Standard128`** (`>= 128`-bit quantum reference).

## Constructions

### Zero-Custodian Linear Layers (`StreamReinsPIRe-PTQ1`, Maverick RAA & `MaskSlotSketch`)
- **`StreamReinsPIRe-PTQ1`** (`crates/dark-pouw/src/stream_reinspire.rs`, `lean/Hfhss/StreamReinsPire.lean`): Uses a block-negacyclic public matrix `A_l` so the scan `Y = B_in · W` is a plain `PTQ1_0` integer GEMM and each `n`-column mask block `A · W` is computed on the fly in `ceil(K / n)` ring products and folded via single-key two-mask ring packing (`b*`, public `A_1, A_2`). Permanent server hint storage drops to **`0 B`** (down from `273 GB` / `536 GB` across 401 matrices), and per-row session upload drops to **`54.0 KiB`** (`Everyday80`) / **`108.0 KiB`** (`Standard128`) — a single Galois key per independent token secret. The fused GPU design targets `20 MB` / `40 MB` of scratch RAM; the current CPU reference holds one `n × n` block (`134 MB` / `537 MB`). The query is native `Z_q`, so the whole response is one exact relation `b* = B_in W + H' ksk_b` that `DirectStreamSketch` checks from `(B_in, ksk_b, b*)` in `0.05 ms` per row with no weight or mask read (`179 KB` / `290 KB` per `K = 5120` layer, portable as `SketchBundle`); `sk_reads == 0` on tampered replies. `H' ksk_b` is prestaged before the query exists, so the online stage is the scan plus one add (`0` NTTs, `6.5 ms` / `8.5 ms` CPU for 2048 columns). The happy-path wire is `b*` at `6.76 B` per column plus a Merkle root over `Y` (down from `14.75 B` with `Y5`, `Z`); `Y` is opened only on challenge. `b*` is not modulus-switched: small-probe tolerance checks are fooled by `(q+1)/2` on two coordinates (`wrap_pair_residue`). On the RDNA3.5 iGPU the fused mask + chain-input block is bit-exact with the CPU and `9x` / `13x` faster (`126 ms` vs `1148 ms`, `377 ms` vs `4858 ms`; [Everyday80](validation/results/stream_reinspire_gpu_everyday80.json), [Standard128](validation/results/stream_reinspire_gpu_standard128.json)); the Horner chains stay on the CPU. Scale-deferred `RMSNorm` (`lean/Hfhss/DeferredRmsNorm.lean`, `deferred_rmsnorm.rs`) is exact; the fused `o_proj` to next-projection matrix leaves `int8`, so it runs as radix-255 `int8` planes (one `StreamReinsPIRe-PTQ1` layer per plane, `P` times the scan, recombined by the client) in one hop, verified through the encrypted layer on a small ring. Round trips per layer go `4` to `2` only for that path; the residual `h` term, group scales and the activation window of the wide plane columns are not yet wired. A failed `DirectStreamSketch` check retires the sketch, and `verify_and_decrypt` consumes its pending query.
- **Maverick RAA Zero-Secret-State Verifier & Per-Request Ceremony** (`crates/dark-pouw/src/request_ceremony.rs`, `lean/Hfhss/RaaMvmdSound.lean`): Replaces client-private sketches with a public, transparent, zero-secret-state information-theoretically post-quantum batched MVM verifier over `M31` (`2^31 - 1`) and `Q_STREAM` (`18,014,398,508,400,641`, Lucas-certified in Lean 4). Uses a linear-time `r = 4` Repeat-Accumulate-Accumulate (`RAA`) encoder (`O(N)` additions, `0` multiplications), public once-per-model `Q_b = W_b · G_1`, and recursive sparse batch delegation (`u_b = Q_b · e_1`, verified via `e_2^T Q_aux e_1` touching only `t_1 × t_2` committed entries). On a 27B `5120 × 5120` layer, a thin client with a `169 B` public key (`0 B` weights, `0 B` secret state, zero retirement on failure) verifies in `0.67 ms` (`Q_STREAM` `Everyday80`, `82.0`-bit IT, `331.2 KiB` proof) or `0.54 ms/layer` across a 4-layer batch (`0.79 ms/layer` at `133.5`-bit `Standard128`; [JSON](validation/results/request_ceremony_raa_bench.json)). `RequestCeremony` pairs wavefront `StreamReinsPIRe` pre-staging (`54.0 KiB` / `108.0 KiB` per row) with volatile-zeroized, move-consumed single-request key lifetimes (`finish_request(self)`) and pre-decrypt RAA verification (`sk_reads == 0` on tampered replies).
- **Constant-term RLWE with dual sketches** (`crates/dark-pouw/src/zero_custodian_pouw.rs`, `sandwich_pack.rs`): Retains the stored-hint `ZcHintNtt` and `sandwich_pack` paths for comparison. `MaskSlotSketch` (`~62 KiB`, `< 2^-195` soundness) pairs with `ClientSettledSketch` (`0.72 MB`) so online settlement reads neither `W` nor `H`.

### Blind GPU Mining (`Dark-PoUW` Compact-MLWE & Exact `M31` `LPN-PoUW`)
- **Compact-MLWE `PTQ1_0` mining** (`crates/dark-pouw/src/bonsai_ternary_pouw.rs`, paired with [`llama-dark-pouw`](https://github.com/emberian/llama-dark-pouw/tree/dark-pouw)): Full 64-layer `Ternary-Bonsai-2.5-27B` MTP inference reaches `11.80 TOPS` on AMD RX 6750 XT Vulkan (`61.87 ms` vs stock `ggml` Vulkan `66.26 ms` at `T = 2048`), settling all `3,627/3,627` matmuls pre-decrypt in `13.19 s/tok` (`0.800%` mean relative error, `68.4%` MTP accept). `Ptq1WeightTree` commits `128 × 128` ternary blocks with multi-scale rank checks.
- **Post-`H_1024` `INT6`/`INT5` clamping & shared-sign stacking** (`bonsai_ternary_pouw.rs`): An integer Cauchy–Schwarz guard (`400 ||x||^2 <= 49 x_max^2 K`) scales adversarial Dirac preimages before encryption, dropping plane counts (`down_proj` at `lq = 12`: `Q6 -> Q5`; at `lq ~ 100`: `Q7 -> Q6`; `gate|up` `K = 5120`: `Q4` at `lq <= 2`, `Q5` at `lq = 8, 12`). Stacking `[qkv|z]`, `[q|k|v]`, and `[gate|up]` with load-time sign checks cuts 27B trunk calls from `400` to `256` (`-25.42%` query width).
- **Single-plane exact `M31` `LPN-PoUW` & Optimal-LPN** (`crates/dark-pouw/src/lpn_mask.rs`, `lpn_mask/{profile,expand_convolute}.rs`, `lpn_pouw.rs`, `lean/Hfhss/LpnProfiles.lean`): Replaces multi-plane CRT and rounding with zero-noise sparse LPN over `GF(2^31 - 1)` for `9.92x` online speedup on RX 6750 XT (`99.8 ms` vs `989.8 ms` on `gate|up T = 4`, `max c_eff = 1.0031`, `< 2^-123` modeled false-accept). Shipping profiles: `Everyday80` default (`n_1 = 256`, `3.72 GiB` 64-layer trunk hint, `155.6`-bit Prange / `130.0`-bit dual), `Standard128` (`n_1 = 512`, `7.44 GiB`, `151.9` / `130.0`), and `Legacy1024` (`14.88 GiB`). Selectable Expand-Convolute `L^T` preserves exact `L^T W` with `1.7x` / `3.6x` / `6.3x` setup speedups over dense on 32-thread EPYC Milan.

### Nonlinearities, Threshold 3PC, Private LoRA, KV Cache & Edge Head
- **Malicious 3PC (`Ext2(p61) × Ext2(m61)`)** (`crates/dark-3pc-core/`, `crates/dark-pouw/src/bin/dark_custodiand.rs`): Default MACs give `< 2^-121.97` single-guess forgery probability per affected plane. On a 3-process 64-layer Bonsai run, greedy decoding matched reference token `6253` and passed client MAC verification; `dark_custodiand` rejected all 14 injected faults ([full 64L](docs/vectors/bonsai_full64_ext2.json), [layer 0](docs/vectors/bonsai_layer0_ext2.json), [daemon](docs/vectors/custodian_ext2.json)).
- **Authenticated TCP threshold decryption** (`crates/dark-pouw/src/threshold_decrypt.rs`, `threshold_service.rs`): Three independent custodian daemons and an owner client communicate over TCP or Unix sockets with pinned Ed25519-signed ephemeral X25519 handshakes and AES-256-GCM-SIV binary framing. Each custodian independently settles the Q5 product before reserving a durable single-use nonce and rounding inside two-plane MPC (`21.6 s` for 8 rows of `5120 × 17408` on loopback).
- **2-evaluator verifiable-DPF splines** (`crates/dark-nonlin/src/vdpf_2pc.rs`): Evaluates exact cubic `SiLU` and `InvSqrt` tables with `Ext2(p61) × Ext2(m61)` MAC tags embedded in the DPF leaf payload, offline de Castro–Polychroniadou consistency verification, and one online message per evaluator followed by a batched MAC check (`< 2^-120.9` abort soundness against one malicious evaluator).
- **`C127` bilinear GLU leapfrogging, Per-Request Ingress Uplift & 1-Scalar `RMSNorm`** (`crates/dark-pouw/src/c127_glu_leapfrog.rs`, `partial_uplift.rs`, `c127_ctct_lora.rs`, `cached_lora.rs`, `lean/Hfhss/PartialUplift.lean`): Evaluates 1–3 consecutive `BilinearGLU` blocks per client round trip on a single server at `n = 2048`, certifying worst-case slot error `< 1/4` before encryption so rounded decryption matches the integer model exactly. Under strictly per-request `OneShotEphemeral` sessions (`0` `Flooded60` smudging overhead), `partial_uplift.rs` lifts compact 1-limb (`q_0 < 2^30`) sparse-subring (`s_0(X) · 1_{O_W}`, `h = 32`, deterministic wrap `|I| <= h/2 + 1 <= h + 1`) gap-rich ingress ciphertexts (`18.0×` smaller upload on `n = 2048`: `135.0 KiB` vs `2.43 MiB` per channel; `16.9 KiB` at `n = 256`) onto the `Fast30` chain via `ModRaise -> KS -> Trace_X -> CoeffToSlot_W -> Chebyshev EvalWrapStrip` and evaluates `[GDN, GDN, GDN]` interleaved with 1-scalar bottleneck `RMSNorm` refresh (both multiplicatively blinded client micro-assist and 0-RTT server Chebyshev-Newton / ROSETTA `4×32` segmented LUT `inv_sqrt` with `1.995e-4` max relative error across `[0.04, 4.0]`), reducing 64-layer WAN hops from `256` to `16` with error resetting to `0` at every `i % 4 == 3` Softmax boundary ([JSON](validation/results/partial_uplift_c127_bench.json)). For private adaptation, public `PTQ1_0` base weights carry `99.2%` of FLOPs while rank-32 LoRA adapters run under 30-bit `C127^(7)` FHE (`15.04 TOP/s` synthetic modular GEMM on RX 6750 XT AMDVLK) or 3-process cached Beaver MPC (`238.7 ms` gate / `230.0 ms` down, [results](validation/results/cached_lora_ext2_3proc.json)).
- **Helper-assisted table lookups, no blind rotation** (`crates/dark-pouw/src/half_server_fhe.rs`, `lean/Hfhss/HalfServerFhe.lean`): A server with public weights and a weightless, non-colluding helper evaluate any `f : Z_M -> Z_M` (`M <= 64`) on an LWE activation with no client round trip. The server key switches `Enc(x + mu)` to the helper's per-request key, the helper decrypts the uniform `x + mu` and returns `Enc(X^{-(x + mu)})`, and one sparse product with `P_mu(X) = sum_w f(w - mu) X^w` leaves `Enc(f(x))` in the constant coefficient. Queries are re-randomised and noise-flooded; the helper's key arrives from the client together with the response key, so a server cannot replay a query under its own key; at least 1% canaries are built by the same code path as real queries and can be opened only by revealing that construction. Ternary gated-FFN layers (products through two quarter-square lookups) match cleartext exactly. The noise channel is statistical, not negligible, at `q ~ 2^54` (see Assumptions). CPU reference.
- **Encrypted KV prefix vault & two-segment softmax** (`crates/dark-pouw/src/kv_prefix_vault.rs`): `HKDF-SHA256` from a 32-byte `WebAuthn` PRF root, `HMAC` prefix ids and `AES-256-GCM` records holding 3-bit `K`/`V` pages (e.g. `RotorQuant` codes and rotors, stored verbatim) plus fixed-size `GDN` state, so a resumed prefix needs no prefill. Tampered records, other prefixes, models or roots fail to open. `merge_public_private_attention` combines `(max, sum exp, weighted V)` summaries of a public and a private segment, matching one-pass attention to `2.9e-15` in `f64`; whoever summarises the public segment sees the query.
- **Incrementally masked `K`/`V` cache (`RSS-KV`) & `EdgeSovereignHead`** (`crates/dark-pouw/src/bin/bonsai27b_full_layer0_3proc/attn_rns.rs`, `crates/dark-3pc-core/src/mpc/ringmpc.rs`, `crates/dark-pouw/src/edge_head.rs`): Each appended `K`/`V` row is masked once instead of re-masking the full history (`KvMode::Legacy` kept for A/B). Total 3-custodian traffic per layer per decode step drops from `184.2 MB` to `16.2 MB` at `1024` context (`11.4x`), `48.6 MB` to `6.5 MB` at `256` (`7.5x`), and `14.7 MB` to `4.1 MB` at `64` (`3.6x`). `EdgeSovereignHead` executes the `5120 -> 248,320` ternary head and top-k locally while `SpecBatcher` emits fixed-width `T`-row batches regardless of speculative acceptance length.

### Shared Wire Format, WASM Verifier & Erasure Receipts
- **`hfhss-wire` & `hfhss-wire-wasm`** (`crates/hfhss-wire/`, `crates/hfhss-wire-wasm/`): `#![no_std]`, zero-alloc core sharing `Fp61`, `Ext5`, and `TurboSHAKE256` via `dsig-field`, with a straight-line `#[cfg(target_os = "solana")]` `keccak_p12` path, RFC 8032 strict Ed25519/X25519, generalized `PTJ1`/`PTC1` single-column disputes (`K in {5120, 6144, 10240, 17408}`, `N <= 248,320`), `1,072 B` `ErasureReceipt`s, and zero-custodian RLWE settlement. Compiles to the `183 KiB` `docs/hfhss_wire.wasm` powering the browser verifier.
- **3-of-3 `ErasureReceipt`s & Solana SBF audit bridge** (`crates/dark-pcg-custody/src/verifiable_unlearn.rs`, `crates/dark-pouw/src/pouw_receipt.rs`): Episode factors and masks are 3-of-3 additively shared with independent per-custodian MAC key shares and no replicated pair seeds; a `1,072 B` strict Ed25519 receipt chains `prev_commits` across all three custodians. `BonsaiAuditReceipt` bundles `DPWT`, `PTJ1`/`PTC1` (`198 B` job / `1,205 B` `K = 5120` cache, byte-verified against `dreggference_col_dispute.so` in LiteSVM at `132,252 CU`), `AuditVerifyExpectation`, and the erasure receipt.

## Measured Benchmarks

All figures below come from archived runs in [`validation/results/`](validation/results/).

| Workload | Profile / Hardware | Measured Result | Verification / Notes |
| --- | --- | ---: | --- |
| `StreamReinsPIRe-PTQ1` (`mlp.gate_proj`, `K = 5120`, 1 block) | `Everyday80` (default) / 32T EPYC Milan | `54.0 KiB` upload · `0 B` hint · `2.5 s` prestage (1r) · `6.5 ms` online scan, `0` NTTs · `0.05 ms` verify | Exact vs integer GEMM · `97.5` / `85.6` Core-SVP ([JSON](validation/results/stream_reinspire_direct_wavefront.json)) |
| `StreamReinsPIRe-PTQ1` (`mlp.gate_proj`, `K = 5120`, 1 block) | `Standard128` / 32T EPYC Milan | `108.0 KiB` upload · `0 B` hint · `10.8 s` prestage (1r) · `8.5 ms` online scan, `0` NTTs · `0.07 ms` verify | Exact vs integer GEMM · `247.0` / `214.9` Core-SVP ([JSON](validation/results/stream_reinspire_direct_wavefront.json)) |
| Maverick RAA recursive sparse verify (`5120 × 5120`, `B = 1 / 4`) | `Q_STREAM` `Everyday80` & `Standard128` / 32T EPYC Milan | `0.67 ms` (`0.54 ms/L` `B=4`) · `0.79 ms/L` `Std128` · `169 B` key · `331 KiB` proof | `0 B` weights · `0 B` secret state · `82.0` / `133.5`-bit IT PQ ([JSON](validation/results/request_ceremony_raa_bench.json)) |
| `OneShotEphemeral` `C127` 1-limb uplift + 3 GDN + 2 1-scalar `RMSNorm`s | `n = 2048` (`18+3`) & `n = 256` / 32T EPYC Milan | `18.0×` smaller upload (`135 KiB/ch` `n=2048`, `16.9 KiB/ch` `n=256`) · `5.86 s` / `1.94 s` 3-GDN+2-RMSNorm · `cos = 0.9836` / `0.9992` | `139.8`-bit PQ at `n = 2048` · `256 -> 16` WAN hops · 0-RTT poly RMSNorm `cos = 0.99997` ([JSON](validation/results/partial_uplift_c127_bench.json)) |
| Helper-assisted lookups, 3-layer ternary gated FFN (`d = 16`, 288 lookups, `M = 64`) | `Everyday80` (default) / 32T EPYC Milan, both roles in one process | `0.67 ms`/lookup · `5.5 KiB` query, `27 KiB` answer · `94.5 KiB` client upload · 4 helper rounds/layer | Exact vs cleartext · noise channel `< 2^-19.4`/lookup ([JSON](validation/results/half_server_fhe_bench.json)) |
| Helper-assisted lookups, same network | `Standard128` / 32T EPYC Milan | `1.28 ms`/lookup · `11 KiB` query, `54 KiB` answer · `189 KiB` client upload | Exact vs cleartext · noise channel `< 2^-18.4`/lookup ([JSON](validation/results/half_server_fhe_bench.json)) |
| KV prefix vault (24 layers, 4096 tokens, `dim 1024`, synthetic pages) | 32T EPYC Milan | `73 MiB` record · `141 ms` seal · `112 ms` open | Byte-exact round trip ([JSON](validation/results/half_server_fhe_bench.json)) |
| Dark-PoUW GPU `ffn_gate` (`5120 × 17408`, `T = 2048`) | RX 6750 XT Mesa RADV | `61.87 ms` (`11.80 TOPS`) | Stock `ggml` Vulkan: `66.26 ms` |
| Full 64-layer Bonsai-27B MTP (`DPW_SETTLE=1`) | `Standard128` / RX 6750 XT | `13.19 s/tok` (`2.08×`) | `3,627/3,627` pre-decrypt settled · `0.800%` `rel_err` |
| Exact `M31` `LPN-PoUW` (`gate\|up`, `T = 4`) | RX 6750 XT Vulkan | `99.8 ms` (`9.92×` vs `989.8 ms`) | Exact mod `M31` · `max c_eff = 1.0031` |
| Optimal-LPN Expand-Convolute `L^T W` setup | `n_1 = 256 / 512 / 1024` / 32T EPYC Milan | `1.7×` / `3.6×` / `6.3×` vs dense | Exact `L^T W` · `3.72 / 7.44 / 14.88 GiB` 64L trunk hint ([log](validation/results/epyc_milan_unlocks_tests_and_benches.log)) |
| Masked `K`/`V` cache (`RSS-KV`, 1 layer, 3 custodians) | `ctx = 64 / 256 / 1024` / 32T EPYC Milan | `4.1 / 6.5 / 16.2 MB` (`3.6× / 7.5× / 11.4×`) | vs legacy `14.7 / 48.6 / 184.2 MB` ([log](validation/results/epyc_milan_unlocks_tests_and_benches.log)) |
| Layer-0 48-tok low-round 3PC / Dark Attention `8k` | 32-core EPYC Milan | `64.8 s` (`179` rds) / `8.19 s` (`109` rds) | `cos = 0.9999992` / `max_err = 6.08e-6` |
| Layer-3 attention + `Ext2` splines (48 prefill / 1 decode) | 3-process EPYC Milan | `3.89 GB` + `2.56 GB` / `95.3 MB` + `64.5 MB` | `cos > 0.999999997` ([JSON](validation/results/bonsai27b_attn_rns_layer3.json)) |
| Synthetic 30-bit `C127^(7)` modular GEMM (`5120×5120×9216`) | RX 6750 XT AMDVLK | `160.66 ms` (`15.04 TOP/s`) | `0 B` scratch spills · `1,477,158/1,477,158` exact |
| Solana SBF `PTJ1`/`PTC1` + `1,072 B` `ErasureReceipt` | LiteSVM cross-check | `132,252 CU` dispute · `183,271 CU` erasure | `198/198 B` `PTJ1` · `1,205/1,205 B` `PTC1` |

Lean 4.36.0 proofs in [`lean/Hfhss/`](lean/Hfhss/) and [`lean-real/HfhssReal/`](lean-real/HfhssReal/) formalize the core algebraic soundness, verify-before-decrypt (`IND-CPA^D` / CCA), Bernstein tails, `StreamReinsPIRe`, LPN profiles, two-plane `Ext2` MACs, 3-of-3 erasure confidentiality, and several counterexamples to broken external schemes, with dependencies pinned in [`lean/Hfhss/AuditAxioms.lean`](lean/Hfhss/AuditAxioms.lean).

## Run Locally

The root Cargo workspace builds all nine crates in `crates/` with a shared lockfile.

```sh
# 1. Threshold decryption, StreamReinsPIRe, and PTJ1/BonsaiAuditReceipt tests
cargo test --release --locked -p dark-pouw --lib -- threshold_decrypt pouw_receipt stream_reinspire

# 2. 1,072 B 3-custodian ErasureReceipt and offline-forgery rejection tests
cargo test --release --locked -p dark-pcg-custody --lib verifiable_unlearn

# 3. Helper-assisted lookups and the KV prefix vault
cargo test --release --locked -p dark-pouw --lib -- half_server_fhe kv_prefix_vault

# 4. Build the Lean 4 proof suite (and check the browser WASM verifier with `node --test validation/verifier.test.cjs`)
(cd lean && lake build)
```

To regenerate the browser verifier's `5120 × 34816` `PTQ1_0` proof vector:
```sh
cargo run --release --manifest-path crates/dark-pouw/Cargo.toml --example export_web_proof_vector -- docs/vectors/real_bonsai27b_proof.json
```

## Repository Map

| Path | Role |
| --- | --- |
| `crates/hfhss-wire/` | `#![no_std]` zero-alloc wire schemas, `Fp61`/`Ext5`/`TurboSHAKE256`, SBF `keccak_p12`, strict Ed25519/X25519, `PTJ1`/`PTC1`, `ErasureReceipt`, ZC RLWE settlement |
| `crates/hfhss-wire-wasm/` | `wasm32-unknown-unknown` `cdylib` target compiled to `docs/hfhss_wire.wasm` (`183 KiB`) |
| `crates/dark-pouw/` | `StreamReinsPIRe-PTQ1`, `Dark-PoUW` Compact-MLWE, `M31` `LPN-PoUW` + Optimal-LPN, `threshold_decrypt`/`threshold_service`, `pouw_receipt`, `half_server_fhe`, `kv_prefix_vault`, `C127` LoRA & GLU leapfrogging, `edge_head`, Vulkan miner, `dark_custodiand` |
| `crates/dark-3pc-core/` | Active-malicious 3PC over `F_p61` and `Z_{p61 * m61}` with `Ext2` MACs and incrementally masked `K`/`V` (`ringmpc`) |
| `crates/dark-nonlin/` | 2-evaluator verifiable-DPF splines (`vdpf_2pc`), 3PC shifted splines, RNS truncation, and extension-field SPDZ reference |
| `crates/dark-pcg-custody/` | TurboSHAKE256 stream expansion, GGM puncturing, and `1,072 B` 3-of-3 `ErasureReceipt`s (`verifiable_unlearn`) |
| `crates/dark-fhe-active/` | Actively secure threshold Matrix-LWE harness |
| `crates/dark-ram/` | Private memory access experiments |
| `crates/witness-enc/` | BN254 witness-encryption prototype and Merkle evidence escrow |
| `lean/`, `lean-real/` | Lean 4.36.0 base modules, axiom audit, and Mathlib companion |
| `docs/`, `paper-dark-pouw/` | GitHub Pages verifier (`docs/index.html`, `docs/hfhss_wire.wasm`), `SECURITY_MODEL.md`, `SINGLE_SERVER_FHE.md`, Typst paper (`main.pdf`) |
| `validation/`, `notes/`, `rtl/`, `spikes/` | Archived benchmark JSONs/logs, engineering notes, multiplier-free `p61` systolic RTL (`0` `$mul` cells in Yosys), and lattice estimators |

## Assumptions & Scope

See [`docs/SECURITY_MODEL.md`](docs/SECURITY_MODEL.md) for the complete specification.

- **Networked threshold service:** The three-daemon TCP/Unix handshake (`threshold_service.rs`) is custom-assembled here and has no external audit; tests run all processes on loopback. An abort after session start permanently locks that session key, and a UC proof for the networked daemon remains open. Single-process helper APIs model trusted preprocessing.
- **Erasure snapshot boundary:** Erased-episode confidentiality holds if at least one of the three custodians deletes its 3-of-3 additive share. Two pre-erasure snapshots reveal nothing about an erased episode; all three pre-erasure snapshots recover it. The receipt authenticates the live-state transition.
- **Metadata leakage:** Encryption and 3PC protect prompt and response contents, not sequence lengths, stop-token positions, or MTP timing. Deployments sensitive to length leakage need fixed-bucket padding (`{64, 256, 1024, 4096}`).
- **Weight root governance:** `Ptq1WeightTree` rank checks block simple low-rank shortcuts, not miner-chosen signed Hadamard transforms; model roots must be governance-attested.
- **Computational integrity boundaries:** `BonsaiAuditReceipt` verifies matmuls via pre-decrypt `Settled`, `Ext2` MACs, `DPWT`, and `PTJ1` single-column fraud proofs (no outer lattice-SNARK wrapper). `c127_glu_leapfrog` protects confidentiality under RLWE against the server but does not verify server computation.
- **Helper-assisted lookups:** Server and helper together recover the client key. The server is trusted to blind (`mu = 0` would show the helper `x`), and nothing proves it applied the weights or tables. Each lookup leaks at most `delta / (2F + 1)` through ciphertext noise (about `2^-19` with the worst-case bound); a request refuses to pass an accumulated `2^-8`. Making this negligible needs a wider modulus. A helper corrupting a single answer is caught only if it hits a canary (about 1% in large batches).
- **Benchmark scope:** TPU `v5e`/`v6e` HBM-spill figures in `validation/results/tpu_matrix_fhe_30bit.json` are deviceless `libtpu` AOT compiler outputs, not hardware wall-clock measurements. Legacy `--trunc-bits --dealer-free` splines and Mode B carry documented leakage caveats in [`notes/bonsai27b-3proc-malicious.md`](notes/bonsai27b-3proc-malicious.md); default builds use TwoPlane `Ext2` `rns_trunc`.

## Sibling Repositories

| Repository | Role | Live Page |
| --- | --- | --- |
| [**`dreggference`**](https://github.com/emberian/dreggference) | Solana SBF confidential AI inference channels (`DRGCHN01`) & `PTJ1` single-column fraud court | [Explorer](https://emberian.github.io/dreggference/) |
| **`hfhss`** *(this repo)* | `StreamReinsPIRe-PTQ1`, `Dark-PoUW` / `LPN-PoUW`, `Ext2` 3PC, VDPF splines, `C127` GLU, and `ErasureReceipt`s | [Live Verifier](https://emberian.github.io/hfhss/) |
| [**`llama-dark-pouw`**](https://github.com/emberian/llama-dark-pouw/tree/dark-pouw) | Metal & Vulkan GPU miner/runtime for `PTQ1_0` Matrix-LWE, `LPN-PoUW`, and zero-custodian RLWE over 27B ternary models | — |
| [**`dsig-v2`**](https://github.com/emberian/dsig-v2) | Native `Circle-P256`, `GF(2^64)` binary spine, `WRegion`/Law #1 coprocessors, `Radix8-Ajtai`/`TTRP-PikkuFold`, and Shielded Dark FBA | [Overview](https://emberian.github.io/dsig-v2/) |
| [**`panzk`**](https://github.com/emberian/panzk) | Pancake semantic zkVM, `Circle-P256` + `GF(2^64)` passkeys, `zkTLS` receipts, and zero-copy parsers | [Overview](https://emberian.github.io/panzk/) |
| [**`qsag`**](https://github.com/emberian/qsag) | Native `sol_keccak256` Solana PQ treasury, `Cut-the-Hash` signing, Beam `Hem` / `QSAGIVC2`, and 19-chain migration | [Overview](https://emberian.github.io/qsag/) |
| [**`keygate`**](https://github.com/emberian/keygate) | Non-possession credential broker, policy-gated Solana & channel signing, and PQ output guardrails | — |
| [**`zkml-research`**](https://github.com/emberian/zkml-research) | Open research notes, measurements, and verdicts on verifiable ML and encrypted inference | [Index](https://emberian.github.io/zkml-research/) |
| [**`aikwua`**](https://github.com/emberian/aikwua) | Survey and hiding PQ telemetry-chain proof demo for verifying AI datacenter compute | — |

## License

Dual-licensed under [Apache-2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT).
