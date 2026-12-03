# `hfhss` — Dark-PoUW Encrypted Inference, Exact `M31` `LPN-PoUW`, Malicious 3PC & Smudging-Free Threshold Decryption

[![Live Verifier](https://img.shields.io/badge/Live_Verifier-emberian.github.io%2Fhfhss-f59e0b?style=flat-square)](https://emberian.github.io/hfhss/)
[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-38bdf8?style=flat-square)](LICENSE-APACHE)

> **Live in-browser 5120×34816 `PTQ1_0` verifier & recorded 3PC runs:** [emberian.github.io/hfhss](https://emberian.github.io/hfhss/) · **Candid Security Model:** [`docs/SECURITY_MODEL.md`](docs/SECURITY_MODEL.md) · **Paper:** [`paper-dark-pouw/main.pdf`](paper-dark-pouw/main.pdf)

`hfhss` is a Rust + Lean 4 + Vulkan/Metal cryptography workspace (`MIT OR Apache-2.0`) for **confidential AI inference, private LoRA adaptation, and cryptographically verifiable unlearning** where no untrusted GPU miner or single custodian ever sees the user's prompt.

Tags on figures: `[Measured]` points to archived result files in `validation/results/`; `[Modeled]` indicates analytical/compiler rooflines; `[Mechanized]` names a Lean 4 theorem (`0 sorry`) in `lean/Hfhss/` or `lean-real/HfhssReal/`.

---

## Why `hfhss` exists

1. **Conventional proof-of-work burns energy on throwaway hashes, while "decentralized AI" broadcasts your prompt in plaintext.** **Dark-PoUW** lets untrusted GPU workers mine real `PTQ1_0` ternary LLM matmuls directly on encrypted activations, verified against registered weight roots and exact dual-prime integer settlement *before* any custodian decrypts.
2. **Naive lattice FHE leaks keys under `IND-CPA^D` (Li–Micciancio) and active CCA reaction oracles.** `hfhss` enforces **verify-before-decrypt (`Settled`)**, deterministic Cauchy–Schwarz/Hölder activation bounds (sub-Gaussian Bernstein tails strictly on i.i.d. LWE noise), zero-noise `M31` `LPN-PoUW`, and **settled Q5 terminal decryption over three local custodian processes** inside `Ext2(p61) × Ext2(m61)` 3PC.
3. **Erasure custody needs one honest custodian.** The 1,072-byte erasure receipt binds the live-state MAC check to the previous heads and all three custodian signatures. Episode factors and masks are 3-of-3 additively shared, with an independent MAC key share per custodian and no replicated pair seed (`crates/dark-pcg-custody/src/verifiable_unlearn.rs`). Two colluding custodians, even with their pre-erasure snapshots, cannot reconstruct an erased episode once the third has erased its share. All three pre-erasure snapshots can.

---

## What actually ships today

### 1. Tier-1 Blind GPU Mining (`Dark-PoUW` Compact-MLWE & Exact `M31` `LPN-PoUW`)
- **Full 64-layer `Ternary-Bonsai-2.5-27B` dark MTP inference (`Standard128` default / `Everyday80` opt-in):** Fused GPU `PTQ1_0` mining reaches **`11.80 TOPS`** on AMD RX 6750 XT Vulkan (`61.87 ms` vs stock `ggml` Vulkan `66.26 ms` at `T=2048`), settling all `3,627/3,627` matmuls pre-decrypt in **`13.19 s/tok`** (`2.08×` over `27.44 s/tok`, `0.800%` mean `rel_err`, `68.4%` MTP accept) paired with [`llama-dark-pouw`](https://github.com/emberian/llama-dark-pouw/tree/dark-pouw). Opt-in `Everyday80` (`L=16`, measured at the former `D=1472`; the profile now ships `D=1536`) caches `100%` (`401/401`) weights in `11.37–11.65 GiB/custodian` (`2,416/2,416` pass on M2 Max Metal).
- **Single-plane exact `M31` `LPN-PoUW` (`crates/dark-pouw/src/{lpn_mask,lpn_pouw}.rs`):** Replaces 5/6-plane Matrix-LWE CRT + rounding with exact sparse-LPN cancellation in `GF(2^31 - 1)` for **`9.92×` online speedup** on RX 6750 XT (`99.8 ms` vs `989.8 ms` on `gate|up T=4`), zero noise, single-process settlement modeling three pair-held probe sets (modeled false acceptance `< 2^-123`), `max c_eff = 1.0031`, and wash-mining dominance.
- **Plane-independent `PTQ1_0` weight binding (`Ptq1WeightTree`):** Commits `128×128` `PTQ1_0` blocks (`0 B` dense randomizer bloat) and checks multi-scale admissibility (`full ≥ 127`, all 12 off-diagonal `32×32 ≥ 24`, multi-scale Kronecker `16×16 ≥ 12`). These tests screen simple shortcuts. Governance must attest the model root to exclude miner-chosen signed Hadamard transforms, which can pass every rank test.

### 2. Full 64-Layer Malicious 3PC (`Ext2(p61) × Ext2(m61)`) & Smudging-Free Threshold Decryption
- The Bonsai runner and `dark_custodiand` use `Ext2(p61) × Ext2(m61)` MACs by default. A single independent MAC-key guess in an affected plane succeeds with probability at most `1/min(p61,m61)² < 2^-121.97`. Values occupy 16 bytes and tags occupy 32 bytes. With one input token, the three-process 64-layer run returned token `6253`, matched the reference and passed the client MAC. In a separate Layer-0 run, output cosine was `0.999999`. The daemon rejected all 14 injected faults and each weakened control accepted. [Full model](docs/vectors/bonsai_full64_ext2.json) · [Layer 0](docs/vectors/bonsai_layer0_ext2.json) · [Daemon](docs/vectors/custodian_ext2.json)
- With the extension-field spline checks enabled, layer 3 used 3.889 GB online and 2.563 GB offline for 48 prefill tokens. The next decode used 95.27 MB online and 64.48 MB offline. Attention cosine against the reference exceeded 0.999999997 in both runs. [Layer 3 measurements](validation/results/bonsai27b_attn_rns_layer3.json)
- **Settled threshold decryption.** Three custodian processes independently verify the owner-authorized Q5 product and round it inside two-plane extension-field MPC. Each holds two provisioned pair secrets. Commit–reveal OS randomness and persistent single-use session records protect retries. The worst per-element truncation openings have log₂ distance bounds of −67 for Q5 and −60 for PT6. The terminal service accepts Q5. PT6 has a separate rounding test.

### 3. Tier-2 Hybrid Private LoRA (`C127^(7)` 30-Bit Matrix-FHE) & Solana SBF Audit Bridge
- **Hybrid Open-Base Dark-PoUW + Encrypted Private LoRA (`crates/dark-pouw/src/{c127_ctct_lora,private_finetune}.rs`):** Public `PTQ1_0` weights handle `99.2%` of FLOPs while creator LoRA adapters `(A, B)` stay encrypted under 30-bit `C127^(7)` Matrix-FHE (`15.04 TOP/s` synthetic modular-GEMM kernel microbenchmark using `gemm_pt32` on RX 6750 XT AMDVLK, `27.3×` over 24T CPU, `0 B` scratch spills; deviceless Google `libtpu` AOT shows `0 B` HBM spills on `v5e`/`v6e` — compiler AOT, not physical TPU wall-clock) or cached Beaver multiplication with three in-process roles using two-plane extension MACs, fresh calls and authenticated output shares. The separate three-process runner evaluated both rank-32 adapter shapes at four rows. Its outputs matched the integer reference in every coordinate, with online times of 238.7 ms (gate) and 230.0 ms (down). [Three-process adapter measurements](validation/results/cached_lora_ext2_3proc.json)
- **Honest Solana SBF Dispute & Erasure Bridge (`crates/dark-pouw/src/pouw_receipt.rs`, `crates/dark-pcg-custody/src/verifiable_unlearn.rs`):**
  - `BonsaiAuditReceipt` bundles **directly verified Solana SBF artifacts** with **zero synthetic OLAB/SNARK wrapper theater**: `DPWT` winning-tile proof, **`PTJ1` / `PTC1`** single-column dispute (`198 B` job, `136 B` ix-0, `32 B` ix-1, `1,205 B` `PTC1` cache holding the 40-tile `1,160 B` `K=5120` opening — verified `198/198 B` and `1,205/1,205 B` live against compiled `dreggference_col_dispute.so` in LiteSVM), verifier-owned `AuditVerifyExpectation` binding all 8 commitments, and **`1,072 B`** 3-custodian strict Ed25519-attested `prev_commits`-chained `ErasureReceipt`.

### 4. Zero-Custodian Open-Weight Mode (`crates/dark-pouw/src/zero_custodian_pouw.rs`)
- **No committee, no client-side hint.** The matrix `A` and the hint `H = A·W mod Q5` are public per registered weight; the client's `S` is ephemeral and independent of an RLWE key `sk`. Each `S[m,d]` is encrypted as a *constant polynomial* of `Z_q[X]/(X^n+1)`, so `S·H` falls out of one slotwise NTT-domain product on the miner (no automorphisms, no key-switching keys). The miner returns `Y = B·W` and `b*`; the client settles both relations by Freivalds before `sk` decrypts anything (the ePrint 2026/3039 order), then rounds to the exact `X·W`. Modulus `Q_RLWE = 1 + 8192·333·Q5` (61-bit prime); `Standard128` uses `D = 2560, n = 4096`, `Everyday80` uses `D = 1536, n = 2048`. Lean: `lean/Hfhss/ZeroCustodianRlwe.lean`.
- **Measured** on real Bonsai layer-0 weights (16 threads EPYC Milan, `validation/results/zero_custodian_bench_epyc_milan.json`; exact at every size): miner `16–20 rows/s` (`Standard128`) and `36–37 rows/s` (`Everyday80`) on `gate_proj 5120×17408` (shared box, other builds were running); session state `< 0.4 MB`; per-row session upload `381 MiB` / `114 MiB`; the `ClientSettledSketch` (`0.72 MB`) settles the one-row product in `0.23 ms` (`0.11 ms` at `5120×5120`) without reading `W`, `6.4 ms` for 128 rows. **Not thin on the wire** (the upload is large), and mask settlement still reads the hint: the mask relation has no `< 1 MB` sketch.

### 5. Full-Model 27B Unlocks (`stream_reinspire.rs`, `bonsai_ternary_pouw.rs`, `lpn_mask.rs`, `attn_rns.rs`, `edge_head.rs`)
Two security tiers are first-class everywhere below: **`Everyday80` (`>= 80`-bit quantum, the default)** and **`Standard128` (`>= 128`-bit quantum)**, measured side by side.

- **`StreamReinsPIRe-PTQ1`** (`crates/dark-pouw/src/stream_reinspire.rs`, `lean/Hfhss/StreamReinsPire.lean`). The public matrix is block-negacyclic `A_l = [N(a_0) | ... | N(a_{B-1})]`, so the scan `Y = B_in·W` is the plain `PTQ1_0` integer GEMM (`q_in = Q5` to `q ~ 2^54` sandwich) and the mask `A·W` of each `n`-column block is `ceil(K/n)` ring products per column, consumed by single-key two-mask ring packing (`b*`, public `A_1, A_2`; the client decrypts with `(s, tau_{-1}(s))` and uploads one Galois key). No hint is stored between layers. A pre-decrypt `StreamPackingSketch` (`tau = 4` field probes, `256 KiB`/layer at `n = 2048`) and the scan settlement both pass before `s` is read; `sk_reads == 0` on every tampered answer. Independent secret per token row; `X^t s` and `tau_g(s)` reuse is refused and the shift reuse is demonstrated to leak.

| `[Measured]` bb2 (32 threads), real layer-0 `mlp.gate_proj` `K = 5120`, `lq = 12`, one block | `Everyday80` (default) | `Standard128` |
| --- | ---: | ---: |
| Ring `(n, q, z, ell)` | `(2048, 2^54, 2^14, 4)` | `(4096, 2^54, 2^14, 4)` |
| Core-SVP classical / quantum (estimator run, `validation/concrete_lattice_estimator.py`) | `97.5` / `85.6` | `247.0` / `214.9` |
| Session upload per row (`ZcParams` before: `114.4 MiB` / `381.3 MiB`) | **`54.0 KiB`** (`2,169x` smaller) | **`108.0 KiB`** (`3,615x` smaller) |
| Permanent server hint | `0 B` (before: `273 GB` / `536 GB` across 401 matrices) | `0 B` |
| Working set of one block in this CPU implementation | `134 MB` | `537 MB` |
| Derived `Delta` / plaintext window `|X·W|` | `2^31` / `2^22 - 2` | `2^32` / `2^21 - 2` |
| Largest measured phase error | `2^27.7` (`Delta/2 = 2^30`) | `2^28.7` (`Delta/2 = 2^31`) |
| Hint `A·W` of one block: streamed vs dense `A·W` (dense extrapolated from 8 columns) | `71 ms` vs `49 s` | `194 ms` vs `204 s` |
| Response of 1 row (`Y`, `Z`, `b*`) / public `A_1, A_2` of the block | `30.2 KB` / `27.6 KB` | `60.4 KB` / `55.3 KB` |
| Miner, 1 row / 4 rows, scan + one packed block | `2.48 s` / `3.77 s` | `10.5 s` / `16.0 s` |
| Decryption vs independent integer product | exact | exact |

  The scratch RAM of the doc's fused GPU design (`20` / `40 MB`) is not what this CPU reference uses: it holds the `n x n` mask polynomials of one block (`134` / `537 MB`) and nothing else; the packing chains are sequential per block and the block-level mask is parallel over columns. The `Std128L127` row (`Q_RLWE`, `z = 2^16`, `122 KiB`) is a sizing row only; the arithmetic of the module is fixed to `q ~ 2^54`. The modular `ZcHintNtt` path and the precomputed `sandwich_pack.rs` path remain; this module is the variant with no stored hint.
- **Post-`H_1024` `INT6`/`INT5` clamping and shared-sign stacking** (`bonsai_ternary_pouw.rs`): integer Cauchy-Schwarz guard `400 ||x||^2 <= 49 x_max^2 K`, adversarial Dirac preimages scaled before encryption; `[qkv|z]`, `[q|k|v]`, `[gate|up]` stacked with signs asserted equal at load (`400 -> 256` trunk calls, `-25.42%` query width). Plane counts from the real bounds: `down_proj` `lq = 12` `Q6 -> Q5`, `lq ~ 100` `Q7 -> Q6`, `gate|up` `K = 5120` `Q4` at `lq <= 2` (`Q5` at `lq = 8` and `12`: the joint-round window stops the `Q4` of the scouting table).
- **Optimal-`LPN` profiles** (`lpn_mask.rs`, `lpn_mask/profile.rs`, `lpn_mask/expand_convolute.rs`, `lean/Hfhss/LpnProfiles.lean`): `Everyday80` `n_1 = 256` (default; `3.72 GiB` 64-layer trunk hint, `155.6` bit Prange, `130.0` dual), `Standard128` `n_1 = 512` (`7.44 GiB`, `151.9` / `130.0`), `Legacy1024` (`14.88 GiB`, `147.9` / `130.0`). Expand-Convolute `L^T` is selectable and keeps `L^T W` exact; setup speedup over dense, measured on bb2: `1.7x` (`n_1 = 256`), `3.6x` (`512`), `6.3x` (`1024`).
- **Incrementally masked `K`/`V` cache and the edge head** (`attn_rns.rs`, `ringmpc.rs`, `edge_head.rs`): each new `K`/`V` row is masked once at append, so a decode step opens only the new row and the output matrices; `KvMode::Legacy` keeps the whole-cache re-masking for A/B. Measured per layer per step, all three custodians: `16.2 MB` vs `184.2 MB` at `1024` context (`11.4x`), `6.5 MB` vs `48.6 MB` at `256` (`7.5x`), `4.1 MB` vs `14.7 MB` at `64` (`3.6x`) (`validation/results/bb2_unlocks_tests_and_benches.log`). `EdgeSovereignHead` runs the `5120 -> 248,320` ternary head and top-k locally and `SpecBatcher` always submits exactly `T` rows (constant batch for every acceptance length); the committed cache length still advances by the accepted length.

---

## Measured Benchmarks & Lean 4 Formal Verification

### Selected `[Measured]` Benchmarks (`validation/results/`)
| Workload | Hardware & Mode | Measured Result | Exactness / Soundness |
| --- | --- | ---: | --- |
| **Dark-PoUW GPU `ffn_gate` (`5120×17408`, `T=2048`)** | RX 6750 XT Mesa RADV | **`61.87 ms` (`11.80 TOPS`)** | Faster than stock `ggml` Vulkan (`66.26 ms`) |
| **Full 64-layer Bonsai-27B MTP (`DPW_SETTLE=1`)** | RX 6750 XT `Standard128` | **`13.19 s/tok`** (`2.08×` faster) | `3,627/3,627` pre-decrypt settled · `0.800%` `rel_err` |
| **Single-plane exact `M31` `LPN-PoUW` (`gate|up T=4`)** | RX 6750 XT Vulkan | **`99.8 ms`** (**`9.92×`** vs `989.8 ms`) | Exact mod `M31` · `< 2^-123` pre-unmask · `max c_eff = 1.0031` |
| **64-layer Bonsai Ext2, three custodian processes** | 4 threads per custodian | 1/1 greedy token matched | MAC passed on the returned token |
| **Layer-0 48-tok low-round 3PC / Dark Attention `8k`** | 32-core EPYC Milan | **`64.8 s`** (`179` rds) / **`8.19 s`** (`109` rds) | `cos = 0.9999992` / `max_err = 6.08e-6` |
| **Synthetic 30-bit modular-GEMM kernel `gemm_pt32` (`5120×5120×9216`)** | RX 6750 XT AMDVLK | **`160.66 ms` (`15.04 TOP/s`)** | `0 B` spills · `1,477,158/1,477,158` words exact |
| **Solana SBF `PTJ1`/`PTC1` + `1,072 B` `ErasureReceipt`** | LiteSVM cross-check | `198/198 B` `PTJ1` · `1,205/1,205 B` `PTC1` | `132,252 CU` dispute · `183,271 CU` precompile erasure |

### Lean 4.36.0 Formal Assurance (`0 sorry`) & Cryptanalytic Falsifiers
- The Lean 4 kernel checks the base library and Mathlib companion. `AuditAxioms.lean` imports the base modules and pins selected theorem dependencies with `#guard_msgs`.
  - **`Hfhss.IndCpaDAndVerifyBeforeDecrypt`** (`d4a84ec`): `approx_decryption_recovers_sk_equation`, `rlwe_single_query_sk_recovery`, `mlwe_d_query_full_sk_recovery`, `lpn_exact_recovery_zero_noise_leakage`, `int_cauchy_schwarz_sq`, `exact_rounding_destroys_bounded_noise`, `verify_before_decrypt_blocks_malformed_ct_oracle`, `post_settle_mutation_bypasses_verify_before_decrypt`, `c127_approx_requires_rounding_or_flooding`.
  - **`Hfhss.ErasureHonestModel`** (`d4a84ec`): `unsigned_erasure_receipt_forgeable`, `three_corrupt_snapshots_recover_target`, `replicated_cnf_two_corrupt_recovers_target`, `one_honest_custodian_erasure_it_unrecoverable` (independent additive-sharing model only), `signed_chained_erasure_blocks_lazy_and_stale`.
  - Core protocol & security suites: `DarkPouw`, `WeightRandomizer`, `BernsteinAndEveryday80` + `HfhssReal/Bernstein`, `SettlementSoundness`, `LpnMask`, `LpnPouw`, `RnsTruncation`, `TwoPlane3pcSound`, `ActiveFhe`, `C127LeveledChain30`, `ReceiverRerandomisation`, `SilentPcgAndRevocation`, plus mechanized falsifiers of published constructions (3-party local rounding `BKS`/`2026/485`, static-`evk` half-space leaks, `2025/1767` Galois-ring char-2 bug, `2025/1905` Symphony slack forgery, power-of-two `Φ_{2^k}` factoring, and `F076` ultraflat NTRU autocorrelation leaks).

---

## Run in 3 Commands

The root Cargo workspace builds the seven packages in `crates/` with a shared lockfile. The benchmark and validation harnesses keep their measured build profiles and lockfiles.

```sh
# 1. Run smudging-free ePrint 2025/1781 threshold decryption & PTJ1/BonsaiAuditReceipt tests
cargo test --release --locked -p dark-pouw --lib threshold_decrypt && cargo test --release --locked -p dark-pouw --lib pouw_receipt

# 2. Run hardened 1,072 B 3-custodian ErasureReceipt & offline-forgery rejection tests
cargo test --release --locked -p dark-pcg-custody --lib verifiable_unlearn

# 3. Verify the Lean 4.36.0 proof suite
cd lean && lake build
```

*(To regenerate the live browser verifier's full-width `5120×34816` `PTQ1_0` proof vector: `cargo run --release --manifest-path crates/dark-pouw/Cargo.toml --example export_web_proof_vector -- docs/vectors/real_bonsai27b_proof.json`.)*

---

## Honest Threat Model & Explicit Scope Boundaries

Read [`docs/SECURITY_MODEL.md`](docs/SECURITY_MODEL.md) in full before citing any security guarantee:

1. **Threshold service boundary.** The terminal service releases exact integer results under the documented message and noise bounds. It runs as three custodian daemons and an owner client over mutually authenticated, encrypted TCP or Unix sockets with binary framing. Each custodian holds only its own two pair keys, hints, MAC key shares and durable ledger, and checks the miner's product before it uses any of them. The handshake is built here and has no external review. All tests run the processes on one machine. An abort after a session starts locks that key. A UC proof for this implementation remains open. The replicated hidden-layer path returns shares to the next layer, and the single-process APIs model trusted preprocessing. [Service invocation and trust boundary](docs/SECURITY_MODEL.md#settled-q5-terminal-service)
2. **Snapshot boundary.** A custodian may retain its RAM. Erased-episode confidentiality needs one custodian that erased its 3-of-3 additive share: two pre-erasure snapshots reveal nothing about the episode, all three recover it. A receipt authenticates a change in live state.
3. **Metadata leakage:** Encryption and 3PC hide prompt/response *contents*, **not** sequence lengths, stop-token positions, or MTP timing. Privacy-sensitive deployments must enforce fixed-bucket prompt/output padding (`{64, 256, 1024, 4096}`).
4. **Honest audit-receipt scope:** `BonsaiAuditReceipt` deliberately carries **no** outer lattice-SNARK wrapper; computational integrity across all 401 Bonsai-27B matmuls comes from pre-decrypt `Settled` + `Ext2 MAC2` + `DPWT` + `PTJ1` single-column fraud proofs + `1,072 B` attested `ErasureReceipt`.
5. **TPU & legacy 3PC caveats:** All TPU `v5e`/`v6e` figures are deviceless Google `libtpu` AOT compilations (`tpu_matrix_fhe_30bit.json`), not physical TPU wall-clock. Legacy `--trunc-bits --dealer-free` splines and Mode B carry documented leak caveats (`notes/bonsai27b-3proc-malicious.md`); use default TwoPlane `Ext2` `rns_trunc`.
6. **Algebra & hardware artifacts:** `rtl/` holds the multiplier-free `p61 = 2^61 - 2^54 + 1` systolic reducer (`0` `$mul` cells in Yosys) and `notes/` documents modeled designs (`TM-HSS`, epoch-folded Symphony, adjoint epoch verification) separately from `[Measured]` results.

---

## Repository Map

| Path | Role |
| --- | --- |
| `crates/dark-pouw/` | `Dark-PoUW` Compact-MLWE, `M31` `LPN-PoUW`, `threshold_decrypt` (`ePrint 2025/1781`), `pouw_receipt` (`PTJ1`/`PTC1`), `C127^(7)` Private LoRA, Vulkan datapath, two-plane `ringmpc`, Bonsai runner and `dark_custodiand` |
| `crates/dark-3pc-core/` | Shared 3-party active-malicious MPC core over `F_p61` and `Z_{p61 * m61}` with `Ext2` MACs: bounded-frame mesh, canonical field decoding, verified nonlinear gates |
| `crates/dark-nonlin/` | DPF/DCF, shifted splines, RNS truncation primitives and the extension-field SPDZ reference |
| `crates/dark-pcg-custody/` | TurboSHAKE256 stream expansion and GGM puncturing & `verifiable_unlearn` (`1,072 B` attested `ErasureReceipt`) |
| `crates/dark-fhe-active/` | Actively secure threshold Matrix-LWE harness |
| `crates/witness-enc/` | BN254 witness-encryption research prototype and Merkle evidence escrow |
| `crates/dark-ram/` | Private memory access experiments |
| `lean/`, `lean-real/` | Lean 4 base modules, axiom audit and Mathlib companion |
| `docs/`, `paper-dark-pouw/` | Interactive GitHub Pages verifier (`docs/index.html`), `docs/SECURITY_MODEL.md`, Typst paper (`main.pdf`) |
| `validation/`, `notes/`, `rtl/`, `spikes/` | Archived measurement JSONs, per-construction engineering notes, `p61` systolic RTL, `[Modeled]` estimator scripts |

---

## Constellation

| Repository | Role | Live Page |
| --- | --- | --- |
| [**`dreggference`**](https://github.com/emberian/dreggference) | Solana SBF confidential inference marketplace, Dark FBA (`FBA1`) & `PTJ1` single-column fraud court | [Explorer](https://emberian.github.io/dreggference/) |
| **`hfhss`** *(this repo)* | Dark-PoUW blind encrypted inference, `Ext2` 3PC, smudging-free threshold decrypt & `1,072 B` `ErasureReceipt`s | [Live Verifier](https://emberian.github.io/hfhss/) |
| [**`llama-dark-pouw`**](https://github.com/emberian/llama-dark-pouw/tree/dark-pouw) | Metal & Vulkan GPU miner/runtime for `PTQ1_0` Matrix-LWE & `LPN-PoUW` over 27B ternary models | — |
| [**`dsig-v2`**](https://github.com/emberian/dsig-v2) | Law #1 Lean-emitted ZK coprocessors, shared bit-table spine & 3-custodian `Ext5` Dark FBA | [Overview](https://emberian.github.io/dsig-v2/) |
| [**`panzk`**](https://github.com/emberian/panzk) | Pancake semantic zkVM + zero-knowledge WebAuthn ES256 passkey verifier (`113–132 ms` setup) | [Overview](https://emberian.github.io/panzk/) |
| [**`qsag`**](https://github.com/emberian/qsag) | PQ threshold signing (`Cut-the-Hash`), `< 4.1 ms` Beam aggregation (`Hem` / `QSAGIVC2`) & 19-chain migration | [Overview](https://emberian.github.io/qsag/) |
| [**`keygate`**](https://github.com/emberian/keygate) | Non-possession credential broker, isolated Solana signing with spend/allowlist caps & `< 30 ms` PQ guardrails | — |

## License

Dual-licensed under [Apache-2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT).
