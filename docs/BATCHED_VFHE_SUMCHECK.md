# Zero-Copy PDA `Ring71 + OuterLab` (`n0 = 900`) and Batched Multi-Projection `PTQ1_0` Sumcheck on Solana SBF

This document specifies the design, cryptographic soundness, and measured Agave SBF (`LiteSVM`, `cargo-build-sbf 4.0.0`, `platform-tools v1.53`, `rustc 1.89.0`) benchmarks for the standalone zero-allocator Solana program and host prover in `crates/dreggference-batch-sumcheck/`.

## Summary of Results

| Capability | Status | Heap (`SBF`) | Stack Warnings | Peak CU / tx | Key Measurement |
| --- | --- | ---: | ---: | ---: | --- |
| Full-scale `r2` (`n0 = 900`, `50,492 B` real fixture, 2-round outer-committed `t`) | Live in SBF (`LiteSVM`) | `0 B` (`no_allocator!()`) | `0` | `919,070` | `1,362` verify steps, `810.4 KiB` zero-copy account, `100%` rent reclaimed (`4.474 SOL`) |
| `r1` (`n0 = 16`, `7,776 B` real fixture) | Live in SBF (`LiteSVM`) | `0 B` | `0` | `726,452` | `30` verify steps, `13,493,543` total CU (`131.8 KiB` state account) |
| 20-round Dense `PTQ1_0` Sumcheck (`4 × 512 × 512 = 1.05M` weights, 16 users) | Live in SBF (`LiteSVM`) | `0 B` | `0` | `97,111` | `1,848 B` proof, `36.3 ms` host prover, 1 verification tx |
| 28-round 27B-scale `PTQ1_0` Sumcheck (`16 × 4096 × 4096 = 268.4M` weights, 256 users) | Live in SBF (`LiteSVM`) | `0 B` | `0` | `138,102` | `2,568 B` proof, `88.2 ms` host prover, 1 verification tx |
| Chained `PTQ1_0` Sumcheck + Exact IO MLEs + Static-Weight `Ring71` Opening (`4 × 32 × 32`, `n0 = 59`) | Live in SBF (`LiteSVM`) | `0 B` | `0` | `726,703` | `61,794 CU` Sumcheck, `1,184,837 CU` exact IO MLEs, `98` opening steps, `10.3 ms` prover |
| Chained `PTQ1_0` Sumcheck + Static-Weight `Ring71` Opening (`4 × 128 × 128 = 65,536` weights, `n0 = 937`) | Live in SBF (`LiteSVM`) | `0 B` | `0` | `730,906` | `79,631 CU` Sumcheck, `1,141` opening steps, `31,548 B` opening proof, `163.3 ms` prover |
| Amortized On-Chain Cost (28-round Sumcheck + `r2` `n0 = 900`, `256` users, `$150` SOL) | Measured (`LiteSVM`) | `0 B` | `0` | `919,070` | **`$0.004189` / user** (`0` priority fee) · **`$0.004744` / user** (`1,000` μ-lamports/CU) |

---

## 1. Killing the `256 KiB` SBF Heap Wall with Zero-Copy Account Memory

### Why `r2` (`n0 = 900`) Previously OOM'd Solana SBF

Each power-basis `Ring71` element (`Z_{p61}[X] / Phi_71(X)`, degree 70) occupies `70 × 8 = 560 B` unpacked. At `n0 = 900` (`tests/fixtures/ring71_outer_lab_r2.bin`, `50,492 B`, 2-round outer-committed `t`, Module-SIS root Hermite factor `delta_0 <= 1.0045`):

- `lane` alone requires `900 × 560 = 504,000 B` (`492.2 KiB`).
- During Round 0 folding (`arity = 4`, `bw = 225`, `rank_a = 7`, `rank_o = 6`, `digits = 4`, `n_out = 337`), `lane_next` adds `337 × 560 = 188,720 B` (`184.3 KiB`).
- Heap-allocating `OuterLabVerifyState` plus a serialization `Vec<u8>` exceeds Solana SBF's hard `256 KiB` heap limit on the very first step.

### Zero-Copy Account Layout (`pinocchio::no_allocator!()`)

Solana accounts support up to `10 MiB` (`10,485,760 B`) of zero-copy borrowed memory allocated in a single top-level `SystemProgram::CreateAccountWithSeed` transaction (`150 CU`), with `100%` of rent lamports reclaimed upon `IX_CLOSE_ACCOUNT`.

`crates/dreggference-batch-sumcheck` links `pinocchio::no_allocator!()` (provably `0 B` SBF heap) and stores every verifier array in-place inside a deterministic offset-indexed account (`magic = "ZCLB"`):

- **Fixed Header & Cached NTT Scratch (`121,488 B` = `118.6 KiB`):**
  - Session metadata, authority pubkey, pinned frozen proof buffer SHA-256 digest, canonical `OuterLabPlan` (up to 8 rounds), `RoundOffsets`, duplex `Transcript` (`338 B`), `XofRng` state, `rhs` / `rhs_next` / `rhs_f`, streaming Golomb-Rice / flat `unpack_l2_witness` cursor (`gr_qsum[0..62]`), JL projection/beta/combine work buffers, cached `eq_lo[0..256]` table for Sumcheck-chained openings, cached `alpha_a_ntt` / `alpha_bt_ntt` / `alpha_bh_ntt` (eliminating `2,247` redundant forward NTTs in `r2`), CRS row `XofRng`s, and `lane_acc` / `a_acc[0..16]`.
- **Dynamic Tail Regions (exact per-plan sizing):**
  - `lane[0..max_lane_rings]` (`504,000 B` for `r2`)
  - `lane_next[0..max_next_rings]` (`188,720 B` for `r2`, reused in-place for `z_coeffs` during `FinalUnpack` and `FinalCols`)
  - `neg_ca[0..max_neg_ca]` (`15,680 B` for `r2`)
  - `neg_hc[0..max_neg_hc]` (`0 B` for `r2`)
- **Total `r2` (`n0 = 900`) state account size:** **`829,888 B` (`810.4 KiB`)** — `< 8%` of Solana's `10 MiB` account ceiling.

### Key SBF Systems Optimizations

1. **Frozen proof buffer (`PBUF`):** `IX_APPEND_CHUNK` auto-freezes the proof buffer once `written_len == total_len` and computes its `SHA-256` digest once via native `sol_sha256`. Subsequent `IX_STEP_OLAB` calls verify the pinned `32 B` digest in O(1) without re-hashing `50 KiB` per step (`~50k CU` saved per tx).
2. **Native 64-bit widening arithmetic:** `mul64_wide_lt62` (`4` native `mul64` instructions, zero carries for inputs `< 2^62`) and `mul64_hi` eliminate software `__multi3` calls across `Fp61`, `Ext5`, and `Ring71` Shoup/CRT butterflies.
3. **Zero-NTT sparse short-challenge folding:** `cs[b] ∈ C_{28,9}` products in `RoundFoldInit`, `RoundFoldCols`, `FinalInit`, and `FinalCols` run directly in power basis (`add_mul_short_chal_assign`), and `alpha_{a,bt,bh}` NTTs are cached once in the account.
4. **Streaming canonical `unpack_l2_witness`:** Decodes Golomb-Rice (`0..=61`) and flat (`0x80`) final witnesses directly into `z_coeffs` in-place while accumulating exact per-`k` quotient sums `qsum[k]` on the fly (`sum (u >> k) + count * (k + 1)`), preserving bit-exact canonical optimality checks with `0 B` heap.
5. **Zero stack warnings:** Every phase handler uses `< 4,096 B` of SBF stack (`cargo-build-sbf 4.0.0` emits `0` stack warnings and `0` compiler warnings; `.so` binary size is `~320 KiB`).

### Measured Full-Scale `r2` (`n0 = 900`) Per-Phase Breakdown (`LiteSVM`)

Fixture: `tests/fixtures/ring71_outer_lab_r2.bin` (`50,492 B`, `SHA-256: 10a9f806...`, `n0 = 900`, Round 0: `arity=4, bw=225, rank_a=7, commit_t=true, rank_o=6, digits=4, n_out=337`; Round 1: `arity=3, bw=113, rank_a=9`).

| Phase | Steps | Max CU / tx | Avg CU / tx | Total CU |
| --- | ---: | ---: | ---: | ---: |
| Upload (`50,492 B` in `<= 960 B` chunks) | 55 | 2,000 | 665 | 36,575 |
| State account alloc (`829,888 B`) + `InitOlabStandalone` | 2 | 60,788 | 30,469 | 60,938 |
| `InitLane` (`n0 = 900`, 32 rings/tx) | 29 | 821,502 | 795,339 | 23,064,831 |
| `InitAndJl` (Rounds 0 & 1) | 2 | 875,792 | 591,295 | 1,182,590 |
| `JlBeta` (3 copies × 2 rounds) | 6 | 426,853 | 309,314 | 1,855,885 |
| `JlCombine` (48 quads/tx, Rounds 0 & 1) | 853 | 727,022 | 698,193 | 595,559,416 |
| `RoundFoldInit` (row-chunked sub-stages) | 10 | 700,427 | 383,486 | 3,834,860 |
| `RoundFoldCols` (`n_out = 337`, 1 col/tx) | 337 | 727,924 | 632,339 | 213,098,387 |
| `FinalInit` (3 sub-stages) | 3 | 707,870 | 456,298 | 1,368,895 |
| `FinalUnpack` (`7,910` coeffs, streaming GR check) | 8 | 872,370 | 861,998 | 6,895,988 |
| `FinalCols` (`bw = 113`, `rank_a = 9` + final CRT check) | 114 | 919,070 | 873,397 | 99,567,325 |
| Close state + proof accounts (`100%` rent reclaimed) | 2 | 205 | 204 | 407 |
| **Total (`r2` `n0 = 900`)** | **1,421** | **919,070** | **666,099** | **946,526,097** |

Rent reclaimed on close: `4,216,481,280` lamports (`state`) + `257,556,000` lamports (`proof`) = `4.47403728 SOL` returned to the exact lamport (`net rent = 0 lamports`).

---

## 2. Batched Multi-Projection `PTQ1_0` Sumcheck + Static-Weight `Ring71` Opening

### Cryptographic Relation

Let $W \in \mathbb{Z}^{P \times K \times N}$ be a registered ternary/group-scaled `PTQ1_0` weight tensor ($P = 2^{v_p}$ projections, $K = 2^{v_k}$ inner dimension, $N = 2^{v_n}$ output dimension, $v_w = v_p + v_k + v_n \le 28$). The weight tensor is packed into $n_0 = \lceil 2^{v_w} / 70 \rceil$ short `Ring71` elements $w_{\text{ring}} \in R_{71}^{n_0}$ and **committed ONCE statically** via `OuterLab` round-0 Ajtai commitment $C_W$ (`weight_commit_root = SHA-256("dreggference/static-w-commit/v1" || crs_seed || plan || round0.t_msg)`).

For a batch of $M = 2^{v_m}$ concurrent user/token rows across all $P$ projections with committed `(batch_b_root, batch_y_root, batch_z_root)`, the prover proves:
$$Y_c^{(p)}[m, n] + Q_5 \cdot Z_{\text{wrap}}^{(p)}[m, n] \equiv \sum_{k=0}^{K-1} B_c^{(p)}[m, k] \cdot W^{(p)}[k, n] \pmod{p_{61}}$$
where $Q_5 = 251 \cdot 241 \cdot 239 \cdot 233 \cdot 229 = 771{,}400{,}770{,}593$ and $p_{61} = 2^{61} - 2^{54} + 1$.

### Protocol & Soundness

1. **Batch Compression (`Ext5 = F_{p61}[X]/(X^5 - X - 5)`):**
   The single-slice `sol_sha256` Fiat–Shamir transcript absorbs the `144 B` statement (`weight_commit_root`, `batch_{b,y,z}_root`, `q_mod`, `num_users`, `(v_p, v_m, v_k, v_n)`) and draws batching coordinates $\tau_p \in S_3^{v_p}$, $\tau_m \in S_3^{v_m}$, $\tau_n \in S_3^{v_n}$ from the degree-2 challenge subspace $S_3 = \{c_0 + c_1 X + c_2 X^2\} \subset \text{Ext5}$ ($|S_3| = p_{61}^3 \approx 2^{182.97}$).
   Let $\widetilde{B}^*(p, k) = \sum_m \text{eq}(\tau_m, m) \widetilde{B}_c(p, m, k)$. The batched claim is:
   $$C_0 = \widetilde{Y}_c(\tau_p, \tau_m, \tau_n) + Q_5 \widetilde{Z}_{\text{wrap}}(\tau_p, \tau_m, \tau_n) = \sum_{p, k, n} \text{eq}(\tau_p, p)\,\text{eq}(\tau_n, n)\,\widetilde{B}^*(p, k)\,\widetilde{W}(p, k, n).$$
2. **Factored Two-Pass Sumcheck Prover & Single-Tx SBF Verifier:**
   - $v_p$ degree-3 rounds binding $p \to r_p \in S_3^{v_p}$ (3 `Ext5` evals/round: $p(0), p(2), p(3)$),
   - $v_k$ degree-2 rounds binding $k \to r_k \in S_3^{v_k}$ (2 `Ext5` evals/round: $p(0), p(2)$),
   - $v_n$ degree-2 rounds binding $n \to r_n \in S_3^{v_n}$ (2 `Ext5` evals/round: $p(0), p(2)$).
   - Verifier interpolates each round via Newton forward differences using 11-product `mul_s3` and 6-product `mul_s3_s3` Karatsuba kernels (`0 B` heap) and asserts the boundary equation:
     $$C_{\text{final}} \stackrel{?}{=} \text{eq}(\tau_p, r_p) \cdot \text{eq}(\tau_n, r_n) \cdot \widetilde{B}_c(r_p, \tau_m, r_k) \cdot \widetilde{W}(r_p, r_k, r_n).$$
   - Optional `IX_VERIFY_IO_MATRICES` hashes staged `(B_c, Y_c, Z_wrap)` buffers against `batch_{b,y,z}_root` and evaluates exact multilinear extensions in O(2^d) with a 28-slot stack (`0 B` heap).
   - **Sumcheck + Batching Soundness Error:** $\le \frac{v_p + v_m + v_n + 3 v_p + 2 v_k + 2 v_n}{p_{61}^3} < 2^{-176}$ for up to 28 rounds.
3. **Chaining Straight into Static-Weight `Ring71 + OuterLab` Opening (`IX_CHAIN_SUMCHECK_TO_OLAB`):**
   - The single multilinear claim $\widetilde{W}(r_p, r_k, r_n) = w^* = (w^*_0, \dots, w^*_4) \in \text{Ext5}$ is 5 `Fp61` inner products against the `eq(r_pt, ·)` limbs.
   - Prover supplies 5 `Ring71` trace rings `y_0..y_4` (`2,670 B`). On-chain SBF checks `static_weight_commit_root(crs_seed, plan, round0.t_msg) == sc_state.weight_commit_root` (binding to static $C_W$) AND `Tr(y_m) == w^*_m` for $m \in \{0..4\}$, draws 5 degree-2 batching multipliers $\gamma_0, \dots, \gamma_4 \in R_{71}$ (field batching error $p_{61}^{-3} < 2^{-182}$ over $R_{71} = \text{GF}(p_{61}^{70})$), streams `lane_0` in-place via `InitLaneFromEq`, and runs the full Zero-Copy PDA `OuterLab` verifier!

### Measured Sumcheck & Chained Opening Benchmarks (`LiteSVM`)

| Benchmark | Tensor Shape ($P \times K \times N$) | Rounds | Proof Size | Host Prover | SBF Verify CU |
| --- | --- | ---: | ---: | ---: | ---: |
| Chained small (`n0 = 59`, + exact IO MLEs) | $4 \times 32 \times 32$ (`4,096` wts, 4 users) | 12 | `1,208 B` SC + `10,793 B` open | `0.8 ms` SC / `13.0 ms` open | **`61,794 CU`** SC · `726,703` peak open |
| Chained large (`n0 = 937` > `r2`!) | $4 \times 128 \times 128$ (`65,536` wts, 16 users) | 16 | `1,528 B` SC + `31,548 B` open | `4.1 ms` SC / `163.3 ms` open | **`79,631 CU`** SC · `730,906` peak open |
| Dense 20-round `PTQ1_0` Sumcheck | $4 \times 512 \times 512$ (`1.05M` wts, 16 users) | 20 | `1,848 B` | `36.3 ms` | **`97,111 CU`** (1 tx) |
| 27B-scale 28-round `PTQ1_0` Sumcheck | $16 \times 4096 \times 4096$ (`268.4M` wts, 256 users) | 28 | `2,568 B` | `88.2 ms` | **`138,102 CU`** (1 tx) |

---

## 3. Amortized On-Chain USD Cost Across `1, 16, 64, 256` Concurrent Users

Measured directly in `LiteSVM` combining a **28-round 27B-scale `PTQ1_0` Sumcheck** (`136,123–138,256 CU`) with a **full-scale `r2` (`n0 = 900`, `delta_0 <= 1.0045`) Zero-Copy PDA `Ring71 + OuterLab` opening** (`1,421` total txs including upload, alloc, init, 1,362 steps, and close; peak `919,070 CU/tx`; `0 B` SBF heap).

Pricing assumptions: Solana base fee = `5,000` lamports/tx, SOL = `$150`, net rent = `$0.00` (100% reclaimed on close), shown at `0` and `1,000` micro-lamports/CU priority fee.

| Concurrent Users | 28-Round SC CU | Total Batch Txs | Total Batch CU | Batch Cost (`0` pf) | Amortized Cost / User (`0` pf) | Amortized Cost / User (`1k` μL/CU) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **1** | `136,123` | `1,430` | `946,665,092` | `$1.07250` | **`$1.072500`** | `$1.214500` |
| **16** | `137,215` | `1,430` | `946,666,184` | `$1.07250` | **`$0.067031`** | `$0.075906` |
| **64** | `137,698` | `1,430` | `946,666,667` | `$1.07250` | **`$0.016758`** | `$0.018977` |
| **256** | `138,256` | `1,430` | `946,667,225` | `$1.07250` | **`$0.004189`** | **`$0.004744`** |

Because the static weight commitment $C_W$ is opened **once per batch** regardless of how many concurrent user rows $M$ enter the Sumcheck, batching `256` concurrent users reduces full post-quantum on-chain inference verification from `$1.07 / user` down to **`$0.0042 / user` (`~0.42¢`)** — while keeping every single Solana transaction under `1.0M CU` and `0 B` SBF heap.

---

## 4. Adversarial Negative Tests & Reproduction

All tests execute against the compiled `target/deploy/dreggference_batch_sumcheck.so` inside Agave SBF (`LiteSVM`):

- `rejects_corrupted_sumcheck_round_poly`: 1-bit flip in round-0 polynomial -> rejected with `Custom(203)` (`FinalBoundaryMismatch`).
- `rejects_forged_matmul_entry_in_batch`: `+1` tamper on a single `Y_c` matrix entry -> rejected both on IO check (`Custom(204)` `IoRootMismatch`) and when re-proved with forged `batch_y_root` against honest weights (`Custom(203)` `FinalBoundaryMismatch`).
- `rejects_wrong_static_weight_commitment`: rival weight matrix `W'` differing by 1 trit from registered `W` -> rejected immediately at chain init with `Custom(110)` (`WrongStaticCommitment`).
- `rejects_flipped_r2_proof_byte`: 1-bit flip inside real `tests/fixtures/ring71_outer_lab_r2.bin` -> rejected in SBF with `Custom(105)` (`JlTraceMismatch`).
- `rejects_unauthorized_rent_close`: non-authority signer attempting rent extraction -> rejected with `IllegalOwner`.

### Reproduce Locally

```bash
cd crates/dreggference-batch-sumcheck
cargo-build-sbf
cargo test --release --test svm_batch_sumcheck -- --nocapture --test-threads=1
```
