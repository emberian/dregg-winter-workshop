# Ternary Bonsai 2.5 27B, layer-0 SwiGLU under 5-plane Dark-PoUW

Raw numbers: `validation/results/bonsai27b_layer0_dark_pouw.json` (i9-12900 build server, 16 P-core threads, 10 GB cgroup memory cap).
Binary: `crates/dark-pouw/src/bin/bonsai27b_dark_pouw_e2e.rs`.

## What runs

Real tensors from `prism-ml/Ternary-Bonsai-2.5-27B-mlx-2bit` (layer 0 MLP: `post_attention_layernorm`, `gate_proj`,
`up_proj`, `down_proj` with their FP16 scales, biases and Hadamard signs; full `embed_tokens`). Prompts are rendered
with the model's default chat template (xhigh system line for the long prompt) and tokenized with the repository's BPE
tokenizer. Each batch is the first `T` tokens of one prompt (T = 40 from a 48-token prompt, T = 512 from a 540-token
prompt).

**Scope:** the residual entering the MLP is the token embedding. The Gated-DeltaNet mixer of layer 0 is not
evaluated, either in the clear or under MPC, and the run is a single OS process. Custodians, miner and client are
simulated in that one process, so the wall-clock figures add the custodians' times instead of overlapping them.

Format facts checked on the real tensors: every code is in `{0, 1, 2}` (code 3 never occurs) and `bias == -scale` in
every group, so the weights are exactly ternary. `gate` and `up` share one sign vector, which is what makes stacking
them valid. The `post_attention_layernorm` weights lie in `[0, 1.003]`, so they are used directly (already `1 + w`).

## Pipeline (per batch)

1. Client `Q20` shares, then 3PC RMSNorm (existing `eval_rmsnorm_3pc`, public prescale 64).
2. Each custodian applies signed `H_1024` to its own `Fp61` share (`signed_fwht_fp61`). This costs 0 bytes and
   no multiplications.
3. Exact rescale to integers (`convert::rescale_fp61_to_i128_3pc`).
4. Matrix-LWE over `Q5 = 251*241*239*233*229` (2^39.49), `D_LWE5 = 2560` (historical measurements below were taken at `d_LWE = 2048`). `seed_a`, the noise seeds and the dealer
   seeds come from `/dev/urandom`, with a per-key batch counter and a sample cap of 2^16 rows.
5. One stacked `[W_gate | W_up]` job (`5120 x 34816`) on 5 byte planes: commitment, mining with `TurboSHAKE256`
   tickets, and a winning-tile proof that is proved and verified.
6. Quotient lift `Z` and public settlement. With hard range checks on `B`, `Y5` and `Z`, the identity
   `B*W = Y5 + Q5*Z` is checked by Freivalds mod `p61` (one `B61Ext5` probe) and mod `M61` (three probes).
7. 3-custodian decryption from offline hints `U_p = S_p W`, then the generalized joint rounding.
8. Gate columns go to the `Z_2^18` ring. SiLU is a 64-bucket cubic spline with SPDZ MACs and a Fiat–Shamir
   `Ext5` batch check per chunk of 2^20 gates. Pairs of gates share one batched 4-key EvalFull.
9. `silu(g) * u` by 3PC Beaver multiplication, then local signed `H_1024` over 17 blocks, then rescale, encryption
   and the `W_down` job (`17408 x 5120`). The client opens `y`.

## Two places where the design differs from the brief

**Group scales are not ternary-compatible as stated.** Bonsai stores one FP16 scale per (output row, 128-input
group). Inside a row the scales vary by about ±15% (log-std 6.5%) and are not rank one, so they cannot be moved to the
activation side or applied after a pure-ternary GEMM. The integer weight is therefore `t * q[n,g]` with
`q = round(s / mean_row(s) * lq)` and `lq = 12`, plus a per-column float scale applied after decryption. The ratio
error is 2.4% rms, `max |W| = 16` for gate|up and 19 for down. That ratio error is what limits the cosine (about
0.9998). `lq = 1` gives the pure-ternary case, at cosine about 0.998 in a numpy check.

**Five planes cannot pin the integer product.** `|B W|` is about 2^57 while `Q5` is 2^39.5. The miner therefore
also returns `Z`, computed with one `i64` high-limb GEMM: `B_hi = B >> 8`, and the dropped term is below
`2^8 * ||W_n||_1`, far under `Q5 / 2`. Settlement proves `Y5 = B W mod Q5`, which is exactly what decryption needs.
The tests reject a single wrong `Y5` entry, an out-of-range `Y5` with a compensating `Z`, and a shifted `Z`.

## Security and correctness parameters

- **Core-SVP**, from `python3 spikes/compact_mlwe_lwe_estimate.py --q5 --n 2048`:
  - At `Q5`, `d = 2048`, `m ≤ 2^16`: `beta = 494`, 144.2 b classical, 130.9 b quantum.
  - At `Q_PT6` the same `d` gives 113.3 b, which fails.
  - The concrete BKZ-simulation estimator (`validation/concrete_lattice_estimator.py`) has not been run for `Q5`.
- **Decryption Δ.** Each projection gets the smallest Δ whose Bernstein tail bound, using its actual column norms
  and unioned over all decrypted entries, is at most 2^-64. Result: gate|up `Δ = 2^15` (bound 2^-72.3 at T=40,
  2^-68.6 at T=512); down `Δ = 2^16` (2^-101 / 2^-97.5).
- **Message window, gate|up: rigorous.** RMSNorm bounds `||x_n||_2 ≤ γ_max sqrt(5120)` publicly, and
  Cauchy–Schwarz then bounds every message. The measured `||X||_2` is at most 0.44 of that bound.
- **Message window, down: calibrated, not proven.** The worst-case bound is about sqrt(K) too loose and would leave
  about 1 bit of activation precision. The scale is set from a separate public calibration prompt with 4× headroom.
  Measured `max|M|` is 0.19 to 0.21 of the window, while the Cauchy–Schwarz ratio is 3.8 to 4.4. So overflow did not
  happen in these runs, but nothing in the protocol rules it out.
- **SiLU domain.** The 64-bucket cubic has 1.01e-5 sup error on [-8, 8), checked over every ring point and both
  carry cases; a quadratic on 64 buckets reaches only 2e-4. The real calibration gate reaches |g| = 9.69, so the e2e
  uses [-16, 16), where the sup error is **1.59e-4**, not the 5e-5 target. No gate entry fell outside the domain in
  either run.

## Results (i9-12900, 16 threads, load average about 19 from other tenants during the run)

| | T = 40 | T = 512 |
|---|---|---|
| cos(y_mlp) vs cleartext f32 Bonsai | 0.999813 | 0.999801 |
| max abs error on `y` | 0.30 | 0.62 |
| native cleartext f32 (dequantized dense, this repo's kernel) | 201 ms (106 GFLOP/s) | 3885 ms (70 GFLOP/s) |
| dark total (all stages summed) | 11.4 s | 91.6 s |
| slowdown vs that baseline | 56.8× | 23.6× |
| WAN (counted plus modeled, see below) | 583 MB | 7.46 GB |

The baseline is a plain 4×8-blocked f32 kernel, not a tuned BLAS and not a packed-ternary kernel. Against an
optimized f32 GEMM (about 1 TFLOP/s and up on this CPU) the slowdown would be roughly 10× larger, so read these ratios
as upper-bound-flattering.

Stage costs at T = 512 (ms):

| Stage | ms |
|---|---|
| RMSNorm 3PC | 1327 |
| Encrypt gate\|up | 1460 |
| Miner gate\|up (commit 899, solve wall 3781, CRT 833, lift 3409, settle 765) | 9833 |
| Decrypt gate\|up | 11834 |
| Gate to ring | 2005 |
| SiLU-64 | 35316 |
| silu·up | 8195 |
| Encrypt down | 6721 |
| Miner down | 8427 |
| Decrypt down | 2835 |

At T = 512 the 3PC nonlinear layers and decryption now cost more than mining. At T = 40, mining dominates, mostly
weight-side noise (`K × N × r`) that does not shrink with `T`.

Offline (once per weight load): integer weights 0.5 s, planes 1.4 s, keygen 1.2 s, hints 20.5 s. Hints take
982 MB across the three custodians.

**WAN accounting.**
- Exact byte counts: ciphertext upload (5 B per entry plus seed), `Y5` download (5 B per entry), settlement claim
  (`Z` at 3 B per entry plus a winning-tile CBOR of about 5.6 KB), and SiLU DPF keys (132 B per evaluator per gate).
- Modeled with per-entry formulas in the binary: RMSNorm, conversions, joint rounding (48 B per entry), SiLU online
  (118 B per gate), and silu·up.
- At T = 512 the total is dominated by SiLU keys (2.35 GB), silu·up (1.57 GB) and SiLU online traffic (1.1 GB).

## The three optimizations, measured

- **Stacking `[W_gate | W_up]`.** Separate gate and up jobs on the same ciphertext compared with one stacked job,
  T = 40, over three runs: 1.06×, 0.87× and 1.34×. That is within the noise from other tenants on the server. At
  `m_pad = 128`, stacking saves only the activation-side work (A strips, left noise, one proof, one settlement, one
  `A` expansion). The dominant weight-side noise and the mining are proportional to `N` either way. Stacking cuts the
  number of jobs, proofs and settlements; it is not a compute win in this engine.
- **64-bucket cubic SiLU.** On 65,536 gates (i9-12900):

  | Spline | ms | DPF key size |
  |---|---|---|
  | linear-4096 | 5834 | 228 B |
  | quad-256 | 804 | 164 B |
  | cubic-64 | 500 | 132 B |

  That is 11.7× faster than linear-4096 and 1.6× faster than quad-256.
- **4-way EvalFull.** Batched 4-key EvalFull on 64-leaf keys: 7977 ns against 10770 ns for four single calls on AVX2
  (1.35×). On the Mac's portable Keccak there is no gain (11966 against 11500 ns).
- **Shared AVX2 Keccak.** The AVX2 4-way `Keccak-p[1600,12]` now lives in `dark_nonlin::turboshake` behind a runtime
  dispatch. `dark_pouw::keccak_x4::turboshake256_x4`, the mining ticket hash, uses it instead of a private copy.
  Equality with scalar was tested on the x86 server.

## Reproduce

```
cargo build --release --bin bonsai27b_dark_pouw_e2e   # RUSTFLAGS="-C target-cpu=native"
BONSAI27B_DIR=<dir with layer0_real.safetensors, embed_tokens.safetensors, tokenizer.json> \
target/release/bonsai27b_dark_pouw_e2e --t 40,512 --unstacked-at 40 --threads 16 --json out.json
```

Tests:
- `cargo test --release --lib bonsai_ternary_pouw` (dark-pouw), covering CRT and FWHT, exact 3-custodian
  decryption, the settlement controls, the sample cap and fresh batches.
- `cargo test --release --lib -- spline64 batch4 x4_tests` (dark-nonlin).
- `keccak_x4::tests` (dark-pouw, x86 only).

## Not done

- Gated-DeltaNet mixer, in the clear or under MPC.
- Separate custodian and miner OS processes over sockets.
- A proof of the down-projection message window, which is calibrated.
- A SiLU domain wider than [-8, 8) that still meets 5e-5 with 64 buckets.
- A carry-aware DCF variant that would halve the cubic's evaluation window.
