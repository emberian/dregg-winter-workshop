# Stock checkpoints in the dark: rotation, static int8, wider weights

Lane `dark-quant`. The question: can the dark path run ordinary checkpoints (fp16/bf16 weights, activation
outliers), not only Ternary Bonsai? Two things were said to break: activation outliers wreck static `int8` and
LUT inputs, and 8-16-bit weights overflow `lpn_mask`'s single `M31` plane.

## 1. Cleartext falsifier: rotation + static int8 + the 2,049-bucket SiLU table

`spikes/quarot_static_int8.py` replaces every `nn.Linear` inside the decoder layers of a Hugging Face checkpoint
(attention and linear-attention projections, MLP) with the integer product the dark path computes:

* per-output-channel round-to-nearest `int8` weights;
* static `int8` activations, one public scale per activation (sites reading one tensor, `q, k, v` and `gate, up`,
  share one conversion), from WikiText-2 *train* (`max` or MSE-optimal clip), stochastic rounding as the bit-dealt
  truncation gives; clamps counted (each costs a comparison in the dark path);
* optionally a randomized blockwise Walsh-Hadamard rotation of every linear input, `W R` offline and `x R` online,
  block `min(K & -K, 1024)`: a local linear map on each custodian's additive share;
* optionally the wrap-free 2,049-bucket SiLU table of `nonlinear_falsifiers.rs` (`--mode lut`) on the exact integer
  gate, output `[-511, 511]` or `[-63, 63]`.

Not quantized, so not tested here: embeddings, the LM head, norms, attention scores/softmax, the linear-attention
recurrence and its depthwise convolution. Reference: the checkpoint in f32. Metrics on WikiText-2 *test*:
perplexity, teacher-forced top-1 agreement with the reference at every position, and greedy prefix agreement on
four fixed prompts (32 tokens; a fragile metric, one near-tie flips it).

### Qwen3.5-0.8B-Base (186 decoder linears, 96 activation conversions)

epyc_milan, commit 2c06e99, 32 x 512 WikiText-2 test tokens (16,352 predicted), calibration 16 x 512 train tokens.
`validation/results/dark_quant_qwen35_08b.json`.

| config | ppl | top-1 agreement | greedy prefix (of 32) | a8 clamped / elements |
|---|---|---|---|---|
| ref (f32) | 16.032 | 1 | 32 32 32 32 | - |
| w8 (weights only) | 16.059 | 0.978 | 12 28 32 32 | - |
| w8a8, max | 53.47 | 0.488 | 0 1 0 4 | 96 / 3.05e9 |
| w8a8, mse clip | 17.78 | 0.833 | 4 0 0 32 | 228,290 / 3.05e9 |
| rot w8a8, max | 16.193 | 0.945 | 4 22 1 32 | 2,725 / 3.05e9 |
| rot w8a8, mse clip | 16.104 | 0.963 | 5 28 32 32 | 429,771 / 3.05e9 |
| rot w8a8 mse + SiLU table +-511 | 16.110 | 0.948 | 5 9 1 32 | 428,205 / 3.05e9 (table clamps 48 / 1.42e9) |
| rot w8a8 mse + SiLU table +-63 | 17.052 | 0.871 | 0 9 0 32 | 437,411 / 3.05e9 (table clamps 49 / 1.42e9) |
| w8a8 mse + SiLU table +-63 (no rotation) | 19.193 | 0.774 | 1 1 0 4 | 219,431 / 3.05e9 (table clamps 35 / 1.42e9) |

Outliers (calibration `max|x| / rms(x)`, sampled sites): plain 15-291 (`self_attn.o_proj` 291, `mlp.down_proj`
98-125), rotated 5-16.

What this shows, and what it does not:

* The falsifier holds for this model. Without rotation, static `int8` with a max-calibrated scale is broken (ppl
  16.0 -> 53.5) and MSE clipping recovers only part (17.8). With rotation, static `int8` at a max-calibrated scale
  costs 0.16 ppl, at an MSE-clipped scale 0.07 ppl, about 2.7 times the 0.027 ppl that `int8` weights alone cost.
* The 2,049-bucket SiLU table at `+-511` output costs nothing measurable on top (16.104 -> 16.110). At `+-63` it
  costs 0.95 ppl, so `+-63` is not enough for this model, with or without rotation.
* A static scale clamps, even at the calibration maximum: 2,725 rotated elements on held-out text exceed it. The
  dark path therefore needs a clamp on every converted element (a comparison), or a range check that aborts on an
  out-of-range element and so leaks that it happened. MSE clipping clamps about 1.4e-4 of elements by design.
* Top-1 agreement is the sharper metric: rotated `mse` agrees with the reference on 96.3% of positions, `w8` alone
  on 97.8%. Greedy prefixes diverge early on two of the four prompts in every quantized config, `w8` included:
  near-ties flip.

### Mistral-7B-v0.1 (224 decoder linears, 128 activation conversions)

Not finished: the first run was killed by the box's OOM killer at a 44 GB peak (f32 weights on a shared box); the
rerun at 79d1085 (bf16 storage, f32 compute) is still running on epyc_milan under a load average of 100-300. Its plane
measurements are in section 2.

## 2. Wider weights through `lpn_mask`: stacked digit planes

`lpn_mask` lifts `X W` exactly when `128 max_j ||W[:, j]||_1 < M31 / 2`. Measured on the real weights above
(`lpn_planes` in the JSON, rotated and plain):

| model | int8, plain | int8, rotated (worst) | 16-bit one plane, plain / rotated | 16-bit two digit planes |
|---|---|---|---|---|
| Qwen3.5-0.8B (186 sites) | 186 fit | 186 fit (2^23.9) | 34 / 3 fit | 186 fit |
| Mistral-7B-v0.1 (224 sites) | 224 fit | 224 fit (2^25.7) | 0 / 0 fit | 224 fit |

So per-channel `int8` stock weights never needed a second plane (any `K < 66051` fits even at `|w| = 127`
everywhere); 16-bit weights do. Rotation makes it worse for one wide plane, because a rotated column is denser and
its `L1` norm grows.

`crates/dark-pouw/src/lpn_digits.rs`: `|w| <= 32512` is written as two balanced base-255 digits in `[-127, 127]`, and
the digit matrices are stacked as columns of one `int8` weight `[W_0 | W_1]`, which goes through `lpn_mask`
unchanged: one hint, one mask and one `T x K` message per custodian, one settlement whose probes cover both planes,
and `DigitWeight::combine` returns `X W_0 + 255 X W_1 = X W` over `Z`. Two-prime CRT (the outside notes' proposal)
is also exact but masks `X mod p_1` and `X mod p_2` separately: a second LPN instance and a second upload. Digit
planes need neither because only the public weight is wide. Up to three planes (`MAX_PLANES`).

Lean, `lean/Hfhss/LpnDigits.lean`:

* `lpn_digits_output_exact`: under `LpnMask.lpn_output_exact`'s hypotheses for the stacked weight `W` (shares,
  masks, hint, corrections, settled product, `|x| <= 128`, `2 * 128 * l1 < M31` on every stacked column), with
  `W`'s column `ix d j` equal to column `j` of plane `d` and `Wwide = sum_d B^d W_d`, the digit-weighted sum of the
  reconstructed stacked outputs is `(X Wwide)_ij`. This closes the link from the one-plane `lpn_output_exact` to the
  wide weight it encodes; the hypotheses are what `LpnWeightHint::precompute` checks on `DigitWeight::stacked`.
* `lpn_digits_wrong_output_rare`: a wrong combined entry forces a wrong stacked entry mod `M31`, so the one
  settlement's four probes accept at most `M31^(4M) / M31^4` of the probe tuples (`M` = stacked width).

Axioms: `propext`, `Quot.sound` (plus `Classical.choice` for the second).

Tests (`cargo test --lib lpn_digits`): the two-plane digit map is exact on all of `[-32512, 32512]` and refuses the
neighbours; the full protocol is exact on `K = 4096` 16-bit-class weights for an input row whose product
`127 ||W[:, 0]||_1` is past `p / 2`, where the single centered `M31` lift is wrong; a `+1` in one high-plane entry of
the miner's output is refused by the settlement; more than three planes are refused.

Security model: that of `lpn_mask`. Three custodians and a miner; the miner plus any one custodian learn nothing
about `X` under decisional LPN over `F_{M31}`; integrity of the product against the miner alone (secret probes held
by the custodians); semi-honest custodians (no MACs on the shares). The digit planes are a public function of the
public weight.

## 3. Dark-path cost against the ternary baseline

`crates/dark-pouw/src/bin/stock_lpn_bench.rs`: the real layer-0 SwiGLU projections of Ternary Bonsai 2.5 27B
(`[gate | up]` `K 5120 N 34816`, `down` `K 17408 N 5120`) in three encodings on one box and input, every run exact.
The cost of `lpn_mask` depends on the shape and the number of stacked columns, not on the entries, so this is the
ternary baseline against what a stock checkpoint of the same shape would cost.

i9_12900 (i9-12900, 16 threads), commit 59328ff, load average 80 before the run, so not a quiet box: two encodings with
the same kernel differ by up to 25% there. Medians of 3 after a warm-up, `T` input rows, milliseconds;
`validation/results/dark_quant_stock_lpn_i9_12900_loaded.json`.

| projection | encoding | stacked N | `128 max ||W_j||_1` | T=1 online (miner) | T=16 online (miner) | T=16 offline | `L^T W` |
|---|---|---|---|---|---|---|---|
| gate\|up | ternary (lq 12) | 34816 | 2^22.4 | 43.4 (42.5) | 147.7 (131.5) | 371.7 | 7.5 s, 143 MB |
| gate\|up | rotated int8 | 34816 | 2^24.4 | 34.8 (33.8) | 146.9 (131.6) | 317.1 | 7.5 s, 143 MB |
| gate\|up | rotated 16-bit, 2 planes | 69632 | 2^25.4 | 60.3 (58.8) | 248.9 (233.1) | 557.6 | 14.2 s, 285 MB |
| down | ternary (lq 12) | 5120 | 2^24.1 | 14.6 (13.9) | 60.0 (46.5) | 129.9 | 3.2 s, 21 MB |
| down | rotated int8 | 5120 | 2^26.0 | 24.5 (23.1) | 63.8 (50.8) | 134.8 | 4.2 s, 21 MB |
| down | rotated 16-bit, 2 planes | 10240 | 2^27.1 | 28.0 (26.9) | 120.2 (104.1) | 219.7 | 7.2 s, 42 MB |

The rotation figures in that file were taken with each custodian's rows on one thread (3.4 ms for `gate|up` and
12.3 ms for `down` at `T = 16`, three custodians summed), against GEMMs on 16 threads. The bench now rotates each
custodian's rows in parallel (8b0b115); a rerun on a quiet box is queued.

* Rotated `int8` costs what ternary costs: the same `i8` GEMM, hint and corrections, one plane.
* 16-bit as two digit planes roughly doubles the miner's GEMM, the hint `L^T W` and the corrections; the upload
  (`3 * 4 T K` bytes) does not change.
* The online rotation is each custodian's own FWHT of its `Fp61` share.
* In the 3-custodian binary the public-weight product is computed by each custodian on its own `Fp61` share
  (`IntProj::gemm`, a byte-plane `u8 x s8` kernel that does not use the ternary structure of the codes), so `int8`
  entries cost there what ternary entries cost and need no extra plane: `p61` has room for `16`-bit weights. There
  the limit is the activation side: the wrap-free SiLU table needs an `int8` gate input, which is where the rotation
  matters.
* For a block size that is not a power of four (`K = 3584`, block 512), the orthonormal `1 / sqrt(512)` is not a
  shift; it is a public constant folded into the static scale of the next conversion, applied as a fixed-point
  multiplication on the shares.

## What is open

* The conversion of rotated `Fp61` activation shares to `int8` shares modulo `M31` (verified truncation to the
  static scale, plus a clamp for the counted out-of-range elements) and the lift of `lpn_mask`'s `M31` output shares
  back to `Fp61` are not built. Without them `lpn_mask` is a delegated matmul measured on its own, for ternary and
  stock weights alike; the bench does not time them. An out-of-range element without a clamp either breaks the
  `int8` bound (a wrong product, not an abort) or, with a range check, aborts and leaks that it was out of range.
* The rotation is not wired into the 3-custodian binary (`bonsai27b_full_layer0_3proc`) for a stock model: that
  binary loads Bonsai only. Its per-share primitive (`signed_fwht_fp61`) is what the bench times.
* Not quantized in the falsifier: attention scores, softmax, norms, the linear-attention recurrence, embeddings and
  the LM head.
* The exact-multiple case of the bit-dealt truncation (`{-1, 0}` error) is not modeled (probability about `2^-s`
  per element).
