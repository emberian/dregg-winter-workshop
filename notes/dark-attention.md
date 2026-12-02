# Attention and recurrent layers in the dark: max-free softmax, a replicated KV cache, chunked Gated DeltaNet

Lane `dark-attention`. Code: `crates/dark-pouw/src/bin/dark_attention_3proc.rs` (attention decode, harness, suites),
`dark_attention_3proc/rep.rs` (replicated copies, local products, the Freivalds check), `dark_attention_3proc/gdn.rs`
(Gated-DeltaNet decode), `crates/dark-pouw/src/bin/attention_falsifiers.rs` (cleartext falsifiers on
Qwen3.5-0.8B-Base). Lean: `lean/Hfhss/MaxFreeSoftmax.lean`.

## 1. Answer first

* **Attention decode on three custodians works, and costs one reshared scalar per key and query head for the
  products.** At `T = 8192` cached keys, one KV head with 4 query heads, head dimension 256, with the row maximum: at
  most 306 MB per custodian, 686 rounds, 37 s on a heavily loaded box (epyc_milan, 2 threads per custodian), output within
  `1.1e-5` of exact softmax. Traffic grows linearly in `T` at about 9.3 KB per key and query head; the exp spline and
  the ReLU spline of the row maximum are 98% of it. Rounds grow with `log2 T` (502 at `T = 64`).
* **Gated DeltaNet decode on three custodians works, with traffic independent of context.** Chunked: the state is
  touched once per `C` tokens. At Qwen3.5's shape (16 heads, `d_k = d_v = 128`) it costs about 30 MB per token per layer
  amortized at `C = 64` (19-21 MB per in-chunk token, 0.6-0.8 GB per chunk end), 82 rounds per token, outputs within
  `4e-5` of the `f64` recurrence. Verified truncations (1.3-2.5 KB per element) are nearly all of it; the Freivalds
  checks are under 1%.
* **The max-free softmax (one public shift per layer) is falsified for Qwen3.5-0.8B.** With exact softmax at 8k
  (two Gutenberg windows, ten needle trials) the model has perplexity 17.88 and retrieves 10/10 needles, and its
  per-row score maxima spread over about 34 logits (per-layer medians 10-13, extremes -8 to 26) against provable
  bounds of 55-94. No single shift keeps every row's weights both unsaturated and above the `2^-28` weight resolution.
  The decode now takes each row's maximum by a tree of verified ReLU splines (one spline per score), which makes the
  row sum at least `exp(-margin)` (0.15 at 8k) by construction and needs no shift calibration.
* **Proved** (Lean, no Mathlib): the integer score bound that keeps the exp table's input inside its domain, for the
  fixed-point integers the protocol computes (`score_in_table`); the gate-input bound for the Gated-DeltaNet decay and
  gate splines (`projection_in_table`); and that the chunked Gated-DeltaNet formulas are the recurrence over any
  commutative ring (`state_unrolled`, `u_unrolled`).

## 2. Constructions and security model

All protocols: three custodian processes, at most one corrupt, actively malicious, security with abort; the model
of `bonsai27b_full_layer0_3proc/mpc.rs` (authenticated additive `Fp61` shares, MAC-checked openings at flushes,
verified truncations and splines, sacrificed Beaver products, commit-reveal coins). The client owns the token's
inputs and the cached rows and sees only the opened output and its MAC.

### 2.1 Replicated copies and their check (`rep.rs`)

Each secret a product needs is held twice per custodian `p`: the authenticated additive share, and a 2-of-3
replicated copy `(X'_p, X'_{p+1})`, where `X'_p` is `p`'s share re-randomized by a zero sharing from pair seeds and
sent once to `p - 1`. A product of two replicated operands is local (each custodian's three cross terms cover the
nine `x'_i y'_j` once), plus a second zero sharing, then one `auth3` of the outputs.

A corrupt custodian can forward a wrong copy or authenticate a wrong local product. Every product is checked, before
any gate opens a value computed from it, by a Freivalds test `s^T Z r = (s^T X)(Y r)` (committed coin, one Beaver
inner product, one zero test) **against the authenticated operands**. The replicated MAC that `rss.rs` uses for
owner-dealt weights would not be sound here: these copies are made by the custodians, and an honest receiver's copy
of a forged share, with MAC terms that follow it, would pass.

Who learns what: every message a custodian receives is a zero-shared re-randomized share (uniform given its view),
an `auth3` opening (uniform), a coin, or a masked opening inside a gate.

### 2.2 Attention decode (`dark_attention_3proc.rs`)

Per KV head (`G` query heads, `T` cached keys, head dimension `D`):

1. RoPE is a public rotation: a local linear map on shares, applied before a key is appended (cos and sin at `2^11`,
   no truncation; the scale is carried into the score).
2. Cache rows: authenticated additive plus replicated, appended once per token (`D` elements per row).
3. Scores `z = q K^T`: `q` replicated (`G D`), local cross terms, one `auth3` of `G T`: one scalar per key and query
   head. Freivalds check 1.
4. Row maximum (default): a tree of verified ReLU splines, `max(a, b) = b + relu(a - b)`, the ReLU read at `Q46` and
   lifted to the scores' scale by a public factor (no truncation). The ReLU table has 4,096 one-tick linear buckets
   over every possible score difference; linear pieces reproduce ReLU on each side of its knot, and the spline's
   other window case reads one tick away, so each level underestimates by at most one tick and never overestimates.
   `c_row = m + (levels + 1) ticks` is at least the row's maximum.
   Exponent: `x = z / 16 - c_row`, `w = exp(x)` from a 2,048-bucket quadratic spline on `[-(2B + margin), 0]`, `B`
   the proved score bound (section 3); no kink, no saturation.
   (`--shift C`: the max-free public-shift mode, `w = exp(min(z / 16 - c, 0))` on `[-(B + c), B - c]`; falsified for
   Qwen3.5, section 4.)
5. Normalizer: the row sum is local and at least `exp(-margin)` by construction (the maximum's term); `1/S` (one
   per query head, a scalar; the idea notes' "one scalar DPF" is this gate's role) from the
   verified Newton rsqrt of `dark_custodiand/ops.rs`, squared, under the public floor `S >= 2^-m` that
   `Shape::validate` checks against `exp(-margin)` (`m = 3` at 8k keys, the rsqrt's 18 fraction bits).
6. Values `o' = w V`: `w` replicated (`G T`: the exp weights come out of the spline as a 2-of-2 sharing, and the
   product with the replicated `V` needs cross terms neither pair member holds), local, one `auth3` of `G D`.
   Freivalds check 2.
7. `o = o' / S`, verified truncations, a flush, then the opening with its MAC.

### 2.3 Gated-DeltaNet decode (`gdn.rs`)

The recurrence `S <- alpha S`, `u = S^T k`, `delta = beta (v - u)`, `S += k delta^T`, `o = S^T q` with everything
secret, including the data-dependent `alpha = exp(-A softplus(a))` and `beta = sigmoid(b)`. A secret scalar times the
`d_k x d_v` state costs `O(d_k d_v)` traffic, so the decode is chunked. Inside a chunk from `S_0`, the decay vector
`E_j = alpha_j [E_{j-1}, 1]` is a running product of values in `(0, 1]` (no exponential of log-decay differences,
whose range is unbounded), and

* `u_j = E_j[0] S_0^T k_j + sum_{r<j} E_j[r] (k_r . k_j) delta_r`,
* `o_j = E_j[0] S_0^T q_j + sum_{r<=j} E_j[r] (k_r . q_j) delta_r`,
* at the chunk end `S_C = E_C[0] S_0 + K_c^T diag(w) Delta_c` (one truncation of the new state).

Why not the per-token rank-1 form `u = S k`, `S' = alpha S + beta (v - alpha u) k^T` that the idea notes cost at
`O(d_k + d_v)` per token: with a secret `alpha`, `alpha S` is a secret scalar times a secret matrix, and the outer
product `(v - alpha u) k^T` of two secret vectors comes out of the local cross terms as an additive sharing of all
`d_k d_v` entries; returning either to a form the next token can multiply against costs `d_k d_v` elements per token.
Chunking pays that once per `C` tokens.

Per token: `O(d_k + d_v + j)` elements; per chunk end: `O(d_k d_v)`. Every replicated product is Freivalds-checked;
`alpha`, `beta` are verified splines (one table per head for `alpha`, 4,096 buckets on `[-128, 128)`, which holds the
proved gate-input bound: `|a + dt| <= 106`, `|b| <= 65` for Qwen3.5-0.8B's weights, `projection_in_table`); the
coefficient products are verified Beaver products.

## 3. Proved (`lean/Hfhss/MaxFreeSoftmax.lean`)

* `cauchy_schwarz` over `Int`; `rope_sqn_le`: the fixed-point RoPE (integer `c_i, s_i` per pair, the other
  coordinates times `2^FR`) grows the squared norm by at most `rho` when every `c_i^2 + s_i^2 <= rho` and
  `(2^FR)^2 <= rho`;
* `score_sq_le`, `score_in_table`: rows with squared norms at most `nq`, `nk` give integer scores with
  `z^2 <= rho^2 nq nk`, so for `T^2 >= rho^2 nq nk` the table input `z - C` is in `[-T - C, T - C]`.
* Negative instances: a key past its norm bound gives a score past `T`; a coefficient pair with `c^2 + s^2 > rho`
  breaks the RoPE growth bound.

The protocol computes its table domain and `val_bits` from exactly this `T = rho ceil(sqrt(nq nk))`, with `rho` over
the same integer `cos_sin` coefficients of every position up to `t`. The client checks the norm bounds on every row.
**Which link this closes:** the exp table's no-wrap precondition, from norm bounds on the fixed-point `q`, `k`.
**Not proved:** the norm bounds themselves (the RMSNorm gate's output guarantee times the public gains).

* `projection_in_table`: a gate input `sum w_i x_i` with `|x|^2 <= Nx` lies in `[-T, T]` for `T^2 >= |w|^2 Nx`. For
  Qwen3.5-0.8B's projection rows and `|x| <= sqrt(D) max|1 + g|` after each RMSNorm this gives `|a + dt| <= 106` and
  `|b| <= 65` (observed on 8k tokens: 20.5 and 27.4), so the GDN gate tables cover `[-128, 128)`.

`lean/Hfhss/GdnChunk.lean`, over any `Lean.Grind.CommRing`:

* `state_unrolled`: the recurrence `S_t = alpha_t S_{t-1} + k_t delta_t^T` equals
  `E_t[0] S_0 + sum_{r<t} E_t[r+1] k_{r+1} delta_{r+1}^T` for every `t`, with `E_t[r] = alpha_{r+1} ... alpha_t`;
* `u_unrolled`: the recurrence's `u_t = (alpha_t S_{t-1})^T k_t` equals the decode's in-chunk formula.

The deltas are arbitrary, so the identities hold for the `delta_t = beta_t (v_t - u_t)` the decode computes.
**Not covered:** the decode's fixed-point rounding (measured, section 5).

## 4. Measured: the max-free softmax on Qwen3.5-0.8B at 8k (`attention_falsifiers`)

Qwen3.5-0.8B-Base, `f32` cleartext, all 24 layers, its six full-attention layers replaced. 8,192-token windows of
two Project Gutenberg books (Pride and Prejudice, Moby-Dick) for perplexity; ten needle trials (two 7-digit numbers at
depths 0.1-0.9 of 8,192 tokens of Frankenstein, teacher-forced: every answer token must be the argmax);
calibration on Alice in Wonderland. The fast path matches the `qwen35_clear` reference (45 tokens: top-1 45/45,
logits within `7e-5`).

**Exact softmax:** perplexity 17.88 (second half of each window 17.36), needles 10/10 (answer log-probability
-0.26 to -0.57).

**The logit bound and where the row maxima sit** (per full-attention layer; the bound is the tight per-block one, the
protocol's proved bound is up to 20% larger):

| layer | bound `B` | scores observed | row max: min / median / max |
|---:|---:|---|---|
| 3 | 93.8 | [-15.5, 21.3] | 3.7 / 10.2 / 21.3 |
| 7 | 55.5 | [-15.0, 21.7] | -3.2 / 12.7 / 21.7 |
| 11 | 76.0 | [-22.5, 24.2] | -8.5 / 12.7 / 24.2 |
| 15 | 83.0 | [-13.8, 26.3] | -5.2 / 12.3 / 26.3 |
| 19 | 65.2 | [-12.7, 22.9] | 2.0 / 12.5 / 22.9 |
| 23 | 72.8 | [-10.6, 25.9] | 5.1 / 13.1 / 25.9 |

Every score is within its bound (no violations). The calibration text's largest row maximum per layer is 20.4,
21.1, 22.9, 28.5, 23.3, 25.8.

What that does to one public shift `c` per layer: with `c` at the bound, every weight of every row is below
`e^-30`, under the `2^-28` weight scale: all rows are zero. With `c` at the calibrated maximum (20-28), the median row's
largest weight is about `e^-12`, its row sum about `2^-17`, far under the rsqrt's floor (`2^-3` at 8k keys), and its
weights keep about 11 bits; the lowest rows (maximum near -8) lose everything. A shift low enough for the median row
saturates the top ones, and saturation puts a kink into the exp table that the spline's window cases read up to a
bucket away. The public-shift modes' perplexity and needle numbers from the same run: (pending, run in progress).

**Row maximum** (the construction now default, emulated at its worst-case underestimate): (pending, run in progress).

## 5. Measured: decode cost

epyc_milan (EPYC-Milan, `-C target-cpu=native`), three custodian processes over Unix sockets, 2 threads each. The box was
heavily loaded by other lanes during these runs (load average 66-94 on 32 cores), so milliseconds are upper bounds;
bytes and rounds are exact. Bytes are the largest custodian's online sends (with 8-byte frame headers); add rounds x
RTT for a network.

**Attention decode, row-maximum mode** (the default; `validation/results/dark_attention_3proc_epyc_milan.json`; one KV head,
4 query heads, `D = 256`, synthetic rows):

| `T` | online bytes | rounds | ms (loaded) | max abs error vs exact softmax |
|---:|---:|---:|---:|---:|
| 64 | 7.0 MB | 502 | 1,808 | 3.9e-5 |
| 256 | 14.1 MB | 557 | 3,519 | 2.6e-5 |
| 1,024 | 42.4 MB | 617 | 7,257 | 1.7e-5 |
| 4,096 | 155.5 MB | 677 | 19,170 | 1.3e-5 |
| 8,192 | 306.2 MB | 686 | 37,005 | 1.1e-5 |

At `T = 8192`, by stage: exp spline 183.0 MB, ReLU tree 117.7 MB (the row maximum: one spline per score, about 3.6 KB
each), scores 0.27 MB and values 0.27 MB (one 8-byte scalar per key and query head, as designed), Freivalds checks
0.27 MB, normalizer 0.60 MB, output truncations 4.1 MB. The two spline gates are 98% of the traffic; a fused
truncate-and-LUT gate (`notes/explore-dark-inference.md`, the wrap-free LUT work of `explore-dark`) is where the next
factor is. Rounds grow with `log2 T` (the tree's levels).

The public-shift mode on the same shapes (`validation/results/dark_attention_3proc_publicshift_epyc_milan.json`, shift 16 on
synthetic rows built with a sink key so that no row saturates): 6.0, 10.4, 27.7, 96.6, 188.5 MB and 431-559 rounds
at `T` = 64 ... 8,192, within `9e-6` to `4e-5` of the reference. It is cheaper by the ReLU tree, and does not work on
Qwen3.5's scores (section 4).

**Gated-DeltaNet decode** (`validation/results/dark_gdn_3proc_epyc_milan.json`; 16 heads, `d_k = d_v = 128`, Qwen3.5-0.8B's
linear-attention shape; synthetic inputs in the magnitudes measured on the real model, section 4):

| chunk `C` | in-chunk token | chunk end | amortized per token | rounds per token | ms per token (loaded) | max abs error |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 18.7 MB | 597 MB | 43.6 MB | 82 | 2,836 | 3.9e-5 |
| 32 | 19.6 MB | 663 MB | 33.4 MB | 82 | 2,270 | 3.8e-5 |
| 64 | 21.3 MB | 796 MB | 29.6 MB | 82 | 2,007 | 4.2e-5 |

The cost does not depend on the context length: the state is `d_k x d_v` whatever came before. Verified truncations
(1.3-2.5 KB per element) are nearly all of it; the Freivalds checks are under 1% (3.3 MB of 446 MB at `C = 16`). The
chunk end truncates every state entry once (after the merge in 01b3c36; it was twice), which is why it dominates
small chunks; the in-chunk cost grows with the position `j` in the chunk. For comparison with the existing dark path's
attention-free layer (`validation/results/bonsai27b_3proc_epyc_milan_dealer_native.json`, Bonsai 27B layer 0, a 48-token
prefill from a zero state): its Gated-DeltaNet core stages (`gdn_forward_sub`, `gdn_gram`, `gdn_mix`, `decay_exp`,
`gates_beta_g`) move about 3.4 MB online per token for 48 value heads, and the whole layer about 24 MB. That prefill
neither starts from nor produces a state, so it is not the same operation; per head it is about 70 KB per token
against the decode's 1.9 MB per head per token at `C = 64`.

## 6. Tested: deviation suites

Each class is one custodian deviating once; the real checker must abort at the check that targets it, and the
weakened checker must let the same deviation through. Run at full width on epyc_milan (attention: `D = 256`, `T = 64`,
row-maximum mode, at eb1b653, `validation/results/dark_attention_3proc_suite_epyc_milan.json`; GDN: 4 heads, `d = 128`,
`C = 8`, at 8a3e9b6, `validation/results/dark_gdn_3proc_suite_epyc_milan.json`), all classes passing, and at small shapes on
the Mac after every change.

* Attention (`--suite`, 9 classes): forged forwards of the cached keys, cached values, new key, new value, query and
  exp weights; forged local score and value products; and `final_bit_dealer`. Every forward and product class is
  rejected at a Freivalds check stage and accepted with a visibly wrong output once the Freivalds and range checks are
  off. Without the Freivalds check alone, forged key and query forwards are still caught by the exp gate's range check
  (a forged copy meets a uniform share in a cross term, so the score error is uniform).
* GDN (`--layer gdn --suite`, 14 classes): every replicated forward and local product the decode makes (initial state,
  `[k; q]`, `S_0` product, inner products, rows, `u` and `o` coefficients, `u` and `o` sums, `delta`, chunk-end rows and
  product, new state) and `final_bit_dealer`. Every class rejected at a Freivalds check stage and accepted without the
  Freivalds and range checks. The output effect is reported, not required: a forged `S_0^T k` entry reaches `u`
  scaled by the token's cumulative decay.
* `final_bit_dealer`: the dealer of the last truncation deals a non-bit mask bit with consistent MACs. The real
  checker rejects it at the final flush; without that flush (the construction before a2108ab) the client's output MAC
  accepts an output off by the injected amount. Found by the Grok review (P0).

## 7. Open

* **Exp spline cost.** About 5.6 KB per score at `T = 8192`, now plus one ReLU spline per score for the row maximum.
  A fused truncate-and-LUT gate would remove the input and output truncations around each spline.
* **Normalizer floor at long context.** The rsqrt keeps 18 fraction bits only for `log2(2T) + m <= 18`; the
  row-maximum mode needs `m = 3`, which caps a row at 8,192 keys. Longer contexts need a wider-range reciprocal.
* **The norm bounds the proofs assume** (`nq`, `nk`, and the GDN gate inputs' `Nx`) come from the RMSNorm gate's
  output guarantee and the public gains. That link is stated, not proved.
* **GDN cost.** Truncations dominate (1.3-2.5 KB per element); the chunk end truncates all `d_k d_v` state entries. A
  cheaper verified truncation, or a state kept at a growing scale across a few chunks, is the lever.
* **Inputs of both decodes are client-provided** (`q`, `k`, `v` already normalized and rotated-ready, `a`, `b`, the
  GDN's L2-normalized `k`, `q`): the RMSNorm, the L2 normalization and the projections that produce them in a full
  dark forward pass are other gates of `mpc.rs` / `ops.rs`, not wired here.
* **Timing on a quiet box.** Every millisecond above was measured on a box at load 66-134.
