# The CLEN looped core: what its pieces cost on our FHE datapath, and a small trained study

CLEN ("Cryptographic Looped Equilibrium Net") is an outside-model proposal for an FHE-friendly student. It
should be distilled from a looped MoE such as Inkling 2 Mini. Its three pieces:

1. A weight-tied core of a few blocks, looped `K` times, with the input re-injected additively on every pass
   (as in DEQ models).
2. Quadratic expert gates `g_e(z) = <r_e, z>^2` in place of top-k routing. Every expert is evaluated.
3. Token mixing by delay-line (dilated, causal, depthwise) convolutions over channel-major ciphertexts, in
   place of attention.

The proposal claims "total `ct x ct` depth 8, zero bootstrapping, about 385 ms/token" on our RX 6750 XT.

Scripts: `spikes/clen/clen_cost_model.py` (section 2), `spikes/clen/clen_train.py` (section 3). Results:
`validation/results/clen_cost_model.json`, `validation/results/clen_train/`.

## 1. Re-injection does not change degree or depth

A quadratic pass `z_{k+1} = q(z_k) + x_inj` has degree `2^k` in the input after `k` passes. Without the `x_inj`
term it is also `2^k`, and so is any serial stack of `k` quadratic layers. The router block is cubic (a square
gate times a linear expert), so `k` router applications give `3^k`. Re-injection keeps the lower-degree terms
present, much as a residual connection does. It changes neither the degree nor the multiplicative depth; in our
scheme it costs one ciphertext addition per pass.

What looping does buy under FHE is weight reuse. Four passes over one core keep a quarter of the distinct
weights, which means a quarter of the plaintext encodings (public weights) or encrypted weights (secret weights)
resident on the device. The work per token is the same as an unlooped stack of the same number of block
applications.

## 2. Cost on the measured C127 datapath

### 2.1 What the encoding gives cheaply and what it does not

Our datapath (`notes/c127-ctct-private-lora.md`, `notes/gpu-fhe-rx6750xt.md`) encodes a `T x K` activation as
`K` R-ciphertexts. Each one holds a channel, with the `T <= n = 512` tokens on the `X`-coefficient axis. Its
`ct x ct` product is a contraction over channels, `sum_k f_k(X) g_k(Z)`, followed by relinearization. For
CLEN's pieces:

- **Delay-line convolution: cheap, as claimed.**
  - A shift by `s` tokens is multiplication by the monomial `X^s`. In the NTT domain that is a pointwise
    multiply by a public vector, with no key switch and no noise growth.
  - There is no wrap while `T + s <= n`. At `n = 512` a 256-token batch can carry shifts of up to 256, not the
    proposal's 1,024-token window. That needs either a larger ring or half-occupied ciphertexts.
  - Public taps cost one pass over a ciphertext per tap: about 1.4 µs for two components and two RNS limbs,
    read and written at 432 GB/s. The script bills it per channel, which is 18 times generous. At `d = 1024` with
    16 taps that is 45 ms per block for both plaintext primes, under 0.5% of a block in every row below.
  - **The cheap case is taps shared by a ciphertext's 18 channels.** An operand ciphertext holds 18 channels,
    one per `W`-slot (`encode_x` in `c127_ctct_lora.rs`).
    - A tap shared by all 18 is the small-norm multiplier `w X^s`, and it grows the noise by `|w|`.
    - Per-channel (depthwise) taps, as in CLEN and in `clen_train.py`, need a slot-encoded multiplier.
      `TMod::encode` gives it coefficients up to `t / 2 ~ 2^20`, so it grows the noise by about `N t / 2 ~ 2^33`.
      The measured output noise has about 27 bits of margin (`2^79.9` against `Q / 2 = 2^107`). Depthwise taps
      therefore need a fresh encryption after the convolution, or a larger modulus.
    - The training study uses depthwise taps. A grouped variant with taps shared by 18 channels was not
      trained.
- **Elementwise products: not native.**
  - CLEN's bilinear gate `(z W_1) * (z W_2)`, its router square `<r_e, z>^2` and its gate-times-expert product
    are all elementwise over (token, channel).
  - The product of two channel ciphertexts is a polynomial product, which convolves the tokens; it does not
    multiply them pointwise.
  - An elementwise product needs both operands moved to slot (CRT) packing and the result moved back.
    CoeffToSlot / SlotToCoeff is a linear map on the token axis of `O(sqrt n)` key switches per R-ciphertext
    (Gentry-Lee section 1.1; cited in `notes/tpu-mxu-matrix-fhe-datapath.md`).
  - None of it is implemented. It also needs new plaintext primes: the current `t = 2,096,009` and `2,091,437`
    are `1 mod 127`, which splits the 18 `W`-slots, but not `1 mod 2n = 1024`. They give no token slots.
  - **Two cheaper-looking routes do not work at this packing.**
    - *The `R2` diagonal.* For one channel, `f(X) g(Z)` holds `a_i b_j` at `X^i Z^j`, so the Hadamard product is
      its diagonal. But the diagonal is coefficient `j` of `Z`-column `j`, and no ring operation selects one
      coefficient per column. Sample extraction plus repacking, or a trace per column (`log2 n` key switches for
      each of `n` columns), costs far more than one conversion.
    - *The stride encoding of 2026/485* (`notes/high-speed-hss-ahmac-and-hybrid-fhe.md` section 1.3). It puts
      the Hadamard product at `X^(S i)` with one ring product, but needs `S >= T` and `S T <= n / 2`, so at most
      16 tokens per ciphertext at `n = 512`.
- **Magnitude: the scheme is exact BGV with no plaintext rescale.** Its two CRT primes give a plaintext range of
  `t_0 t_1 / 2 = 2^40.98`. One public INT8 matmul over `K = 1024` adds 17 bits, and a bilinear product adds the
  two factors' bits. The noise budget allows two `ct x ct` products per encryption. Whenever a value would
  outgrow either limit, the client must refresh it: download, decrypt, rescale to INT8, re-encrypt, upload.
  `clen_cost_model.py` tracks bits through every operation of a block and places the refreshes. It finds four to
  five per block, not one per two products.

### 2.2 The numbers

`clen_cost_model.py` covers a core of 2 blocks looped 4 times (8 block applications), each block as in the
training study, per 512-token batch, with `h = 2d`, 32 experts and router width `1.5 h`.

A tensor is converted once and stays in slots while it is used:

- **Router:** `zR` and `zU` go in, `g = (zR)^2` and `g * zU` are formed in slots, and the product comes out.
  That is `E + 2 h_r` conversions.
- **Dense bilinear mixer:** `zW_1` and `zW_2` go in and the product comes out, `3h` conversions.

With `h_r = 1.5 h` the two mixers convert almost the same number of ciphertexts. Every measured primitive is
for one plaintext prime, and exact CRT runs both, so every device and bus figure is doubled.

| `d` | Weights | Mixer | Compute (8 applications) | Conversions' share | Refreshes | Refresh transfer | Total per 512 tokens | Per token, 512-token prefill |
|---:|---|---|---:|---:|---:|---:|---:|---:|
| 1024 | public | router | 136 s | 97% | 35 | 13 s | 149 s | 290 ms |
| 1024 | public | dense bilinear | 134 s | 98% | 31 | 14 s | 148 s | 289 ms |
| 2048 | public | router | 272 s | 96% | 35 | 26 s | 298 s | 583 ms |
| 2048 | public | dense bilinear | 269 s | 97% | 35 | 31 s | 301 s | 587 ms |

- **Secret weights.** Every weight product is then a `ct x ct` product. Magnitude still forces most of the
  refreshes, but the noise budget adds four to the router (39 instead of 35). Conversions are 92-93% of
  compute, and the totals rise by 4-9%.
- **Decoding.** One token at a time does not amortise the 512-token ring, so a decoded token costs the whole
  per-512-token total: 148-301 s with public weights, 154-324 s with secret weights.
- **Refreshes are round trips.** Thirty-one to thirty-nine per pass means as many network round trips and
  client decrypt/encrypt steps, neither of which is counted.

Inputs and assumptions (`MEASURED` and `ASSUMED` in the script and the JSON):

- **Measured:** relinearization of one R2 ciphertext, 28.3 ms. Full tensor GEMM at `K = 5120`, 38.8 ms. One R2
  key inner product, 2.67 ms. One download, 57.7 ms. One 4-component upload, 36.6 ms.
- **Assumed:**
  - One conversion costs 1.33 ms per R-ciphertext per plaintext prime: hoisted BSGS, with about `sqrt n` whole
    key switches priced at `1/n` of an R2 relinearization.
  - That key-switch price has two reviewers' objections pulling opposite ways. A relinearization switches two
    secrets with one shared `ModDown`, so it may be high. An R-sized switch pays fixed `ModUp` / `ModDown` work,
    so it may be low. Read it as within about 2x either way.
  - A `ct x pt` tensor costs half a `ct x ct` tensor and needs no relinearization. It is not built in the RLWE
    datapath.
  - Activations start, and return from a refresh, as INT8 (7 bits of magnitude). Fixed-point residual gates
    take 8 bits.
  - Client-side work and network latency are not counted.

What the table says, and what it does not:

- **The proposal's accounting is wrong, and its 385 ms/token holds only as a prefill average.**
  - Its arithmetic, `8 x 30 ms + 16 x 9 ms` (the proposal's own figures: 30 ms is roughly our measured
    relinearization; the 9 ms `ct x pt` GEMM is not a primitive we have measured), uses per-batch times. Read
    per 512-token batch it is 0.75 ms/token, and the corrected model is 390-840x that.
  - Read per token, the corrected model gives 290-630 ms over a 512-token prefill at `d = 1024-2048`.
  - Single-stream decoding gives 148-324 s per token.
  - The sources of the gap:
    - the router's gate times the expert output is a second sequential product;
    - elementwise products need packing conversions (92-98% of compute) and new plaintext primes;
    - exact BGV needs a refresh four to five times per block;
    - both plaintext primes run.
- **The conversions are what to attack.** Under these estimates, any FHE-native student for this encoding
  should avoid elementwise products, or batch them into far fewer conversions. A block whose only
  activation-by-activation product is the contraction the datapath already has does that. The candidate is
  non-causal bilinear attention, `(Q K^T) V`: `Q K^T` is exactly `sum_k q_k(X) k_k(Z)`. Its layout transposes and
  its causal mask are not costed here.
- **The router costs about the same time as the dense mixer, plus twice the product depth** (16 against 8;
  35 refreshes against 31 at `d = 1024`). Evaluating every expert removes any sparsity saving, so the router has to win on
  quality to be worth keeping. Section 3 tests that.
- **These are estimates on measured primitives, not measurements of CLEN.**

## 3. Small trained study: looped core vs. unlooped baselines

### 3.1 Design, written before the runs

Revised once before any result: Devin's review of the first version found that weight decay was pulling the
residual gates toward zero, that injection was confounded with looping, and that the loop count, the seed count
and the held-out read were too thin. The changes are listed under each heading.

**What it tests.** Byte-level language models trained from scratch on wikitext-103 (vocab 256, context 256,
`d = 128`, `h = 256`, batch 16). They use the FHE-shaped block of `clen_train.py`:

- no normalisation, no softmax, no SiLU;
- delay-line token mixing (dilations 1, 4, 16, 64; kernel 4);
- a bilinear or quadratic-router channel mixer (8 experts);
- learned public residual scalars;
- a zero-initialised head, so every arm starts at exactly 8 bits per byte.

| Arm | Distinct blocks | Passes | Block applications | Injection | Mixer | FHE depth | Parameters |
|---|---:|---:|---:|---|---|---:|---:|
| `clen` | 2 | 4 | 8 | yes | router | 16 | 317k |
| `loop_noinj` | 2 | 4 | 8 | no | router | 16 | 301k |
| `loop_dense` | 2 | 4 | 8 | yes | dense bilinear | 8 | 315k |
| `loop4x2` | 4 | 2 | 8 | yes | router | 16 | 553k |
| `loop1x8` | 1 | 8 | 8 | yes | router | 16 | 200k |
| `flat8` (matched compute) | 8 | 1 | 8 | - | router | 16 | 1,008k |
| `flat2` (matched parameters) | 2 | 1 | 2 | - | router | 4 | 301k |
| `flat8_dense` | 8 | 1 | 8 | - | dense bilinear | 8 | 999k |
| `flat8_norm` (locator) | 8 | 1 | 8 | - | router, RMSNorm before each mixer | - | 1,010k |
| `ref` (locator) | 8 | 1 | 8 | - | RMSNorm, softmax attention, SwiGLU, block parameters matched to `flat8` | - | 1,010k |

The parameter counts include the 65k of embedding and head.

**How it differs from the proposal.**

- The proposal distils a looped MoE on 1B tokens of trajectories and scores SWE-bench. The teacher it names
  exists with open weights (model cards read 2026-11-30):
  - Inkling 2 Mini: 26.4B total and 3.4B active parameters, 24 layers whose middle 12 run three times with
    shared weights, 8 of 128 experts per token, hybrid local and global attention;
  - `thinkingmachines/TML-d24-varloop-research`: the same shape, trained with one to five passes. Here the models are trained from scratch at 0.2-1M parameters on 12M
  bytes, and scored by bits per byte.
- This study can say whether, at this scale, the looped FHE-shaped core keeps up with its unlooped twin, and
  whether the router and the injection pay. It cannot say whether distillation from a strong looped teacher
  preserves capability.

**The strongest variant.**

- **Learning rate.** Each arm gets its own, picked from a five-point sweep (3e-4 to 3e-2, 300 steps, validation
  split). If the best is at the edge of the grid, the grid is extended.
- **Weight decay** applies to matrices only, never to the residual gates, the injection gate or the norms.
- **Injection** gets a learned gate and a learned projection.
- **Router and dense mixer** have the same matmul parameters and FLOPs, except the router's `d E` gate
  projection (1k parameters).
- **Normalisation.** `flat8_norm` puts back an RMSNorm before each mixer. If it is far better than `flat8`, the
  norm-free block is being trained badly, and the poly arms' gaps say more about optimisation than about
  architecture.

**Budget and seeds.**

- **Main runs:** 3,000 steps (12.3M bytes). Four seeds for `clen`, `loop_noinj`, `loop_dense`, `flat8` and
  `flat2`; two for the rest.
- **Long runs:** `clen`, `loop_noinj` and `flat8` at 12,000 steps (49M bytes), one seed each. They check whether
  the ordering holds with four times the data.

**The read.**

- One pass over every test-split window (5,029 windows of 256 bytes; the second half of each scored), once,
  after training.
- Each arm's figure is its seed mean.
- Each comparison reports:
  - the difference of seed means;
  - the spread between seeds;
  - a paired bootstrap over test windows (window-wise seed means, 2,000 resamples).
- A difference is called only if the bootstrap 95% interval excludes zero **and** the difference exceeds the
  larger arm's seed range.

**Added after the learning-rate confirmation (1,000 steps, validation), before any main result.** The
dense mixer was ahead of the router by about 0.3 bpb in both the looped and the unlooped family. If that holds,
the student to build is dense, and the looping question has to be answered there too. Two dense arms were
added, four seeds each:

- `flat2_dense`: the matched-parameter baseline for the dense family;
- `loop_dense_noinj`: the dense loop without injection.

With them come the dense versions of the looping and injection comparisons. The `ref` locator also got RoPE at
this point: it had no positional encoding at all. Its learning rate is re-checked with RoPE.

**What would refute each claim.** Claims stay at this scale and these settings.

- *Looping keeps most of the matched-compute quality.* Refuted if `loop_noinj` recovers less than half of the
  `flat2 -> flat8` gap: `(flat2 - loop_noinj) / (flat2 - flat8) < 0.5` in test bits per byte. `loop_noinj` and
  `flat8` both lack injection, so this isolates looping. The same ratio is reported for `clen`.
- *Injection helps the loop.* Refuted if `clen` is not better than `loop_noinj`.
- *The quadratic router is worth its extra depth.* Refuted if `clen` is not better than `loop_dense`. Section 2
  gives the router twice the depth at the same time, so a tie means drop it.
- *How much weight sharing costs.* The `loop1x8 -> clen -> loop4x2 -> flat8` ladder at 8 block applications is
  reported as a curve, with no pass or fail.
- *The FHE-shaped block is within reach of a conventional transformer.* The `flat8 -> flat8_norm -> ref` gaps
  are reported, with no pass or fail.

### 3.2 Results

TODO: filled from the runs.

## 4. Not done

- Distillation from a looped teacher. Section 3 trains from scratch.
- CoeffToSlot / SlotToCoeff, slot-wise products and a modulus chain with rescale in the C127 datapath. Section 2
  prices them from measured primitives; none is built.
- The contraction-native block (non-causal bilinear attention) suggested by section 2.
