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
term it is also `2^k`, and so is any serial stack of `k` quadratic layers. Re-injection keeps the lower-degree
terms present, much as a residual connection does. It changes neither the degree nor the multiplicative depth;
in our scheme it costs one ciphertext addition per pass.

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
  - Public taps cost one memory pass per tap and channel, about 0.7 µs. At `d = 1024` with 16 taps that is
    11 ms per 512 tokens, under 0.1% of a block in every row of the table below.
- **Elementwise products: not native.**
  - CLEN's bilinear gate `(z W_1) * (z W_2)`, its router square `<r_e, z>^2` and its gate-times-expert product
    are all elementwise over (token, channel).
  - The product of two channel ciphertexts is a polynomial product, which convolves the tokens; it does not
    multiply them pointwise.
  - An elementwise product needs both operands moved to slot (CRT) packing and the result moved back.
    CoeffToSlot / SlotToCoeff is a linear map on the token axis of `O(sqrt n)` key switches per R-ciphertext
    (Gentry-Lee section 1.1; cited in `notes/tpu-mxu-matrix-fhe-datapath.md`).
  - None of this is implemented.
- **Depth: the scheme is exact BGV with no plaintext rescale.** It carries two `ct x ct` products at INT8,
  `K = 5120`. Every further product needs a client refresh (download, decrypt, rescale, re-encrypt, upload) or a
  scheme with a modulus chain and an approximate rescale, which we do not have.

### 2.2 The numbers

`clen_cost_model.py` covers a core of 2 blocks looped 4 times (8 block applications), each block as in the
training study, per 512-token batch, with `h = 2d`, 32 experts and router width `1.5 h`.

| `d` | Weights | Mixer | One block | Elementwise share | Sequential products | Client refreshes | 8 applications + refreshes |
|---:|---|---|---:|---:|---:|---:|---:|
| 1024 | public | router | 12.6 s | 99.5% | 16 | 7 | 104 s |
| 1024 | public | dense bilinear | 8.4 s | 99.2% | 8 | 3 | 68 s |
| 2048 | public | router | 25.2 s | 99.0% | 16 | 7 | 208 s |
| 2048 | public | dense bilinear | 16.8 s | 98.6% | 8 | 3 | 137 s |

These rows use the hoisted conversion estimate (1.33 ms per R-ciphertext). Unhoisted (2.43 ms) roughly doubles
every row. With secret weights every weight product is a `ct x ct` product as well: depth rises to 40 (router)
and 32 (dense), with 19 and 15 refreshes. The block time barely moves, because the conversions dominate.

Inputs and assumptions:

- **Measured:** relinearization of one R2 ciphertext, 28.3 ms. Full tensor GEMM at `K = 5120`, 38.8 ms. One
  download, 57.7 ms. One R2 key inner product, 2.67 ms.
- **Assumed:**
  - An R-sized key switch costs `1/n` of an R2 relinearization (55 µs).
  - A `ct x pt` tensor costs half a `ct x ct` tensor and needs no relinearization. It is not built in the RLWE
    datapath.
  - Client-side decrypt and encrypt time is not counted.

What the table says, and what it does not:

- **The proposal's 385 ms/token does not survive on this datapath.**
  - It counts one product per sub-block. The router's gate times the expert output is a second sequential
    product, so the depth is 16, not 8.
  - It assumes elementwise products cost one relinearization. Here they need packing conversions, about 99% of
    the time.
- **The conversions are what to attack.** Under these estimates, any FHE-native student for this encoding
  should avoid elementwise products, or batch them into far fewer conversions. A block whose only
  activation-by-activation product is the contraction the datapath already has does that. The candidate is
  non-causal bilinear attention, `(Q K^T) V`: `Q K^T` is exactly `sum_k q_k(X) k_k(Z)`. Its layout transposes and
  its causal mask are not costed here.
- **The router costs 1.5x the dense bilinear mixer** at equal matmul FLOPs: one more elementwise product and
  twice the depth. Evaluating every expert removes any sparsity saving, so the router has to win on quality to
  be worth it. Section 3 tests that.
- **These are estimates on measured primitives, not measurements of CLEN.**

## 3. Small trained study: looped core vs. unlooped baselines

### 3.1 Design, written before the runs

**What it tests.** Byte-level language models trained from scratch on wikitext-103 (vocab 256, context 256,
`d = 192`) with the FHE-shaped block of `clen_train.py`: no normalisation, no softmax, no SiLU; delay-line
token mixing; a bilinear or quadratic-router channel mixer; learned public residual scalars. The arms:

| Arm | Distinct blocks | Passes | Block applications | Injection | Mixer | FHE depth |
|---|---:|---:|---:|---|---|---:|
| `clen` | 2 | 4 | 8 | yes | router | 16 |
| `loop_noinj` | 2 | 4 | 8 | no | router | 16 |
| `loop_dense` | 2 | 4 | 8 | yes | dense bilinear | 8 |
| `flat8` (matched compute) | 8 | 1 | 8 | - | router | 16 |
| `flat8_dense` | 8 | 1 | 8 | - | dense bilinear | 8 |
| `flat2` (matched parameters) | 2 | 1 | 2 | - | router | 4 |
| `ref` (locator, not FHE) | 8 | 1 | 8 | - | RMSNorm, softmax attention, SwiGLU, parameters matched to `flat8` | - |

**How it differs from the proposal.**

- The proposal distils a 3.4B looped MoE (Inkling 2 Mini, whose availability we have not checked) on 1B tokens
  of trajectories and scores SWE-bench. Here the models are trained from scratch at 0.6-2.2M parameters on
  about 8M bytes, and scored by bits per byte.
- This study can say whether, at this scale, the looped FHE-shaped core keeps up with its unlooped twin, and
  whether the router and the injection pay. It cannot say whether distillation from a strong looped teacher
  preserves capability.

**The strongest variant.** Each arm gets its own learning rate, picked by a three-point sweep (1e-3, 3e-3,
1e-2, 300 steps) before the main runs. Injection gets a learned gate and a learned projection. The router has
the same parameters and matmul FLOPs as the dense mixer it is compared with. Everything is trained to the same
number of tokens.

**Seeds.** Two seeds per arm, with a third for `clen`, `flat8` and `flat2`. A difference smaller than the spread
between seeds is reported as no difference.

**What would refute each claim.** Claims stay at this scale and these settings.

- *Looping keeps most of the matched-compute quality.* Refuted if `clen` recovers less than half of the
  `flat2 -> flat8` gap: `(flat2 - clen) / (flat2 - flat8) < 0.5` in validation bits per byte.
- *Injection helps the loop.* Refuted if `clen` is not better than `loop_noinj` beyond the seed spread.
- *The quadratic router is worth its extra depth and conversions.* Refuted if `clen` is not better than
  `loop_dense` beyond the seed spread. Section 2 makes the router 1.5x as expensive, so a tie means drop it.
- *The FHE-shaped block is within reach of a conventional transformer.* This is the `flat8` to `ref` gap,
  reported, not a pass or fail.

### 3.2 Results

TODO: filled from the runs.

## 4. Not done

- Distillation from a looped teacher. Section 3 trains from scratch.
- CoeffToSlot / SlotToCoeff, slot-wise products and a modulus chain with rescale in the C127 datapath. Section 2
  prices them from measured primitives; none is built.
- The contraction-native block (non-causal bilinear attention) suggested by section 2.
