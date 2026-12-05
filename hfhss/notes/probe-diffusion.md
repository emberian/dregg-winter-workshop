# Probe: dark inference for flow-matching image transformers

Lane `probe-diffusion`. Source idea: the outside model's section 4 ("Beyond autoregressive LLMs"): (a) at
`T = 1,024-4,096` image tokens the dark path's per-token cost falls, because matrix units fill and the round count is
fixed by steps x depth; (b) ODE step-delta quantization: feed nonlinearities `h_s - h_(s-1)`, which is small, to
shrink the LUT domain 8-16x, or reuse the cached tangent `SiLU'(g_(s-1)) * dg` on 2 of every 3 steps ("0 DPF bytes
on cached steps"). Claimed result: "3x fewer nonlinear rounds/bytes".

Subject: **FLUX.2 [klein] 4B** (Black Forest Labs, January 2026, Apache-2.0), a current rectified-flow transformer:
5 double-stream and 20 single-stream blocks, `d = 3072`, 24 heads of 128, SwiGLU inner 9216, 512 padded text
tokens, `(side / 16)^2` image tokens. It ships as a base model (50 Euler steps, classifier-free guidance, two
forwards per step) and as a step-distilled model (4 steps, one forward), which makes it the right subject for both
step reuse and its strongest alternative.

## 1. Study design (written before the runs)

### (a) Large-T batching

* **What it tests.** How the dark path's cost per token changes with `T` for this architecture, priced with our
  own measured per-element costs (`spikes/flow_dark_cost_model.py`).
* **How it differs from the idea.** The idea measures one thing, the LPN miner's GEMM, which does amortize (8.8 to
  1.65 ms/token from `T = 1` to `48`). A full forward also has the 3PC nonlinear gates, whose count per token is
  `F + H T` per block for softmax attention, and the wire bytes, which are per row.
* **Strongest variant.** Rounds amortize (they are fixed per forward), and the LPN miner reaches GEMM efficiency.
  Linear attention (no per-score exponent) would remove the `H T` term; FLUX.2 does not have it.
* **What would refute "per-token cost falls with T"**: a per-token cost component that is non-decreasing in `T`
  and dominant at the `T` of interest.

### (b) ODE step reuse

* **What it tests.** On FLUX.2 [klein] base 4B, 16 prompts, one seed each, 512x512, `bf16` on the RX 6750 XT:
  whether reusing nonlinearity work across Euler steps on a public static schedule (full step when `step % K == 0`)
  keeps the image close to the float model at all steps, and how many dark gates it saves
  (`spikes/flow_step_reuse.py`, `spikes/flow_step_reuse_metrics.py`).
* **How it differs from the idea.**
  * The literal "pass `dh` into the nonlinearity" computes `f(dh)`, which is not `f(h)`. `f(h_(s-1) + dh)` from a
    table needs both `h_(s-1)` and `dh` as index, so a delta table is not narrower. Instead of building that, the
    run measures the quantity the claim rests on: `max|h| / max|dh|` at every SiLU and attention site, lags 1 and 2.
  * The tangent reuse is built as proposed (`silu_tangent_k3`), and the same for the softmax exponent
    (`exp_tangent_k3`), because at 512x512 the exponents are 80% of the gates (section 2) and a SiLU-only scheme
    could save at most 2/3 of 20%.
* **Strongest variants**, all with public static schedules (a data-dependent "skip when the change is small" rule
  would need a secure comparison and leaks the schedule):
  * *stale bucket* (`*_stale_k3`): reuse the spline gate's bucket selection from the last full step and evaluate
    that bucket's quadratic at the new input. Exact while the input stays in its bucket. Dark cost: two products, no
    DPF key, no index truncation.
  * *block reuse / forecast* (`block_reuse_k3`, `block_forecast_k3`, `block_forecast_k2`): replace each block's
    residual contribution on non-full steps by the last full step's (order 0) or by its first-order extrapolation in
    the public timestep (order 1). Dark cost: zero gates and zero rounds, a public linear map of shares.
* **Baselines.**
  * `ref`: base model, 50 steps, exact. Every LPIPS/PSNR is against it.
  * `spline_floor`: all steps, every SiLU and exponent through a fresh-bucket quadratic spline (256 and 2048
    buckets, domain calibrated on the first 4 prompts' reference runs). The approximation floor of the dark gates.
  * Equal budget: `steps_17` (= 50 / 3 full steps, the budget of a `K = 3` scheme) and `steps_25`. Equal in spline
    gates; only the `block_*` variants are equal in total, because the tangent and stale variants also pay one or two
    secret products per element on every reused step (counted in `runs.jsonl`).
  * `distilled_4`: FLUX.2 [klein] 4B, 4 steps, 4 forwards (vs 100 for the base model).
* **What would refute it.** Reuse is worth building only if, at equal gate budget, it is closer to the reference
  than running fewer steps, and if the distilled model at its far lower budget does not already match it.
  The metrics are paired LPIPS and PSNR against the reference and CLIP score; FID is out of reach at 16 images.

## 2. Large-T: what the cost model says

`spikes/flow_dark_cost_model.py` counts one forward of FLUX.2 [klein] 4B and prices it with our own measurements:
a SwiGLU element at the `silu_mlp` stage of the 3-custodian layer (17.57 us online, 1304 B for custodian 0), a softmax
score at the marginal cost of the measured max-free attention decode step between `T = 4096` and `8192`
(`validation/results/dark_attention_3proc_epyc_milan.json`: 7.1 KB for custodian 0, 18.4 KB for the heaviest custodian,
1.09 ms online at 2 threads on a loaded box). A score pays the same protocol steps in a prefill as in a decode step.

| side | T (img + 512 txt) | gates / token / block | gates / image token / block | exponent share of custodian-0 bytes | custodian-0 bytes / token / forward | LPN wire / token / forward |
|---:|---:|---:|---:|---:|---:|---:|
| 256 | 768 | 27,648 | 82,944 | 90.6% | 3.6 GB | 7.93 MB |
| 512 | 1,536 | 46,080 | 69,120 | 95.1% | 6.9 GB | 7.93 MB |
| 768 | 2,816 | 76,800 | 93,867 | 97.3% | 12.3 GB | 7.93 MB |
| 1024 | 4,608 | 119,808 | 134,784 | 98.3% | 20.0 GB | 7.93 MB |

Per image, fully dark (3PC), custodian 0: 42 TB at 512x512 with the 4-step distilled model and 1,059 TB with the
base model's 100 forwards; about 1,700 hours for the distilled 512x512 image at the measured (loaded, 2-thread) score
rate. LPN delegation sends 49 GB per distilled 512x512 image.

* **3PC.** Gates per token per block are `9216 + 24 T`. The exponents equal SwiGLU in count at `T = 384` and in
  custodian-0 bytes at `T = 70`. Per sequence token, cost rises with `T` at every `T` here; per image token (the
  512 padded text tokens are a fixed offset) it falls from 256 to about 416 px and rises after, so inside the idea's
  `T = 1,024-4,096` it rises too. Rounds per token do fall (they are fixed per forward), but at `T = 48` the SwiGLU
  stage is already 36 rounds for 835K elements, and probe-spec's `T` sweep of the same layer (`T = 1..16`, one rep
  series, 4 threads) gave 288, 256, 318, 263, 273 us per element: flat from `T = 1`. The `T = 1` penalty the idea
  measured is the skinny GEMM, which the 3PC path does not pay (public weights make projections local).
* **Matched baseline.** One query against `S` keys costs `H S` scores whether it is an autoregressive decode step at
  context `S` or one token of a length-`S` image. Per token, FLUX at `T = 1,536` pays the attention of an AR decode
  step at context 1,536. Image generation is not the regime where dark attention gets cheaper per token; it is the
  regime where every token carries a long context.
* **LPN delegation.** Wire bytes per token are constant in `T` (7.93 MB per forward: `12 K` up, `4 N` down per
  weight row). Custodian offline MACs are 2.63x the miner's at every `T`, higher than Bonsai's 1.6x because `n1 =
  1024` is fixed by security and FLUX's `K = 3072` is small. Time per token falls for both the miner and the
  custodians while their GEMMs are below saturation; on Bonsai's `gate|up` the miner went 20, 58, 92, 108 GMAC/s at
  `T = 1, 4, 16, 48`. Whether it is still falling at image `T` is measured by `flow_lpn_bench` (section 4).
* **Verdict (a), at this scope.** For FLUX.2 [klein] 4B with softmax attention on our 3PC path, per-token dark
  cost does not fall with `T`: it rises, and the exponents are 95% of the bytes at 512x512. The variants that change
  the slope are architectural: linear attention (the SANA family; our Gated-DeltaNet chunk is about 30 MB per token
  per layer and flat in context), a fixed attention window, or a score kernel near the price of a product (64 B
  instead of 7.1 KB per score would move the byte crossover to `T` of about 7,800). A GPU DPF kernel or a fused
  truncate-and-LUT gate lowers the constant, not the slope.

**Roofline gate (the 2026-11-30 rule: kill only if the protocol ideal loses).** The claim is about the sign of the
slope in `T`. Per token per block the cost is `9216 c_gate + 24 T c_score` for any per-score price `c_score`: at the
protocol ideal of the vector spline (`dark_nonlin_v2_vec_spline.json`: 12 B online plus a 32 B one-hot check per
gate, a 292 B key offline) as at the measured 7.1 KB, it rises with `T`. The measured score is about 20x its spline's
ideal bytes (truncations, range and MAC checks, replication); that moves the crossover `T`, not the sign.

The idea's question turned to (b): if most of the cost is the exponents, a step-reuse scheme has to cover them.

## 3. Step reuse: what the run says

Pending.

## 4. Numbers

Pending.

## 5. What would change these verdicts

Pending.
