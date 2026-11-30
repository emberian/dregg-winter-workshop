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
  * Equal budget: `steps_17` (= 50 / 3 full steps, the budget of a `K = 3` scheme) and `steps_25`.
  * `distilled_4`: FLUX.2 [klein] 4B, 4 steps, 4 forwards (vs 100 for the base model).
* **What would refute it.** Reuse is worth building only if, at equal gate budget, it is closer to the reference
  than running fewer steps, and if the distilled model at its far lower budget does not already match it.
  The metrics are paired LPIPS and PSNR against the reference and CLIP score; FID is out of reach at 16 images.

## 2. Large-T: what the cost model says

Pending numbers in section 4.

## 3. Step reuse: what the run says

Pending.

## 4. Numbers

Pending.

## 5. What would change these verdicts

Pending.
