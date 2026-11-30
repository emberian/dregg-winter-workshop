# Probe: deferred-scalar RMSNorm

Verdict: **kill.** The construction's premise is already in the tree, and the part that is not costs more.

## The idea

From an outside-model proposal (dark inference, section 3, item 2): since
`RMSNorm(x) W = s (x ⊙ g) W` with one scalar `s = (mean x^2 + eps)^(-1/2)` per token, compute `x W` and `sum x^2`
together, evaluate one rsqrt spline per token instead of "`d` DPFs per token", and multiply `s` in after the
projection (or into the next SiLU's input). The claimed gain was 5,120x fewer normalization DPFs, one round fewer per
layer, and a 1.6x factor in the end-to-end estimate.

## What would kill it (written before looking)

1. The current code already runs one rsqrt per row. That removes the claimed gain.
2. Moving `s` past the projection multiplies more elements than it saves. That makes the remaining change a net loss.
3. `x W` on unnormalized `x` overflows the fixed-point field budget on outlier channels. Not needed: 1 and 2 decide it.

## Findings

**1. One rsqrt per row is already what both dark paths do.** It was not introduced by d470052. That commit removed
per-element truncations from the custodiand norm; the per-row rsqrt was there before it.

* `dark_custodiand` (`crates/dark-pouw/src/bin/dark_custodiand/ops.rs`, `rms_norm`): the sum of squares is summed per
  row and truncated once per row. `Rsqrt::eval` runs on the `rows` row sums, and the result is multiplied into `x'`
  with `mul_rows`.
* The fully dark layer (`bonsai27b_full_layer0_3proc/layer.rs`, `run_block`, stages `rmsnorm_in` and
  `rmsnorm_post`): `rsqrt_wide` runs on `w`, which has one entry per token. Then come `mul_rows` (one Beaver product
  per element), `scale_cols_sw` (local for public `g`, a product per element for secret `g` in mode s) and one verified
  truncation per element.

So the spline count is already `T`, not `T d`. The "5,120x fewer DPFs" compares against a design nobody built.

**2. Deferring `s` past the projection is a net loss.** In the fully dark layer the per-element work left in a norm
is `d` Beaver products (`mul_rows`) and `d` truncations. Deferral would replace those `d` products with one product
per projection output, because `s` must multiply every output before the next nonlinearity reads it. SiLU's spline
needs `s g` as its input, and `s` cannot be folded into a public power-of-two truncation. Per token, at Bonsai's shape
(`model.rs`: `D = 5120`, `I = 17408`, `QKV = 10240`, `VAL_DIM = 6144`, `NV = 48`):

| Norm | Products now (`mul_rows`) | Products if deferred | Ratio |
|---|---:|---:|---:|
| `rmsnorm_in` -> qkv, z, a, b | 5,120 | 10,240 + 6,144 + 48 + 48 = 16,480 | 3.2x more |
| `rmsnorm_post` -> gate, up | 5,120 | 2 x 17,408 = 34,816 | 6.8x more |

The truncations do not disappear either. The projection outputs are truncated before their splines in either order.
Deferral saves the norm's own truncation, but the larger products need a wider truncation window downstream.

The "one round fewer" claim also fails. In mode a the projections are local (0 rounds, `linear_*` stages in
`validation/results/bonsai27b_3proc_bb2_dealer_native.json`). Computing `x W` "in the same round" as `sum x^2` saves
nothing, and the rsqrt's rounds stay on the critical path because `s` is needed before the next spline.

On the delegated path (the llama.cpp hook) norms run in cleartext at the client. Nothing there to save.

**3. Overflow on outlier channels: not run.** It would only matter if 2 came out the other way.

## What would change the verdict

* A model whose next op after the norm is linear in `s` all the way to a point where a product happens anyway (for
  example a norm followed by a projection whose output goes straight into a Beaver product with another secret). Then
  `s` could ride along in that product for free. In Bonsai/Qwen-style blocks every norm feeds a spline (SiLU, sigmoid
  gate, softmax) before any such product.
* Secret norm weights (mode s): the separate product by the secret `g` (`scale_cols_sw` -> `mul_map`, `d` products
  per norm) could be removed by folding `g` into the secret projection weights offline (`diag(g) W` dealt as one RSS
  weight). That is a different, ordinary trick with no deferral in it. It is not measured or built here. Its gain is
  bounded by the `rmsnorm_*` stages' share of a mode-s run, which no result file in the tree separates yet.
