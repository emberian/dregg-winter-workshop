# Probe: deferred-scalar RMSNorm

Verdict: **kill, at this scope**: Bonsai-shaped blocks (Qwen3.5/Bonsai GDN + SwiGLU) on the fully dark 3PC
layer in modes a and s, the custodiand path and the llama.cpp hook. The construction's premise is already in the
tree, and every placement of the deferred scalar we found multiplies a wider vector than today's. Reviewed by Grok
(design review, 2026-11-30): it agreed with the kill and corrected two counts below.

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
| `rmsnorm_post` -> gate, up | 5,120 | 17,408 (gate) + 5,120 (up side, see below) = 22,528 | 4.4x more |

The input norm cannot do better than 16,480. Its outputs `z`, `a` and `b` feed splines directly, and qkv goes
through the causal conv, which mixes tokens with different scalars, before its SiLU. On the post norm the up-side
scalar factors through SwiGLU and `down` (`W_down (SiLU(s g) ⊙ (s u)) = s W_down (SiLU(s g) ⊙ u)`), so it costs a
`D`-wide product after `down`. The gate side needs `s g` (17,408 products) before its spline. A bivariate table
`SiLU(s, g)` would remove that product, but it widens `silu_mlp` (14.7 s of the 44.2 s online in the epyc_milan run) to
delete `rmsnorm_post` (1.26 s). `s` sits at `2^20` or `2^24`, not a power of two, so it cannot ride in a truncation.

The "one round fewer" claim also fails. In mode a the projections are local (0 rounds, `linear_*` stages in
`validation/results/bonsai27b_3proc_epyc_milan_dealer_native.json`). Computing `x W` "in the same round" as `sum x^2` saves
nothing, and the rsqrt's rounds stay on the critical path because `s` is needed before the next spline.

On the delegated path (the llama.cpp hook) norms run in cleartext at the client. Nothing there to save.

**3. Overflow on outlier channels: not run.** It would only matter if 2 came out the other way.

## What would change the verdict

* A norm whose output reaches a Beaver product that happens anyway. Then `s` could ride along, but only if it
  stays a two-factor product: a product is bilinear, so a third secret factor is one more product. In this layer
  `l2norm_qk` feeds `matmul_pair` and `gated_norm` feeds a product with `SiLU(z)`. In both cases the deferred product
  is as wide as today's `mul_rows` (`VAL_DIM`). Moving the q/k L2 scale onto the `t x t` gram instead is cheaper
  than `mul_rows` only for `t < HD = 128`. That is a different change, and it does not touch what makes those two
  norms costly: `rs_qk` and `rs_g` run 16 Newton steps (1.1 s / 437 rounds and 6.1 s / 466 rounds in the epyc_milan run).
  The per-row rsqrt's round count is the lever there, not the per-element product.
* Measured share: the two token norms (`rmsnorm_in`, `rmsnorm_post`) are 2.0 s of 44.2 s online in mode a
  (`validation/results/bonsai27b_3proc_epyc_milan_dealer_native.json`). Overlapping the rsqrt with the local projections
  hides at most that. The projections are 0 rounds but still take CPU time.
* Secret norm weights (mode s): the separate product by the secret `g` (`scale_cols_sw` -> `mul_map`, `d` products
  per norm) could be removed by folding `g` into the secret projection weights offline (`diag(g) W` dealt as one RSS
  weight). That is a different, ordinary trick with no deferral in it. It is not measured or built here. Its gain is
  bounded by the `rmsnorm_*` stages' share of a mode-s run, which no result file in the tree separates yet.
