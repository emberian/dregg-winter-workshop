"""Cost model for the distillation plan (notes/distill-plan.md).

Two parts, both arithmetic on stated inputs:

1. Training compute per budget tier: FLOPs = tokens * (2 N_teacher + 6 N_student)
   (teacher forward only, student forward and backward, every student weight trained),
   GPU-hours at a stated fraction of the H100's dense BF16 peak, and dollars at
   prices read on 2026-11-30 (sources in the note).

2. What a polynomial student buys on the fully dark 3-custodian layer, from our own
   measurement validation/results/bonsai27b_3proc_epyc_milan_dealer_native.json (Bonsai 27B
   layer 0, 48 tokens, custodian 0 stage times). The stages built on spline gates
   are the ones a polynomial student removes or reduces to Beaver products and
   verified truncations; what each keeps is costed at the measured price of one
   verified truncation times its element count (see KEEP). An estimate, not a bound.
"""

import json
import os
import sys

H100_BF16_DENSE = 989e12  # FLOP/s, SXM, dense
PRICES = {  # USD per GPU-hour, H100 SXM 80 GB, read 2026-11-30
    "vast.ai marketplace, typical on-demand": 2.16,
    "runpod community cloud": 2.69,
    "runpod secure cloud": 4.39,
    "lambda on-demand, 8-GPU node": 4.59,
}

TIERS = [
    # name, teacher params, student params, tokens, what it decides
    ("T1 SmolLM2-135M, whole model", 0.135e9, 0.135e9, 0.5e9,
     "norm removal through the sink-producing early layers; end-to-end ppl and lm-eval"),
    ("T2 Qwen3.5-0.8B-Base", 0.8e9, 0.8e9, 3e9,
     "the Qwen3.5 hybrid (GDN + gated attention) as a polynomial; relative scores; 3PC layer measured"),
    ("T3 Qwen3.5-4B-Base", 4e9, 4e9, 8e9,
     "whether the quality gap closes or widens with scale"),
    ("T4 Qwen3.5-27B (the Bonsai base)", 27e9, 27e9, 10e9,
     "the model our dark-layer benchmark runs, end to end"),
]


def training(util):
    rows = []
    for name, nt, ns, tok, why in TIERS:
        flops = tok * (2 * nt + 6 * ns)
        gpuh = flops / (util * H100_BF16_DENSE) / 3600
        rows.append((name, tok, flops, gpuh, {k: gpuh * v for k, v in PRICES.items()}, why))
    return rows


SPLINE_STAGES = ["silu_mlp", "silu_conv", "gated_norm", "decay_exp", "l2norm_qk",
                 "rmsnorm_in", "rmsnorm_post", "gates_beta_g"]

# What a polynomial student keeps of each spline-gate stage, in verified truncations (tv)
# over a known number of elements per token (shapes from model.rs: D = 5120,
# I = 17408, QKV = 10240, VAL_DIM = 6144), costed at one measured tv price.
#
# The tv price. residual_out is one tv over T x 5120 elements plus a local add
# (layer.rs). Stage clocks start when the previous stage's messages are flushed, so a
# custodian whose local GEMM in linear_mlp_down finished early waits inside
# residual_out; the sum linear_mlp_down + residual_out agrees across custodians. The
# truncation therefore starts when the slowest custodian's GEMM ends:
#     tv_ms = mean_c(down_c + resid_c) - max_c(down_c).
# The kept truncations are of other bit widths than this one (47 bits, shift 17); the
# RMSNorm one is 58 bits. How a tv's cost depends on width is not measured, so this is
# an estimate, not a bound. Beaver products are not costed in time (no stage is
# product-only); they are counted as 2 rounds each.
TV_ROUNDS, MUL_ROUNDS = 8, 2
KEEP = {
    # stage: (kept tv per element, elements per token, kept rounds, why)
    "silu_mlp": (3, 17408, 3 * TV_ROUNDS + MUL_ROUNDS,
                 "SiLU spline goes; tv(gate), tv(up), product, tv(product) stay (now: 4 tv, spline, product)"),
    "silu_conv": (1, 10240, TV_ROUNDS, "SiLU goes; one tv of the conv output to the next scale stays"),
    "gated_norm": (3, 6144, 3 * TV_ROUNDS + MUL_ROUNDS,
                   "rsqrt and silu(z) go; tv(o * public scale), tv(z), product, tv(product) stay"),
    "decay_exp": (0, 0, 0, "data-dependent decay exp(g) becomes a public learned constant"),
    "l2norm_qk": (0, 0, 0, "dropped (the student uses raw q, k)"),
    "rmsnorm_in": (1, 5120, TV_ROUNDS + MUL_ROUNDS,
                   "public per-position scale times a per-token scale fetched with the embedding (one product); one (58-bit) tv"),
    "rmsnorm_post": (1, 5120, TV_ROUNDS + MUL_ROUNDS,
                     "public per-position scale times a per-token scale fetched with the embedding (one product); one (58-bit) tv"),
    "gates_beta_g": (0, 0, 0, "sigmoid(beta) becomes a learned constant per head"),
}

# Fallback if norm removal fails (section 6): RMSNorm, the q/k L2 norm and the whole
# gated norm stay as measured; SiLU, exp and sigmoid still go.
KEEP_NORMS = dict(KEEP)
KEEP_NORMS.update({k: None for k in ("rmsnorm_in", "rmsnorm_post", "l2norm_qk", "gated_norm")})


def mode_a(d):
    m = [m for m in d["modes"] if m["mode"] == "a"]
    if len(m) != 1:
        raise SystemExit("expected exactly one mode 'a' in the dark-layer result")
    return m[0]


def tv_price_ms(mode):
    cs = mode["custodians"]
    sums = [c["stages"]["linear_mlp_down"]["ms"] + c["stages"]["residual_out"]["ms"] for c in cs]
    return sum(sums) / len(sums) - max(c["stages"]["linear_mlp_down"]["ms"] for c in cs), sums


def dark_layer(path, keep=KEEP):
    d = json.load(open(path))
    mode = mode_a(d)
    st = mode["custodians"][0]["stages"]
    T = d["tokens"]
    total = sum(v["ms"] for v in st.values())
    spline = sum(st[s]["ms"] for s in SPLINE_STAGES)
    rest = total - spline
    rounds = sum(v["rounds"] for v in st.values())
    spline_rounds = sum(st[s]["rounds"] for s in SPLINE_STAGES)
    tv_ms, sums = tv_price_ms(mode)
    tv_us = tv_ms * 1e3 / (T * 5120)
    mlp_us = st["silu_mlp"]["ms"] * 1e3 / (T * 17408)
    kept_ms, kept_rounds, rows = 0.0, 0, {}
    for k in SPLINE_STAGES:
        if keep[k] is None:
            ms, kr, why = st[k]["ms"], st[k]["rounds"], "kept as measured"
        else:
            ntv, elems, kr, why = keep[k]
            ms = ntv * T * elems * tv_us / 1e3
        rows[k] = {"measured_ms": st[k]["ms"], "kept_ms": ms,
                   "measured_rounds": st[k]["rounds"], "kept_rounds": kr, "why": why}
        kept_ms += ms
        kept_rounds += kr
    out = {"tokens": T, "total_ms": total, "spline_ms": spline, "rest_ms": rest,
           "rounds": rounds, "spline_rounds": spline_rounds,
           "tv_ms_48x5120": tv_ms, "down_plus_resid_ms_per_custodian": sums,
           "tv_us_per_element": tv_us, "silu_mlp_us_per_element": mlp_us,
           "out_proj_us_per_element_incl_gemm": st["out_proj"]["ms"] * 1e3 / (T * 5120),
           "student_layer_ms": rest + kept_ms, "student_rounds": rounds - spline_rounds + kept_rounds,
           "per_stage": rows,
           "stages": {k: v["ms"] for k, v in sorted(st.items(), key=lambda kv: -kv[1]["ms"])}}
    return out


def main():
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    res = {"training": {}, "dark_layer": None}
    for util in (0.30, 0.15):
        print(f"\n== training at {util:.0%} of H100 dense BF16 peak")
        rows = training(util)
        res["training"][util] = []
        for name, tok, flops, gpuh, cost, why in rows:
            c = " ".join(f"${v:,.0f}" for v in cost.values())
            print(f"{name:36s} {tok/1e9:5.1f}B tok {flops:9.2e} FLOP {gpuh:8.1f} GPU-h  {c}")
            res["training"][util].append({"tier": name, "tokens": tok, "flops": flops, "gpu_hours": gpuh,
                                          "usd": cost, "decides": why})
    print("\nprice columns:", list(PRICES))
    p = os.path.join(root, "validation/results/bonsai27b_3proc_epyc_milan_dealer_native.json")
    dl = dark_layer(p)
    res["dark_layer"] = dl
    print(f"\n== dark 3PC layer (custodian 0, {dl['tokens']} tokens): total {dl['total_ms']/1e3:.1f} s, "
          f"spline-gate stages {dl['spline_ms']/1e3:.1f} s, rest {dl['rest_ms']/1e3:.1f} s")
    print(f"  one verified truncation (48 x 5120): {dl['tv_ms_48x5120']:.0f} ms = {dl['tv_us_per_element']:.2f} us "
          f"per element (down + residual_out per custodian {[round(x) for x in dl['down_plus_resid_ms_per_custodian']]} ms); "
          f"out_proj with its GEMM {dl['out_proj_us_per_element_incl_gemm']:.2f} us; SwiGLU element "
          f"{dl['silu_mlp_us_per_element']:.2f} us")
    for k, r in dl["per_stage"].items():
        print(f"  {k:14s} {r['measured_ms']/1e3:6.2f} s -> {r['kept_ms']/1e3:5.2f} s   rounds {r['measured_rounds']:4d} -> "
              f"{r['kept_rounds']:3d}   {r['why']}")
    print(f"  layer {dl['total_ms']/1e3:.1f} s -> {dl['student_layer_ms']/1e3:.1f} s "
          f"({dl['total_ms']/dl['student_layer_ms']:.2f}x); rounds {dl['rounds']} -> {dl['student_rounds']} "
          f"({dl['rounds']/dl['student_rounds']:.2f}x); at a 50 ms round trip, round latency "
          f"{dl['rounds']*0.05:.0f} s -> {dl['student_rounds']*0.05:.0f} s")
    fb = dark_layer(p, KEEP_NORMS)
    res["dark_layer_norms_kept"] = fb
    print(f"  fallback with norms kept: layer {fb['student_layer_ms']/1e3:.1f} s "
          f"({fb['total_ms']/fb['student_layer_ms']:.2f}x); rounds {fb['student_rounds']} "
          f"({fb['rounds']/fb['student_rounds']:.2f}x)")
    if len(sys.argv) > 1:
        json.dump(res, open(sys.argv[1], "w"), indent=1)


if __name__ == "__main__":
    main()
