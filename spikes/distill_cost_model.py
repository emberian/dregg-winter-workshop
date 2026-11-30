"""Cost model for the distillation plan (notes/distill-plan.md).

Two parts, both arithmetic on stated inputs:

1. Training compute per budget tier: FLOPs = tokens * (2 N_teacher + 6 N_student)
   (teacher forward only, student forward and backward, every student weight trained),
   GPU-hours at a stated fraction of the H100's dense BF16 peak, and dollars at
   prices read on 2026-11-30 (sources in the note).

2. What a polynomial student buys on the fully dark 3-custodian layer, from our own
   measurement validation/results/bonsai27b_3proc_bb2_dealer_native.json (Bonsai 27B
   layer 0, 48 tokens, custodian 0 stage times). The stages built on spline gates
   are the ones a polynomial student removes or reduces to Beaver products and
   verified truncations; what each keeps is costed against the measured cost of one
   verified truncation (see KEEP).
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
# and Beaver products per element. In the layer source (bonsai27b_full_layer0_3proc/layer.rs)
# out_proj and residual_out are each exactly one tv over 48 x 5120 elements, so they
# give the measured cost of one tv per element; a Beaver product is cheap beside it
# and is not costed. Elements per stage are not recorded in the result file, so a
# stage's kept cost is its measured time scaled by kept_tv / now_tv_equiv, where
# now_tv_equiv is the stage's measured per-element cost in units of one tv where the
# element count is known (silu_mlp: 48 x 17408), and a stated guess otherwise.
KEEP = {
    # stage: (kept tv per element, current cost in tv-equivalents per element, kept rounds, why)
    "silu_mlp": (3, None, 3 * 8 + 2, "SiLU spline goes; tv(gate), tv(up), product, tv(product) stay"),
    "silu_conv": (1, 3, 8, "SiLU goes; one tv of the conv output stays (cost ratio guessed)"),
    "gated_norm": (2, 6, 2 * 8 + 2, "rsqrt and silu(z) go; public scale, product o*z, two tv stay (ratio guessed)"),
    "decay_exp": (0, 1, 0, "data-dependent decay exp(g) becomes a public learned constant"),
    "l2norm_qk": (0, 1, 0, "dropped (the student uses raw q, k)"),
    "rmsnorm_in": (1, 3, 8, "public per-position scale; one tv stays (ratio guessed)"),
    "rmsnorm_post": (1, 3, 8, "public per-position scale; one tv stays (ratio guessed)"),
    "gates_beta_g": (0, 1, 0, "sigmoid(beta) becomes a learned constant per head"),
}


# Fallback if norm removal fails (section 6): RMSNorm, the q/k L2 norm and the rsqrt in
# the gated norm stay; SiLU, exp and sigmoid still go.
KEEP_NORMS = dict(KEEP)
KEEP_NORMS.update({
    "rmsnorm_in": (1, 1, 88, "kept"),
    "rmsnorm_post": (1, 1, 94, "kept"),
    "l2norm_qk": (1, 1, 437, "kept"),
    "gated_norm": (4, 6, 466, "rsqrt kept, silu(z) becomes a bilinear gate (ratio guessed)"),
})


def dark_layer(path, keep=KEEP):
    d = json.load(open(path))
    st = d["modes"][0]["custodians"][0]["stages"]
    T = d["tokens"]
    total = sum(v["ms"] for v in st.values())
    spline = sum(st[s]["ms"] for s in SPLINE_STAGES)
    rest = total - spline
    rounds = sum(v["rounds"] for v in st.values())
    spline_rounds = sum(st[s]["rounds"] for s in SPLINE_STAGES)
    tv_us = {k: st[k]["ms"] * 1e3 / (T * 5120) for k in ("out_proj", "residual_out")}
    mlp_us = st["silu_mlp"]["ms"] * 1e3 / (T * 17408)
    tv_hi = max(tv_us.values())
    kept_ms, kept_rounds, rows = 0.0, 0, {}
    for k in SPLINE_STAGES:
        ktv, now, kr, why = keep[k]
        if now is None:  # silu_mlp: measured per-element cost against the measured tv cost
            frac = min(1.0, ktv * tv_hi / mlp_us)
        else:
            frac = ktv / now
        rows[k] = {"measured_ms": st[k]["ms"], "kept_fraction": frac, "kept_ms": frac * st[k]["ms"],
                   "measured_rounds": st[k]["rounds"], "kept_rounds": kr, "why": why}
        kept_ms += frac * st[k]["ms"]
        kept_rounds += kr
    out = {"tokens": T, "total_ms": total, "spline_ms": spline, "rest_ms": rest,
           "rounds": rounds, "spline_rounds": spline_rounds,
           "tv_us_per_element": tv_us, "silu_mlp_us_per_element": mlp_us,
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
    p = os.path.join(root, "validation/results/bonsai27b_3proc_bb2_dealer_native.json")
    dl = dark_layer(p)
    res["dark_layer"] = dl
    print(f"\n== dark 3PC layer (custodian 0, {dl['tokens']} tokens): total {dl['total_ms']/1e3:.1f} s, "
          f"spline-gate stages {dl['spline_ms']/1e3:.1f} s, rest {dl['rest_ms']/1e3:.1f} s")
    print(f"  one verified truncation: {dl['tv_us_per_element']['out_proj']:.2f} / "
          f"{dl['tv_us_per_element']['residual_out']:.2f} us per element (out_proj / residual_out); "
          f"SwiGLU element {dl['silu_mlp_us_per_element']:.2f} us")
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
