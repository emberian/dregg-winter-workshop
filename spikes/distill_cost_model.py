"""Cost model for the distillation plan (notes/distill-plan.md).

Two parts, both arithmetic on stated inputs:

1. Training compute per budget tier: FLOPs = tokens * (2 N_teacher + 6 N_student)
   (teacher forward only, student forward and backward, every student weight trained),
   GPU-hours at a stated fraction of the H100's dense BF16 peak, and dollars at
   prices read on 2026-11-30 (sources in the note).

2. What a polynomial student buys on the fully dark 3-custodian layer, from our own
   measurement validation/results/bonsai27b_3proc_bb2_dealer_native.json (Bonsai 27B
   layer 0, 48 tokens, custodian 0 stage times). The stages built on spline gates
   are the ones a polynomial student removes or reduces to Beaver products; the cost
   of what remains of them is a parameter f (fraction of the measured stage time),
   because the product-plus-truncation cost was not measured separately.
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


def dark_layer(path):
    d = json.load(open(path))
    st = d["modes"][0]["custodians"][0]["stages"]
    total = sum(v["ms"] for v in st.values())
    spline = sum(st[s]["ms"] for s in SPLINE_STAGES)
    rest = total - spline
    out = {"tokens": d["tokens"], "total_ms": total, "spline_ms": spline, "rest_ms": rest,
           "stages": {k: v["ms"] for k, v in sorted(st.items(), key=lambda kv: -kv[1]["ms"])}}
    out["scenarios"] = {f: {"layer_ms": rest + f * spline, "speedup": total / (rest + f * spline)}
                        for f in (1 / 3, 1 / 10, 0.0)}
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
    for f, s in dl["scenarios"].items():
        print(f"  remaining fraction f = {f:.3f}: layer {s['layer_ms']/1e3:5.1f} s, {s['speedup']:.2f}x")
    if len(sys.argv) > 1:
        json.dump(res, open(sys.argv[1], "w"), indent=1)


if __name__ == "__main__":
    main()
