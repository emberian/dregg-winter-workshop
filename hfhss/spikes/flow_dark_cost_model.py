"""Dark-path cost of one image from FLUX.2 [klein] 4B, counted from its architecture and priced with our own measured
per-element costs. Answers: does the dark path's per-token cost fall as the token count T grows?

Architecture (diffusers `Flux2Transformer2DModel`, config of black-forest-labs/FLUX.2-klein-4B): 5 double-stream
blocks (separate image/text weights, joint attention) and 20 single-stream blocks, d = 3072, 24 heads of 128, SwiGLU
inner 9216, LayerNorm without affine plus timestep modulation (the timestep is public, so the modulation is a public
affine map: local on shares), per-head RMSNorm on q and k. Text: 512 tokens (the pipeline pads to 512). Image:
(side / 16)^2 tokens. Base model: 50 Euler steps with classifier-free guidance (two forwards per step); distilled
model: 4 steps, one forward.

Two dark paths (notes/explore-dark-inference.md):

* 3PC (`bonsai27b_full_layer0_3proc`, `dark_attention_3proc`): public weights, so every projection is local.
  * A SwiGLU element (one verified spline gate, its truncations and the gate x up product) is priced at the measured
    stage `silu_mlp` of `validation/results/bonsai27b_3proc_epyc_milan_dealer_native.json`: 17.57 us (online, custodian 0,
    8 threads, EPYC-Milan) and 1304 B (custodian 0, online plus offline).
  * A softmax score (its auth3 opening, the max-free 2048-bucket exponent spline, the replication of the weight, its
    share of the two product checks) is priced at the marginal cost per score of the measured decode step in
    `validation/results/dark_attention_3proc_epyc_milan.json`, between its two largest T: bytes for custodian 0 and for the
    heaviest custodian, and online time (2 threads per custodian on a loaded box: an upper-side time, not a quiet
    measurement). Per score the decode step and a prefill pay the same protocol steps.
  * Norm gates (one rsqrt per row and head) are counted at the SwiGLU element's price; they are under 1% at every T.
  * Elementwise products outside SwiGLU and attention (norm squares and scalings) at 64 B each (an estimate).
* LPN delegation (`lpn_mask`, the hook): linear layers at a miner on masked int8 rows, everything else in cleartext
  at the client. Wire bytes per weight `12 T K` to the miner (each custodian sends its masked share) and `4 T N`
  back; miner MACs `T K N`; custodian offline `3 (2 n1 (K + N) + t N)` i32 MACs per row. These counts are flat per
  row; the time per row falls with T while the GEMMs are below saturation (measured by `flow_lpn_bench`).

Second model, the variant that changes the slope: SANA-Sprint (0.6B and 1.6B; linear ReLU-kernel self-attention,
softmax cross-attention to 300 text tokens, GLUMBConv feed-forward), priced with the same per-element costs. The text
encoder's own dark cost (Gemma-2 2B over 300 tokens, once per image) is not counted for either model.

Normalisers: per sequence token (`T` = image + 512 text tokens) and per image token. Matched baseline: a score costs
the same whether it belongs to an autoregressive decode step at context `S` or to one token of a length-`S` image, so
per token, FLUX at `T` pays the attention of an AR decode step at context `T`.

Output: one JSON object (printed) with per-forward and per-image counts at several resolutions.
"""

import json
import os

D, H, DH, FF = 3072, 24, 128, 9216
N_DOUBLE, N_SINGLE = 5, 20
T_TXT = 512
GATE_US, GATE_B = 17.57, 1304  # measured SwiGLU element (see the docstring)
PRODUCT_B = 64  # one Beaver product with MAC: two openings of two Fp61 words each, both directions (estimate)
LPN_N1 = 1024
HERE = os.path.dirname(os.path.abspath(__file__))


def score_price():
    """Marginal bytes (custodian 0, heaviest custodian) and online seconds per score from the measured decode step."""
    d = json.load(open(os.path.join(HERE, "../validation/results/dark_attention_3proc_epyc_milan.json")))
    a, b = sorted(d["runs"], key=lambda r: r["T"])[-2:]
    ds = (b["T"] - a["T"]) * b["G"]

    def tot(c):
        return c["decode_online_sent"] + c["decode_offline_sent"]

    per = [(tot(cb) - tot(ca)) / ds for ca, cb in zip(a["custodians"], b["custodians"])]
    return {
        "bytes_custodian0": per[0],
        "bytes_max_custodian": max(per),
        "online_s": (b["online_ms"] - a["online_ms"]) / 1e3 / ds,
        "from_T": [a["T"], b["T"]],
        "threads_per_custodian": d["threads_per_custodian"],
    }


def lpn_t(k):
    # t sized in lpn_mask for K = 5120, 6144, 17408 is 437, 539, 1681; linear interpolation in K (estimate)
    pts = [(5120, 437), (6144, 539), (17408, 1681)]
    if k <= pts[0][0]:
        return int(pts[0][1] * k / pts[0][0])
    for (k0, t0), (k1, t1) in zip(pts, pts[1:]):
        if k <= k1:
            return int(t0 + (t1 - t0) * (k - k0) / (k1 - k0))
    return int(pts[-1][1] * k / pts[-1][0])


def weights():
    """(K, N, rows) per weight; rows is 'img', 'txt' or 'all' (which tokens pass through it)."""
    w = []
    for _ in range(N_DOUBLE):
        for s in ("img", "txt"):
            w += [(D, 3 * D, s), (D, D, s), (D, 2 * FF, s), (FF, D, s)]
    for _ in range(N_SINGLE):
        w += [(D, 3 * D + 2 * FF, "all"), (D + FF, D, "all")]
    return w


def per_forward(t_img, sp):
    t = t_img + T_TXT
    blocks = N_DOUBLE + N_SINGLE
    silu = blocks * t * FF
    exp = blocks * H * t * t
    rsqrt = blocks * t * (2 * H) + N_DOUBLE * 2 * t + N_SINGLE * t + H * t * blocks  # qk norms, layernorms, 1/S
    products = (
        blocks * 2 * t * D * 2  # qk-norm squares and scaling
        + (N_DOUBLE * 2 + N_SINGLE) * t * D * 2  # layernorm squares and scaling
        + blocks * t * D  # o' / S
    )
    gates = silu + exp + rsqrt
    rows = {"img": t_img, "txt": T_TXT, "all": t}
    lpn_bytes = sum(rows[r] * (12 * k + 4 * n) for k, n, r in weights())
    miner_macs = sum(rows[r] * k * n for k, n, r in weights())
    # custodians: 3 (2 n1 (K + N) + t N) i32 MACs per row (notes/explore-dark-inference.md section 3; the 16-bit limb
    # split doubles the n1 terms)
    cust_macs = sum(3 * rows[r] * (2 * LPN_N1 * (k + n) + lpn_t(k) * n) for k, n, r in weights())
    return {
        "t_img": t_img,
        "t": t,
        "gates": {"silu": silu, "exp": exp, "rsqrt": rsqrt, "total": gates, "exp_share": exp / gates},
        "gates_per_token_per_block": (silu + exp) / (t * blocks),
        "gates_per_image_token_per_block": (silu + exp) / (t_img * blocks),
        "3pc_bytes_custodian0": (silu + rsqrt) * GATE_B + exp * sp["bytes_custodian0"] + products * PRODUCT_B,
        "3pc_bytes_max_custodian_scores": exp * sp["bytes_max_custodian"],
        "3pc_exp_byte_share_custodian0": exp * sp["bytes_custodian0"]
        / ((silu + rsqrt) * GATE_B + exp * sp["bytes_custodian0"] + products * PRODUCT_B),
        "3pc_bytes_custodian0_per_token": ((silu + rsqrt) * GATE_B + exp * sp["bytes_custodian0"]) / t,
        "3pc_seconds": (silu + rsqrt) * GATE_US * 1e-6 + exp * sp["online_s"],
        "lpn_wire_bytes": lpn_bytes,
        "lpn_wire_bytes_per_token": lpn_bytes / t,
        "lpn_miner_macs": miner_macs,
        "lpn_custodian_macs_offline": cust_macs,
        "cleartext_linear_macs": miner_macs,
        "cleartext_attention_macs": blocks * 2 * t * t * D,
    }


SANA_SPRINT = {
    # Efficient-Large-Model/Sana_Sprint_{0.6B,1.6B}_1024px_diffusers transformer configs (Apache-2.0). 32x
    # autoencoder: (side / 32)^2 image tokens. Text: Gemma-2 2B, 300 tokens. Guidance is embedded (one forward per
    # step); the Sprint sampler takes 1-4 steps (2 here).
    "0.6B": {"d": 1152, "layers": 28, "heads": 36, "x_heads": 16, "mlp_ratio": 2.5, "t_txt": 300},
    "1.6B": {"d": 2240, "layers": 20, "heads": 70, "x_heads": 20, "mlp_ratio": 2.5, "t_txt": 300},
}


def per_forward_sana(cfg, t_img, sp):
    """One SanaTransformerBlock per layer: linear (ReLU-kernel) self-attention over image tokens, softmax
    cross-attention from image tokens to the text tokens, GLUMBConv feed-forward (SiLU on the 2h inverted-conv
    channels, depthwise conv with public weights, then x * SiLU(gate) on h channels)."""
    d, L = cfg["d"], cfg["layers"]
    h = int(cfg["mlp_ratio"] * d)
    silu = L * t_img * 3 * h
    relu = L * t_img * 2 * d  # ReLU on q and k, priced at the SwiGLU element (an upper bound for a sign gate)
    exp = L * t_img * cfg["x_heads"] * cfg["t_txt"]
    rsqrt = L * t_img * (3 + 2 + cfg["heads"])  # layer norms, qk norms, the linear-attention denominator
    products = L * t_img * (h + 4 * d + 2 * d)  # GLU product, norms, the two secret matrix products' openings
    b0 = (silu + relu + rsqrt) * GATE_B + exp * sp["bytes_custodian0"] + products * PRODUCT_B
    return {
        "t_img": t_img,
        "gates": {"silu": silu, "relu": relu, "exp": exp, "rsqrt": rsqrt},
        "gates_per_image_token_per_layer": (silu + relu + exp) / (t_img * L),
        "3pc_bytes_custodian0": b0,
        "3pc_bytes_custodian0_per_image_token": b0 / t_img,
        "3pc_exp_byte_share_custodian0": exp * sp["bytes_custodian0"] / b0,
        "3pc_seconds": (silu + relu + rsqrt) * GATE_US * 1e-6 + exp * sp["online_s"],
    }


def main():
    sp = score_price()
    out = {"model": "FLUX.2-klein-4B", "score_price": sp, "per_forward": [], "per_image": []}
    for side in (256, 512, 768, 1024):
        f = per_forward((side // 16) ** 2, sp)
        out["per_forward"].append({"side": side, **f})
        for name, fwd in (("base_50_cfg", 100), ("distilled_4", 4)):
            out["per_image"].append({
                "side": side,
                "sampler": name,
                "forwards": fwd,
                "3pc_gates": f["gates"]["total"] * fwd,
                "3pc_TB_custodian0": f["3pc_bytes_custodian0"] * fwd / 1e12,
                "3pc_hours": f["3pc_seconds"] * fwd / 3600,
                "lpn_wire_GB": f["lpn_wire_bytes"] * fwd / 1e9,
            })
    out["sana_sprint"] = []
    for name, cfg in SANA_SPRINT.items():
        for side in (512, 1024, 2048):
            f = per_forward_sana(cfg, (side // 32) ** 2, sp)
            out["sana_sprint"].append({"model": name, "side": side, **f,
                                       "per_image_2_steps_TB_custodian0": 2 * f["3pc_bytes_custodian0"] / 1e12,
                                       "per_image_2_steps_hours": 2 * f["3pc_seconds"] / 3600})
    # Crossovers per token: exponent gates equal SwiGLU gates at H T = FF; exponent bytes equal SwiGLU bytes at
    # H T b_score = FF b_gate.
    out["exp_gates_equal_silu_at_t"] = FF / H
    out["exp_bytes_equal_silu_at_t_custodian0"] = FF * GATE_B / (H * sp["bytes_custodian0"])
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
