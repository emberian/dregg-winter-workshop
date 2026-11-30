"""Dark-path cost of one image from FLUX.2 [klein] 4B, counted from its architecture and priced with our own measured
per-element costs. Answers: does the dark path's per-token cost fall as the token count T grows?

Architecture (diffusers `Flux2Transformer2DModel`, config of black-forest-labs/FLUX.2-klein-4B): 5 double-stream
blocks (separate image/text weights, joint attention) and 20 single-stream blocks, d = 3072, 24 heads of 128, SwiGLU
inner 9216, LayerNorm without affine plus timestep modulation (the timestep is public, so the modulation is a public
affine map: local on shares), per-head RMSNorm on q and k. Text: 512 tokens (the pipeline pads to 512). Image:
(side / 16)^2 tokens. Base model: 50 Euler steps with classifier-free guidance (two forwards per step); distilled
model: 4 steps, one forward.

Two dark paths (notes/explore-dark-inference.md):

* 3PC (`bonsai27b_full_layer0_3proc`): public weights, so every projection is local; each SwiGLU element costs one
  verified spline gate plus one product; each softmax score one exponent gate (the dark-attention lane's 2048-bucket
  max-free table) plus its share of the score and value products. Priced at the measured SwiGLU element of
  `validation/results/bonsai27b_3proc_bb2_dealer_native.json` (stage `silu_mlp`: 17.57 us and 1304 B per element,
  custodian 0, 8 threads, EPYC-Milan). The exponent gate is priced at the same rate, which is a lower bound: its table
  has 8x the buckets. Norm gates (one rsqrt per row) are counted but are under 1% of gates at every T here.
* LPN delegation (`lpn_mask`, the hook): linear layers at a miner on masked int8 rows, everything else in cleartext
  at the client. Wire bytes `4 T (K + N)` per weight; miner MACs `T K N`; custodian offline `3 (2 n1 (K + N) + t N)` per row.

Output: one JSON object (printed) with per-forward and per-image counts at several resolutions.
"""

import json
import math

D, H, DH, FF = 3072, 24, 128, 9216
N_DOUBLE, N_SINGLE = 5, 20
T_TXT = 512
GATE_US, GATE_B = 17.57, 1304  # measured SwiGLU element, 3PC, bb2 custodian 0 (8 threads)
PRODUCT_B = 64  # one Beaver product with MAC: two openings of two Fp61 words each, both directions (estimate)
LPN_N1 = 1024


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


def per_forward(t_img):
    t = t_img + T_TXT
    blocks = N_DOUBLE + N_SINGLE
    silu = blocks * t * FF
    exp = blocks * H * t * t
    rsqrt = blocks * t * (2 * H) + N_DOUBLE * 2 * t + N_SINGLE * t + H * t * blocks  # qk norms, layernorms, 1/S
    products = (
        blocks * t * FF  # gate * up
        + blocks * 2 * t * D * 2  # qk-norm squares and scaling
        + (N_DOUBLE * 2 + N_SINGLE) * t * D * 2  # layernorm squares and scaling
        + blocks * H * t * t  # score shares (one reshared scalar per score, the RSS scheme)
        + blocks * t * D * 2  # o' / S and the value-side reshare
    )
    gates = silu + exp + rsqrt
    rows = {"img": t_img, "txt": T_TXT, "all": t}
    lpn_bytes = sum(4 * rows[r] * (k + n) for k, n, r in weights())
    miner_macs = sum(rows[r] * k * n for k, n, r in weights())
    # custodians: 3 (2 n1 (K + N) + t N) i32 MACs per row (notes/explore-dark-inference.md section 3; the 16-bit limb
    # split doubles the n1 terms)
    cust_macs = sum(3 * rows[r] * (2 * LPN_N1 * (k + n) + lpn_t(k) * n) for k, n, r in weights())
    return {
        "t_img": t_img,
        "t": t,
        "gates": {"silu": silu, "exp": exp, "rsqrt": rsqrt, "total": gates, "exp_share": exp / gates},
        "gates_per_token_per_block": (silu + exp) / (t * blocks),
        "3pc_bytes_custodian0": gates * GATE_B + products * PRODUCT_B,
        "3pc_seconds_at_measured_rate": gates * GATE_US * 1e-6,
        "lpn_wire_bytes": lpn_bytes,
        "lpn_wire_bytes_per_token": lpn_bytes / t,
        "lpn_miner_macs": miner_macs,
        "lpn_custodian_macs_offline": cust_macs,
        "cleartext_linear_macs": miner_macs,
        "cleartext_attention_macs": blocks * 2 * t * t * D,
    }


def main():
    out = {"model": "FLUX.2-klein-4B", "per_forward": [], "per_image": []}
    for side in (256, 512, 768, 1024):
        f = per_forward((side // 16) ** 2)
        out["per_forward"].append({"side": side, **f})
        for name, fwd in (("base_50_cfg", 100), ("distilled_4", 4)):
            out["per_image"].append({
                "side": side,
                "sampler": name,
                "forwards": fwd,
                "3pc_gates": f["gates"]["total"] * fwd,
                "3pc_TB_custodian0": f["3pc_bytes_custodian0"] * fwd / 1e12,
                "3pc_hours_at_measured_rate": f["3pc_seconds_at_measured_rate"] * fwd / 3600,
                "lpn_wire_GB": f["lpn_wire_bytes"] * fwd / 1e9,
            })
    # The crossover T where softmax exponents equal SwiGLU gates per token: H T = FF.
    out["exp_equals_silu_at_t"] = FF / H
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
