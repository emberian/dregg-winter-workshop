"""One cost model for oblivious MoE in the three-custodian setting (probe-moe lane, notes/probe-moe-routing.md).

Per token and per MoE layer, it prices five ways to evaluate a routed MoE block on a secret-shared activation:

  leaky   route in 3PC, open the k expert ids, evaluate only those experts (the reference it is compared with;
          it leaks the routing)
  dense   evaluate every expert, nonlinearity included, and weight the outputs by the secret gate vector
  dlsn    dense linear, sparse nonlinear: every expert's gate/up pre-activations are computed locally (public
          weights times shares: 0 bytes), the k selected rows are picked by a secret one-hot product (one reshare
          per selected element), SwiGLU runs on the k selected rows only, and the selected hidden rows are scattered
          back to expert slots (one reshare per expert-slot element) before the local dense down projection
  oram    idea (a): square-root ORAM over expert weight blocks. Every epoch all E expert blocks are re-shuffled in
          3PC (at least c_shuf full passes of the table over the wire), each token reads k slots plus scans the
          s-slot shelter, and the fetched (secret-shared) weights are applied with RSS secret-weight products
  pir     idea (b), first half: 3-server DPF-PIR of the k expert blocks. The PIR answer is an additive sharing of
          the expert's weights; multiplying it by a replicated-shared activation needs the weights resharded into
          the activation's sharing, k * |expert| elements per token
  union   idea (b), second half: the union U of the experts routed in a batch of T concurrent requests is opened;
          each token's choice inside U stays secret, so this is dlsn over the |U| experts instead of all E. Priced
          with the measured union size (moe_routing_analysis.py); its leak is measured there too

Units, all per custodian, per token, per MoE layer:
  wire_B   bytes sent online + offline
  lin_mac  local multiply-accumulates of a share by a public (or held) weight
  nl       SwiGLU elements (one spline gate + truncations + Beaver product each)
  cmp      secret comparisons / sigmoid gates of the routing network (priced like one spline gate each)

Measured constants (validation/results/bonsai27b_3proc_bb2_dealer_native.json, Bonsai 27B layer 0, 48 tokens,
8 threads per custodian, one EPYC box over UnixStream):
  SwiGLU element: silu_mlp stage 14,684 ms and 454.6 MB online + 635.0 MB offline sent by custodian 0 over
    48 x 17,408 elements -> 17.6 us and 1,304 B per element.
  local projection: linear_mlp_gate_up 1,690 ms for 48 x 5,120 x 34,816 MACs -> 5.1 GMAC/s (CPU, 8 byte-limb
    planes). GPU: gemm_i8.comp measured 1.4e13 byte products/s on the RX 6750 XT (notes/gpu-fhe-rx6750xt.md); an
    Fp61 share times an int8 weight is 8 byte products, so 1.75e12 MAC/s (modelled from that measurement).
Modelled constants (parameters, not measured here):
  reshare_B = 16 bytes per resharded field element (value plus MAC share).
  link = 10 Gbit/s between custodians (also reported at 1 and 100 Gbit/s).
"""

import argparse
import json
import math

MODELS = {
    # name: d_model seen by the expert, expert d_ff, experts E, top-k, shared experts, MoE layers
    "sarvam-30b": dict(d=4096, f=1024, E=128, k=6, shared=1, layers=18),
    "hy4-flash": dict(d=1536, f=1536, E=512, k=16, shared=1, layers=41),
}

C = dict(
    nl_B=1304.0, nl_s=17.6e-6,          # per SwiGLU element (measured)
    mac_cpu=5.1e9, mac_gpu=1.75e12,     # local share x weight MAC/s (measured CPU, modelled-from-measured GPU)
    reshare_B=16.0,                     # per resharded element (modelled)
    elem_B=8.0,                         # one Fp61 element
    mem_cpu=100e9, mem_gpu=432e9,       # weight-read bandwidth, B/s (GPU: card spec; CPU: modelled)
)


def routing_cost(m):
    """E sigmoid gates, then k rounds of a tournament max over E scores (E - 1 comparisons each)."""
    return m["E"] + m["k"] * (m["E"] - 1)


def expert_params(m):
    return 3 * m["d"] * m["f"]


def scheme_costs(m, union_size=None, c_shuf=1.0, batch=1):
    """Per-token, per-layer costs. `batch` = tokens sharing one pass over the weights (concurrent requests)."""
    E, k, d, f, sh = m["E"], m["k"], m["d"], m["f"], m["shared"]
    P = expert_params(m)
    cmp = routing_cost(m)
    out = {}
    nl_sparse = (k + sh) * f
    # rd_B: weight bytes read per token (int8 public weights; one pass over the weights serves the whole batch)
    out["leaky"] = dict(lin_mac=(k + sh) * P, rd_B=(k + sh) * P, nl=nl_sparse, cmp=cmp, wire_B=0.0,
                        leaks="k expert ids per token")
    out["dense"] = dict(lin_mac=(E + sh) * P, rd_B=(E + sh) * P / batch, nl=(E + sh) * f, cmp=cmp,
                        wire_B=E * d * C["reshare_B"], leaks="nothing")
    sel = k * 2 * f            # selected gate and up rows, one reshare per element
    scatter = E * f            # selected hidden rows back to expert slots
    out["dlsn"] = dict(lin_mac=(E + sh) * P + k * E * 2 * f, rd_B=(E + sh) * P / batch, nl=nl_sparse, cmp=cmp,
                       wire_B=(sel + scatter) * C["reshare_B"], leaks="nothing")
    # ORAM: shelter of s slots, epoch = s / k tokens (k accesses per token); choose s minimising wire per token.
    best = None
    for s in range(k, E + 1):   # a shelter larger than the table is a linear scan of the table
        epoch_tokens = s / (k * batch)
        shuffle_B = c_shuf * E * P * C["elem_B"] / epoch_tokens / batch
        # per access: read one slot (opened tag, free) and scan the shelter; apply k + s secret-weight blocks with
        # RSS products: t (in + out) elements resharded per product
        rss_prod_B = (k + s) * ((d + 2 * f) + (f + d)) * C["reshare_B"]
        w = shuffle_B + rss_prod_B + sel * C["reshare_B"]
        if best is None or w < best[0]:
            best = (w, s, shuffle_B, rss_prod_B)
    w, s, shuffle_B, rss_B = best
    # fetched weights are replicated Fp61 shares: two 8-byte shares per parameter at each custodian
    out["oram"] = dict(lin_mac=(k + s + sh) * P, rd_B=(k + s + sh) * P * 2 * C["elem_B"], nl=nl_sparse, cmp=cmp, wire_B=w, shelter=s,
                       epoch_tokens=s / k, shuffle_B=shuffle_B, leaks="nothing (with an oblivious PRF for tags)")
    # PIR: DPF keys are ~log E * 16 B each (negligible); the k answers must be resharded into RSS.
    out["pir"] = dict(lin_mac=k * E * P / 8.0 + (k + sh) * P, rd_B=E * P / batch, nl=nl_sparse, cmp=cmp,
                      wire_B=k * P * C["reshare_B"] + k * 16 * math.ceil(math.log2(E)), leaks="nothing")
    if union_size is not None:
        # the union U is opened, each token's routing inside U stays secret: dlsn restricted to the U experts
        out["union"] = dict(lin_mac=(union_size + sh) * P + k * union_size * 2 * f, rd_B=(union_size + sh) * P / batch,
                            nl=nl_sparse, cmp=cmp, wire_B=(sel + union_size * f) * C["reshare_B"],
                            leaks=f"union of {batch} tokens' expert sets per step")
    return out


def to_time(c, link_bps, mac_rate, mem_bw):
    wire = c["wire_B"] / (link_bps / 8)
    lin = max(c["lin_mac"] / mac_rate, c["rd_B"] / mem_bw)
    gates = (c["nl"] + c["cmp"]) * C["nl_s"]
    gate_B = (c["nl"] + c["cmp"]) * C["nl_B"]
    return dict(wire_s=wire, lin_s=lin, gate_s=gates, gate_B=gate_B, total_s=wire + lin + gates,
                total_B=c["wire_B"] + gate_B)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--union", default=None, help="JSON from moe_routing_analysis.py with measured union sizes")
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    union = json.load(open(args.union)) if args.union else {}
    report = {"constants": C, "models": {}}
    for name, m in MODELS.items():
        rows = {}
        for batch in (1, 8, 32):
            us = None
            u = union.get("union_mean", {}).get(str(batch)) if name == "sarvam-30b" else None
            if u is not None:
                us = u
            sc = scheme_costs(m, union_size=us, batch=batch)
            for link in (1e9, 10e9, 100e9):
                for dev, rate, bw in (("cpu", C["mac_cpu"], C["mem_cpu"]), ("gpu", C["mac_gpu"], C["mem_gpu"])):
                    for s, c in sc.items():
                        t = to_time(c, link, rate, bw)
                        rows[f"T{batch}/{link/1e9:g}G/{dev}/{s}"] = {**{kk: v for kk, v in c.items()}, **t}
        report["models"][name] = dict(config=m, expert_params=expert_params(m), rows=rows)
        print(f"\n== {name}  E={m['E']} k={m['k']} |expert|={expert_params(m)/1e6:.2f}M params")
        print(f"{'case':28s} {'wire MB':>9s} {'gate MB':>9s} {'lin ms':>9s} {'gate ms':>9s} {'wire ms':>9s} {'total ms':>9s}")
        for key, r in rows.items():
            if "/10G/" in key and ("T1/" in key or "T32/" in key):
                print(f"{key:28s} {r['wire_B']/1e6:9.2f} {r['gate_B']/1e6:9.2f} {r['lin_s']*1e3:9.2f} "
                      f"{r['gate_s']*1e3:9.2f} {r['wire_s']*1e3:9.2f} {r['total_s']*1e3:9.2f}")
        o = scheme_costs(m)["oram"]
        print(f"oram best shelter s={o['shelter']} epoch={o['epoch_tokens']:.2f} tokens, "
              f"shuffle {o['shuffle_B']/1e6:.1f} MB/token/layer at c_shuf=1")
    if args.out:
        with open(args.out, "w") as f:
            json.dump(report, f, indent=1)


if __name__ == "__main__":
    main()
