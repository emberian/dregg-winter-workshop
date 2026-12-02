"""One cost model for oblivious MoE in the three-custodian setting (probe-moe lane, notes/probe-moe-routing.md).

Per token and per MoE layer, it prices ways to evaluate a routed MoE block on a secret-shared activation `x`, public
expert weights, routing computed in 3PC:

  leaky    route in 3PC, open the k expert ids, evaluate only those experts (the reference; it leaks the routing)
  dense    evaluate every expert, SwiGLU included, weight the outputs by the secret gate vector
  dlsn     dense linear, sparse nonlinear: `x` is converted to replicated shares, every expert's gate/up
           pre-activations `G` (E x 2f) follow locally (public weights), the secret one-hot `O` (k x E) picks the k
           selected rows (`O G`, an rss_matmul-shaped product with `O` as the activation and `G` as the replicated
           operand), SwiGLU runs on those k rows, the weighted rows `wH` are scattered back to expert slots
           (`O^T (wH)`, `O^T` replicated as the weight operand, `wH` forwarded) and the down projection is local over
           all experts
  oram     idea (a): square-root ORAM over expert weight blocks; each epoch all E blocks are reshuffled in 3PC
           (c_shuf full passes of the table over the wire), each token reads k slots and scans the s-slot shelter;
           the fetched (secret-shared) blocks are applied with secret-weight products. The shelter size is chosen
           per link and device to minimise total time
  pir_dpf  idea (b), first half, as proposed: 3-server DPF-PIR; the answer is an additive sharing of the block,
           which must be resharded (k |expert| elements) before it can multiply a replicated-shared activation
  pir_rss  the variant that avoids that reshare (from review): a replicated-shared one-hot query gives every
           custodian replicated shares of the selected block locally (`W_c = sum_e b_{c,e} W_e`), k E |expert|
           local MACs per token, then k secret-weight products
  union    idea (b), second half: the union U of the expert sets of T concurrent requests is opened; each token's
           choice inside U stays secret, so this is dlsn over |U| experts

Units, per custodian, per token, per MoE layer:
  wire_B   bytes sent by the scheme's own products and conversions (8 B per Fp61 element, as rss.rs and auth3
           send them). The batched Freivalds / MAC-check traffic is left out of every scheme alike.
  lin_mac  local value multiply-accumulates (each also costs a MAC-share or second-replica GEMM, folded into the rates)
  rd_B     weight bytes read from memory (int8 public weights; one pass serves the batch)
  nl       SwiGLU elements (spline gate, truncations, Beaver product); cmp: routing gates, priced as one spline each

Measured constants (validation/results/bonsai27b_3proc_epyc_milan_dealer_native.json, Bonsai 27B layer 0, 48 tokens,
8 threads per custodian, one EPYC box over UnixStream):
  SwiGLU element: silu_mlp 14,684 ms, 454.6 MB online + 635.0 MB offline sent by custodian 0, 48 x 17,408
    elements -> 17.6 us and 1,304 B per element.
  local projection: linear_mlp_gate_up 1,690 ms for 48 x 5,120 x 34,816 value MACs (value and MAC shares both
    multiplied) -> 5.1 GMAC/s on CPU.
Modelled from a measurement: GPU 0.875e12 value-MAC/s. gemm_i8.comp ran 1.4e13 byte products/s on the RX 6750 XT
  (notes/gpu-fhe-rx6750xt.md); an Fp61 share times an int8 weight is 8 byte products, and each value MAC also needs
  its MAC-share (or second replica) MAC.
Modelled: weight reads at 432 GB/s (GPU, resident), 25 GB/s (GPU, streamed over PCIe) or 100 GB/s (CPU); the
link (1, 10, 100, 400 Gbit/s).
"""

import argparse
import json
import math

MODELS = {
    # d: dimension the expert reads and writes; f: expert d_ff; E routed experts, top-k, shared experts, MoE layers
    "sarvam-30b": dict(d=4096, f=1024, E=128, k=6, shared=1, layers=18),
    "hy4-flash": dict(d=1536, f=1536, E=512, k=16, shared=1, layers=41),
}

C = dict(
    nl_B=1304.0, nl_s=17.6e-6,           # per SwiGLU element (measured)
    mac_cpu=5.1e9, mac_gpu=0.875e12,     # value-MAC/s (CPU measured, GPU modelled from a measured kernel rate)
    mem_cpu=100e9, mem_gpu=432e9,        # weight-read bandwidth, B/s (modelled / card spec)
    mem_pcie=25e9,                       # weights streamed from host memory when they do not fit the card (modelled)
    elem_B=8.0,                          # one Fp61 element on the wire
)
# gpu: the layer's weights resident in VRAM; gpu_pcie: streamed over PCIe each pass (Sarvam's 29 GB and Hy4-flash's
# 149 GB of int8 experts do not fit a 12 GB card)
DEVICES = {"cpu": ("mac_cpu", "mem_cpu"), "gpu": ("mac_gpu", "mem_gpu"), "gpu_pcie": ("mac_gpu", "mem_pcie")}
LINKS = (1e9, 10e9, 100e9, 400e9)


def routing_gates(m):
    """E sigmoid gates, then k rounds of a tournament max over E scores (E - 1 comparisons each)."""
    return m["E"] + m["k"] * (m["E"] - 1)


def expert_params(m):
    return 3 * m["d"] * m["f"]


def secret_weight_product_elems(m):
    """rss_matmul traffic t (in + out) for one token through one expert: gate/up (d -> 2f), down (f -> d)."""
    return (m["d"] + 2 * m["f"]) + (m["f"] + m["d"])


def dlsn_elems(m, n_exp):
    """dlsn over n_exp experts: x to replicated (d), one-hot to replicated for the scatter (k n_exp), selection
    O G with O as activation (k (n_exp + 2f)), scatter with wH forwarded (k f) and n_exp f outputs authenticated."""
    d, f, k = m["d"], m["f"], m["k"]
    return d + k * n_exp + k * (n_exp + 2 * f) + k * f + n_exp * f


def scheme_costs(m, batch=1, union_size=None):
    """Device- and link-independent costs of every scheme except oram (see oram_best)."""
    E, k, d, f, sh = m["E"], m["k"], m["d"], m["f"], m["shared"]
    P = expert_params(m)
    gates = routing_gates(m)
    nl = (k + sh) * f
    eb = C["elem_B"]
    out = {}
    out["leaky"] = dict(lin_mac=(k + sh) * P, rd_B=(k + sh) * P, nl=nl, cmp=gates, wire_B=0.0,
                        leaks="the k expert ids of every token")
    out["dense"] = dict(lin_mac=(E + sh) * P, rd_B=(E + sh) * P / batch, nl=(E + sh) * f, cmp=gates,
                        wire_B=(E * d + E * d) * eb, leaks="nothing")
    out["dlsn"] = dict(lin_mac=(E + sh) * P + 3 * k * E * 2 * f + 3 * E * k * f, rd_B=(E + sh) * P / batch,
                       nl=nl, cmp=gates, wire_B=dlsn_elems(m, E) * eb, leaks="nothing")
    out["pir_dpf"] = dict(lin_mac=k * E * P + (k + sh) * P, rd_B=E * P / batch, nl=nl, cmp=gates,
                          wire_B=(k * P + k * secret_weight_product_elems(m)) * eb, leaks="nothing")
    out["pir_rss"] = dict(lin_mac=2 * k * E * P + 2 * k * P + sh * P, rd_B=E * P / batch, nl=nl, cmp=gates,
                          wire_B=(k * E + k * secret_weight_product_elems(m)) * eb, leaks="nothing")
    if union_size is not None:
        U = union_size
        out["union"] = dict(lin_mac=(U + sh) * P + 3 * k * U * 2 * f + 3 * U * k * f, rd_B=(U + sh) * P / batch,
                            nl=nl, cmp=gates, wire_B=dlsn_elems(m, U) * eb,
                            leaks=f"the union of {batch} tokens' expert sets, per step")
    return out


def to_time(c, link_bps, dev):
    rate, bw = (C[x] for x in DEVICES[dev])
    wire = c["wire_B"] / (link_bps / 8)
    lin = max(c["lin_mac"] / rate, c["rd_B"] / bw)
    gates = (c["nl"] + c["cmp"]) * C["nl_s"]
    gate_B = (c["nl"] + c["cmp"]) * C["nl_B"]
    return dict(wire_s=wire, lin_s=lin, gate_s=gates, gate_B=gate_B, total_s=wire + lin + gates,
                total_B=c["wire_B"] + gate_B)


def oram_costs(m, s, c_shuf):
    """Square-root ORAM with an s-slot shelter. k accesses per token fill the shelter in s / k tokens; each
    reshuffle sends at least c_shuf copies of the shared table. Fetched blocks are two 8-byte replicas per
    parameter at each custodian."""
    E, k, f, sh = m["E"], m["k"], m["f"], m["shared"]
    P = expert_params(m)
    eb = C["elem_B"]
    shuffle_B = c_shuf * E * P * eb * k / s
    prod_B = (k + s) * secret_weight_product_elems(m) * eb
    sel_B = k * (k + s + 2 * f) * eb  # pick the k real rows among the k + s evaluated blocks
    return dict(lin_mac=2 * (k + s) * P + sh * P, rd_B=(k + s) * P * 2 * eb + sh * P, nl=(k + sh) * f,
                cmp=routing_gates(m), wire_B=shuffle_B + prod_B + sel_B, shuffle_B=shuffle_B, shelter=s,
                epoch_tokens=s / k, c_shuf=c_shuf, leaks="nothing (slot tags from an oblivious PRF)")


def oram_best(m, link_bps, dev, c_shuf):
    """Shelter size minimising total time for this link and device (a shelter of E slots scans the table)."""
    best = None
    for s in range(1, m["E"] + 1):
        c = oram_costs(m, s, c_shuf)
        t = to_time(c, link_bps, dev)
        if best is None or t["total_s"] < best[1]["total_s"]:
            best = (c, t)
    return best


def table(union=None):
    report = {"constants": C, "models": {}}
    for name, m in MODELS.items():
        rows = {}
        for batch in (1, 8, 32):
            us = (union or {}).get(name, {}).get(str(batch))
            sc = scheme_costs(m, batch=batch, union_size=us)
            for link in LINKS:
                for dev in DEVICES:
                    for s, c in sc.items():
                        rows[f"T{batch}/{link / 1e9:g}G/{dev}/{s}"] = {**c, **to_time(c, link, dev)}
                    for cs in (1.0, 3.0):
                        c, t = oram_best(m, link, dev, cs)
                        rows[f"T{batch}/{link / 1e9:g}G/{dev}/oram_c{cs:g}"] = {**c, **t}
        report["models"][name] = dict(config=m, expert_params=expert_params(m), routing_gates=routing_gates(m),
                                      rows=rows)
    return report


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--union", default=None,
                    help="JSON {model: {batch: mean union size}} from moe_routing_analysis.py")
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    union = json.load(open(args.union)) if args.union else None
    rep = table(union)
    for name, r in rep["models"].items():
        m = r["config"]
        print(f"\n== {name}  E={m['E']} k={m['k']} |expert|={r['expert_params'] / 1e6:.2f}M  "
              f"routing gates {r['routing_gates']}")
        print(f"{'case':26s} {'wire MB':>9s} {'gate MB':>8s} {'lin ms':>8s} {'gate ms':>8s} {'wire ms':>8s} "
              f"{'total ms':>9s}  extra")
        for key, x in r["rows"].items():
            if key.startswith("T1/") and ("/10G/" in key or "/100G/" in key or "/400G/" in key):
                extra = f"s={x['shelter']} epoch={x['epoch_tokens']:.1f} tok" if "oram" in key else ""
                print(f"{key:26s} {x['wire_B'] / 1e6:9.2f} {x['gate_B'] / 1e6:8.2f} {x['lin_s'] * 1e3:8.2f} "
                      f"{x['gate_s'] * 1e3:8.2f} {x['wire_s'] * 1e3:8.2f} {x['total_s'] * 1e3:9.1f}  {extra}")
    if args.out:
        with open(args.out, "w") as f:
            json.dump(rep, f, indent=1)


if __name__ == "__main__":
    main()
