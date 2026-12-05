#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR MIT
"""Speedup of tree speculation over plain decode on the dark paths: measured tokens per pass tau(B) combined
with measured pass cost cost(B).

    speedup(B) = tau(B) * cost(1) / cost(B)        (plain decode makes one token per cost(1))

cost(B), per path:
* hook: the llama.cpp Dark-PoUW hook's mean ms per matmul call by row count T, from the final MTP run
  (validation/results/bonsai27b_mtp_dark_gpu.json, runs dark_ar_pad16 and dark_mtp_pad16). T = 2 calls are
  excluded (they mix in the 248k-wide head). Least-squares line over T = 1, 4, 13, 14; extrapolated past 14.
* lpn: LPN-masked delegation online time (miner + online rest), gate|up + down, T = 1, 4, 16, 48
  (notes/explore-dark-inference.md section 4, validation/results/lpn_delegate_bench_epyc_milan.json);
  piecewise linear, extrapolated past 48 with the last slope.
* 3pc: fully dark layer, `--mode a`, from the T sweep (res_t*.json): per-pass online ms fitted as a + b T, rounds
  per pass R (constant in T). Deployed on a network with round trip `rtt` and per-custodian bandwidth `bw`, a pass
  costs R rtt + max(a + b T, bytes(T) / bw). Taking the max (perfect overlap of compute and transfer) favours the
  tree.
"""
import argparse
import glob
import json


def lsq(xs, ys):
    n = len(xs)
    mx, my = sum(xs) / n, sum(ys) / n
    b = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    return my - b * mx, b


def piecewise(pts):
    pts = sorted(pts)

    def f(t):
        for (x0, y0), (x1, y1) in zip(pts, pts[1:]):
            if t <= x1:
                return y0 + (y1 - y0) * (t - x0) / (x1 - x0)
        (x0, y0), (x1, y1) = pts[-2], pts[-1]
        return y1 + (y1 - y0) * (t - x1) / (x1 - x0)

    return f


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--accept", nargs="+", required=True, help="spec_tree_acceptance.py JSON files")
    ap.add_argument("--sweep", required=True, help="glob of bonsai27b_full_layer0_3proc --json results over --t")
    ap.add_argument("--hook", default="validation/results/bonsai27b_mtp_dark_gpu.json")
    ap.add_argument("--json", required=True)
    a = ap.parse_args()

    h = json.load(open(a.hook))["runs"]
    pts = []
    for r in ["dark_ar_pad16", "dark_mtp_pad16"]:
        for T, s in h[r]["hook_stats"]["by_tokens"].items():
            if int(T) != 2 and s["calls"] >= 100:
                pts.append((int(T), s["ms"]["total"] / s["calls"]))
    ha, hb = lsq([p[0] for p in pts], [p[1] for p in pts])
    hook = lambda T: ha + hb * T

    lpn_pts = [(1, 8.8 + 0.3 + 6.0 + 0.5), (4, 12.3 + 1.4 + 8.9 + 2.4), (16, 31.1 + 3.4 + 20.2 + 6.9),
               (48, 79.0 + 8.4 + 48.9 + 19.3)]
    lpn = piecewise(lpn_pts)

    sw = {}
    for f in glob.glob(a.sweep):
        d = json.load(open(f))
        m = d["modes"][0]
        c = m["custodians"][0]
        rounds = sum(s.get("rounds", 0) for s in c["stages"].values())
        sent = max(sum(p["sent"] for p in cc["peer_bytes"]) for cc in m["custodians"])
        sw.setdefault(d["tokens"], []).append((m["online_wall_ms"], rounds, sent))
    Ts = sorted(sw)
    med = lambda v: sorted(v)[len(v) // 2]
    ms = [med([x[0] for x in sw[t]]) for t in Ts]
    R = med([x[1] for t in Ts for x in sw[t]])
    by = [med([x[2] for x in sw[t]]) for t in Ts]
    pa, pb = lsq(Ts, ms)
    ba, bb = lsq(Ts, by)
    print(f"3pc sweep: T {Ts}; online ms {[round(x) for x in ms]}; fit {pa:.0f} + {pb:.0f} T ms; rounds/pass {R}; "
          f"max custodian sent {bb / 1e6:.0f} MB/token + {ba / 1e6:.0f} MB")
    print(f"hook fit: {ha:.1f} + {hb:.2f} T ms per call (points {pts})")

    def p3(rtt_ms, bw_MBps):
        return lambda T: R * rtt_ms + max(pa + pb * T, (ba + bb * T) / 1e6 / bw_MBps * 1e3)

    regimes = {"hook": hook, "lpn": lpn, "3pc_local": p3(0.0, 1e12)}
    for rtt in [1, 10, 50]:
        for bw in [125, 1250]:
            regimes[f"3pc_rtt{rtt}ms_{bw}MBps"] = p3(rtt, bw)

    out = {"hook_fit": [ha, hb], "lpn_points": lpn_pts, "sweep": {"T": Ts, "online_ms": ms, "rounds": R,
           "fit_ms": [pa, pb], "fit_bytes": [ba, bb]}, "models": []}
    for fa in a.accept:
        acc = json.load(open(fa))
        rows = acc["rows"]
        print(f"\n== {acc['target']} <- {acc['drafter']} ({acc['prompts']} prompts x {acc['gen']} tokens)")
        hdr = "B".rjust(5) + "  tau_tree  tau_chain  " + "  ".join(k.rjust(22) for k in regimes)
        print(hdr)
        res = []
        for r in rows:
            B = r["B"]
            line = {"B": B, "tau_tree": r["tau_tree_heldout"], "tau_chain": r["tau_chain"]}
            cells = []
            for k, f in regimes.items():
                # a pass verifies B draft tokens plus the token the pass is conditioned on
                st = r["tau_tree_heldout"] * f(1) / f(B + 1)
                sc = r["tau_chain"] * f(1) / f(min(B, acc["depth"]) + 1)
                line[k] = {"tree": st, "chain": sc}
                cells.append(f"{st:6.2f} (chain {sc:5.2f})".rjust(22))
            res.append(line)
            print(f"{B:5d}  {r['tau_tree_heldout']:8.3f}  {r['tau_chain']:9.3f}  " + "  ".join(cells))
        out["models"].append({"target": acc["target"], "drafter": acc["drafter"], "rows": res})
    json.dump(out, open(a.json, "w"), indent=1)


if __name__ == "__main__":
    main()
