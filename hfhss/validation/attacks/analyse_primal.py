#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR MIT
"""Summarise `primal_usvp_reduced.py` runs against two predictions.

* `beta_pred` (recorded by the harness): the estimator's `usvp_ok_gsa` on the model lattice with diagonal
  `(q, sigma_e / sigma_s, sigma_e)`, the criterion every shipped primal number comes from.
Dimensions where the harness had no prediction below its `bmax` produce no rows and do not appear.

* `beta_pred_lattice` (computed here): the same GSA test on the basis the harness actually reduced, with its
  integer weights `(q w_e, w_s, emb)` and the target's expected norm
  `sqrt(m (w_e sigma_e)^2 + n (w_s sigma_s)^2 + emb^2)`.

For each (distribution, n, tours) it reports the measured block sizes, their median and the gap to both
predictions, and a least-squares line `median - beta_pred = a + b beta_pred` over points with
`beta_pred >= 25` (below that BKZ success is dominated by luck and LLL), per tour count.

    python analyse_primal.py RUNS.jsonl [RUNS.jsonl ...] --out SUMMARY.json
"""
from __future__ import annotations

import argparse
import collections
import json
import math
import os
import statistics
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
sys.path.insert(0, HERE)
import concrete_lattice_estimator as E  # noqa: E402
from primal_usvp_reduced import MODEL_VAR  # noqa: E402


def lattice_ok(n: int, m: int, q: int, vs: float, ve: float, w_e: int, w_s: int, emb: int, beta: int) -> bool:
    d = n + m + 1
    if beta > d:
        return False
    log_vol = m * math.log(q * w_e) + n * math.log(w_s) + math.log(emb)
    target = math.sqrt(m * w_e * w_e * ve + n * w_s * w_s * vs + emb * emb)
    lhs = math.log(target) + 0.5 * math.log(beta / d)
    rhs = (2 * beta - d) * math.log(E.delta_0(beta)) + log_vol / d
    return lhs <= rhs


def first_beta(ok, hi: int = 400) -> int | None:
    return next((b for b in range(2, hi) if ok(b)), None)


def fit(points: list[tuple[float, float]]) -> dict | None:
    if len(points) < 2:
        return None
    xs, ys = zip(*points)
    mx, my = statistics.fmean(xs), statistics.fmean(ys)
    sxx = sum((x - mx) ** 2 for x in xs)
    b = sum((x - mx) * (y - my) for x, y in points) / sxx if sxx else 0.0
    return dict(intercept=my - b * mx, slope=b, points=len(points))


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("runs", nargs="+")
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    rows = [json.loads(line) for f in a.runs for line in open(f)]
    ok_rows = [r for r in rows if not r.get("error") and r.get("beta") is not None]
    failed = [dict(dist=r["dist"], n=r["n"], trial=r["trial"], tours=r["tours"], error=r["error"])
              for r in rows if r.get("error")]
    # ran to --bmax without the target appearing: the attack failed, the run did not
    not_found = [dict(dist=r["dist"], n=r["n"], trial=r["trial"], tours=r["tours"], bmax=r["bmax"])
                 for r in rows if not r.get("error") and r.get("beta") is None]
    groups = collections.defaultdict(list)
    for r in ok_rows:
        groups[(r["dist"], r["n"], r["tours"])].append(r)
    cells = []
    for (dist, n, tours), rs in sorted(groups.items()):
        r0 = rs[0]
        vs, ve = MODEL_VAR[dist]
        bl = first_beta(lambda b: lattice_ok(n, r0["m"], r0["q"], vs, ve, r0["w_e"], r0["w_s"], r0["emb"], b))
        betas = sorted(r["beta"] for r in rs)
        med = statistics.median(betas)
        cells.append(dict(dist=dist, n=n, q=r0["q"], m=r0["m"], tours=tours, trials=len(rs), betas=betas,
                          median=med, beta_pred=r0["beta_pred"], beta_pred_lattice=bl,
                          gap=med - r0["beta_pred"], gap_lattice=None if bl is None else med - bl,
                          float_types=sorted({r.get("float_type", "?") for r in rs})))
    fits = {}
    for tours in sorted({c["tours"] for c in cells}):
        for key, pred in (("model", "beta_pred"), ("lattice", "beta_pred_lattice")):
            pts = [(c[pred], c["median"]) for c in cells if c["tours"] == tours and c[pred] and c[pred] >= 25]
            f = fit([(x, y - x) for x, y in pts])
            fits[f"tours{tours}_{key}"] = f
    out = dict(cells=cells, fits=fits, failed=failed, not_found_within_bmax=not_found,
               note="gap = median measured success block size minus prediction; negative means the attack "
                    "succeeded earlier than the criterion predicts")
    with open(a.out, "w") as f:
        json.dump(out, f, indent=1)
    for c in cells:
        print(f"{c['dist']:9s} n={c['n']} t={c['tours']} pred={c['beta_pred']:3d} lat={c['beta_pred_lattice']} "
              f"median={c['median']:5.1f} gap={c['gap']:+5.1f} betas={c['betas']}")
    print(json.dumps(fits, indent=1))
    print(f"failed (errors): {len(failed)}; not found within bmax: {len(not_found)}")


if __name__ == "__main__":
    main()
