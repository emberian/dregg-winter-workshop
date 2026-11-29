#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR MIT
"""Differential of the Lean lattice bounds against the Python estimator. Regression gate only.

The Lean side is the source of truth: the numbers are read from the theorem statements in
`lean/Hfhss/ConcreteSecurity/Shipped/*.lean` (which the Lean build checks), not from the certificate
generator. For every row and cost model this recomputes the three attack costs with
`spikes/compact_mlwe_lwe_estimate.py` and requires

  * Lean <= Python (the Lean statement is a lower bound over every choice of the attack's free
    parameters; the estimator minimises over a grid of them), up to the estimator's float noise, and
  * Python - Lean within a recorded gap, so that a loosened certificate or a changed estimator shows.

The hybrid gap is the price of bounding every candidate list through the collision entropy of one
coordinate instead of enumerating the probability-ordered list on a grid of success probabilities.

Usage: python3 validation/lean_concrete_security_diff.py [--row NAME ...]
Writes `validation/results/lean_concrete_security_diff.json`.
"""

import argparse
import glob
import json
import math
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "spikes"))
import compact_mlwe_lwe_estimate as est  # noqa: E402

LEAN_DIR = os.path.join(HERE, "..", "lean", "Hfhss", "ConcreteSecurity", "Shipped")
SIEVE = {"spikeClassical": 0.292, "spikeQuantum": 0.265}
# Largest accepted Python - Lean, in bits (primal: in block sizes).
GAP = {"primal_beta": 2, "dual": 0.25, "hybrid_classical": 2.6, "hybrid_quantum": 5.4}
SLACK = 0.06  # estimator float noise and its 0.1-bit reporting


def lean_rows():
    params, views, rows = {}, {}, []
    for path in sorted(glob.glob(os.path.join(LEAN_DIR, "*.lean"))):
        text = open(path).read()
        for m in re.finditer(r"def (\w+)\.params : LweParams := ⟨(\d+), (\d+), (\d+), (\d+), (\d+), (\d+)⟩", text):
            params[m.group(1)] = tuple(int(x) for x in m.groups()[1:])
        for m in re.finditer(r"theorem (\w+)\.view : Views\.ViewOK \1\.params \1\.weights (\d+)", text):
            views[m.group(1)] = int(m.group(2))
        for m in re.finditer(r"theorem (\w+)\.(classical|quantum) :\s+RowBound \1\.params (\w+) \1\.weights (\d+) "
                             r"\((\d+), (\d+)\) \((\d+), (\d+)\)", text):
            row, tag, model, x, dn, dd, hn, hd = m.groups()
            rows.append(dict(row=row, tag=tag, model=model, primal_beta=int(x),
                             dual=int(dn) / int(dd), hybrid=int(hn) / int(hd)))
    for r in rows:
        n, q, a, b, c, d = params[r["row"]]
        r.update(n=n, q=q, var_s=a / b, var_e=c / d, honest=views[r["row"]])
    return rows


_ORACLE = {}


def oracle(n, q, honest):
    key = (n, q, honest)
    if key not in _ORACLE:
        _ORACLE[key] = est.estimate(n, q, est.SAMPLE_CAP_DEFAULT, honest)
    return _ORACLE[key]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--row", nargs="*", default=None)
    args = ap.parse_args()
    rows = [r for r in lean_rows() if args.row is None or r["row"] in args.row]
    if not rows:
        print("no Lean rows found", file=sys.stderr)
        return 1
    bad, out = [], []
    print(f"{'row':20s} {'model':9s} | {'primal beta':>17s} | {'dual bits':>17s} | {'hybrid bits':>17s}")
    print(f"{'':20s} {'':9s} | {'Lean':>8s} {'Python':>8s} | {'Lean':>8s} {'Python':>8s} | {'Lean':>8s} {'Python':>8s}")
    for r in rows:
        o = oracle(r["n"], r["q"], r["honest"])
        assert abs(o["sigma_s"] ** 2 - r["var_s"]) < 1e-12 and abs(o["sigma_e"] ** 2 - r["var_e"]) < 1e-12, r["row"]
        quantum = r["tag"] == "quantum"
        py_beta = o["primal"]["beta"]
        py_dual = o["dual"]["quantum" if quantum else "classical"]
        py_hyb = (o["hybrid_q"] if quantum else o["hybrid"])["bits"]
        gap_h = GAP["hybrid_quantum" if quantum else "hybrid_classical"]
        tight = not (r["dual"] == 128.0 and r["hybrid"] == 128.0)  # rows stated only at the 128-bit target
        checks = [
            ("primal", r["primal_beta"] <= py_beta, (not tight) or py_beta - r["primal_beta"] <= GAP["primal_beta"]),
            ("dual", r["dual"] <= py_dual + SLACK, (not tight) or py_dual - r["dual"] <= GAP["dual"]),
            ("hybrid", r["hybrid"] <= py_hyb + SLACK, (not tight) or py_hyb - r["hybrid"] <= gap_h),
        ]
        for name, le, gap in checks:
            if not le:
                bad.append(f"{r['row']}.{r['tag']}: Lean {name} bound exceeds the Python estimate")
            if not gap:
                bad.append(f"{r['row']}.{r['tag']}: {name} gap between Python and Lean is larger than recorded")
        print(f"{r['row']:20s} {r['tag']:9s} | {r['primal_beta']:8d} {py_beta:8d} | {r['dual']:8.1f} {py_dual:8.1f} | "
              f"{r['hybrid']:8.1f} {py_hyb:8.1f}")
        out.append(dict(row=r["row"], model=r["tag"], n=r["n"], log2_q=math.log2(r["q"]), honest_shares=r["honest"],
                        lean=dict(primal_beta=r["primal_beta"], dual_bits=r["dual"], hybrid_bits=r["hybrid"]),
                        python=dict(primal_beta=py_beta, dual_bits=py_dual, hybrid_bits=py_hyb),
                        stated_at_target_only=not tight))
    if args.row is None:
        with open(os.path.join(HERE, "results", "lean_concrete_security_diff.json"), "w") as fh:
            json.dump(dict(gap_limits=GAP, rows=out, failures=bad), fh, indent=1)
            fh.write("\n")
    for b in bad:
        print("FAIL", b)
    print("differential:", "FAIL" if bad else "ok", f"({len(rows)} row/model pairs)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
