#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR MIT
"""Differential of the Lean lattice bounds against the Python estimator. Regression gate only.

The Lean side is the source of truth: the numbers are read from the theorem statements in
`lean/Hfhss/ConcreteSecurity/Shipped/**/*.lean` (which the Lean build checks), not from the certificate
generator. For every row and cost model this recomputes the three attack costs with
`spikes/compact_mlwe_lwe_estimate.py` (plain-LWE rows) or `validation/concrete_lattice_estimator.py`
(ring rows: GSA primal, dual, ordered dual hybrid with the orbit credit) and requires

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
sys.path.insert(0, HERE)
import concrete_lattice_estimator as val  # noqa: E402
from lattice_bound_certificates import PLANES_FIXED, PLANES_LOW_BITS  # noqa: E402

LEAN_DIR = os.path.join(HERE, "..", "lean", "Hfhss", "ConcreteSecurity", "Shipped")
SIEVE = {"spikeClassical": 0.292, "spikeQuantum": 0.265}
# Largest accepted Python - Lean, in bits (primal: in block sizes). The estimator scans even block
# sizes and integer lattice dimensions on a grid of sample counts; the Lean bounds cover every block
# size and dimension, which accounts for the dual gap (up to about 0.4 bits).
GAP = {"primal_beta": 2, "dual": 0.45, "hybrid_classical": 2.6, "hybrid_quantum": 5.4}
SLACK = 0.06  # estimator float noise and its 0.1-bit reporting
# Ring rows (`validation/concrete_lattice_estimator.py`, GSA primal; its m grid has nine points).
RING_COEFF = {"validationClassical": val.CLASSICAL, "validationQuantum": val.QUANTUM}
RING_GAP = {"primal_beta": 2, "dual": 0.4, "hybrid_classical": 5.2, "hybrid_quantum": 8.2}
# Every shipped row and model: 13 plain-LWE rows and 7 ring rows, two cost models each. A run over all
# rows that finds a different number fails, so a moved or renamed file cannot empty the gate.
EXPECTED_PAIRS = 40


def lean_files():
    return sorted(glob.glob(os.path.join(LEAN_DIR, "**", "*.lean"), recursive=True))


def lean_rows():
    params, views, rows = {}, {}, []
    for path in lean_files():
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


def lean_ring_rows():
    params, weights, rows = {}, {}, []
    for path in lean_files():
        text = open(path).read()
        for m in re.finditer(r"def (\w+)\.params : LweParams := ⟨(\d+), (\d+), (\d+), (\d+), (\d+), (\d+)⟩", text):
            params[m.group(1)] = tuple(int(x) for x in m.groups()[1:])
        for m in re.finditer(r"def (\w+)\.weights : List Nat := \[([0-9, ]+)\]", text):
            weights[m.group(1)] = [int(x) for x in m.group(2).split(",")]
        for m in re.finditer(r"theorem (\w+)\.(classical|quantum) :\s+RowBoundAut \1\.params (\w+) (\d+) \1\.weights "
                             r"(\d+) \((\d+), (\d+)\) \((\d+), (\d+)\)", text):
            row, tag, model, aut, x, dn, dd, hn, hd = m.groups()
            rows.append(dict(row=row, tag=tag, model=model, aut=int(aut), primal_beta=int(x),
                             dual=int(dn) / int(dd), hybrid=int(hn) / int(hd)))
    for r in rows:
        n, q, a, b, c, d = params[r["row"]]
        r.update(n=n, q=q, var_s=a / b, var_e=c / d, weights=weights[r["row"]])
    return rows


def ring_oracle(r):
    w = r["weights"]
    c, tot = (len(w) - 1) // 2, sum(w)
    sec = dict(pmf={i - c: x / tot for i, x in enumerate(w)}, var=r["var_s"])
    logq, ss, se = math.log(r["q"]), math.sqrt(r["var_s"]), math.sqrt(r["var_e"])
    coeff = RING_COEFF[r["model"]]
    quantum = r["tag"] == "quantum"
    return dict(
        primal_beta=val.primal_usvp(r["n"], logq, ss, se, use_cn11=False)["beta_gsa"],
        dual=val.dual_attack(r["n"], logq, ss, se, coeff)["bits"],
        hybrid=val.ordered_dual_hybrid(r["n"], logq, sec, se, coeff, math.log2(r["aut"]), None,
                                       quantum_search=quantum)["bits"])


_ORACLE = {}


def oracle(n, q, honest):
    key = (n, q, honest)
    if key not in _ORACLE:
        _ORACLE[key] = est.estimate(n, q, est.SAMPLE_CAP_DEFAULT, honest)
    return _ORACLE[key]


def primal_hybrid_bounds(rows):
    """Compare the two certified guessing bounds against the estimator's BKZ grid."""
    path = os.path.join(LEAN_DIR, "PrimalHybridRows.lean")
    text = open(path).read()
    statements = re.findall(r"theorem (\w+)\.(classical|quantum)\.ph : PrimalHybridBound \1\.params (\w+) \1\.weights \((\d+), (\d+)\)", text)
    if len(statements) != 2:
        raise ValueError("expected two PrimalHybridBound statements")
    out = []
    for name, tag, model, num, den in statements:
        row = next(r for r in rows if r["row"] == name and r["tag"] == tag)
        pmf, ss, se = est.view(row["honest"])
        rate = -math.log2(max(pmf.values())) / (2 if tag == "quantum" else 1)
        best, guess = math.inf, 0
        while guess < row["n"] and guess * rate < best:
            beta = est.primal_usvp(row["n"] - guess, row["q"], est.SAMPLE_CAP_DEFAULT, ss, se)["beta"]
            best = min(best, guess * rate + SIEVE[model] * beta)
            guess += 1
        bound = int(num) / int(den)
        out.append(dict(row=name, model=tag, lean_bits=bound, python_bits=best))
    return out


def profile_estimates():
    """Parameter checks for shipped profiles without a matching lattice-bound theorem."""
    root = os.path.dirname(HERE)
    def source(file):
        return open(os.path.join(root, "crates", "dark-pouw", "src", file)).read()
    out = []
    base = source("private_finetune.rs")
    for body in re.findall(r"\(Self::Everyday80, (?:1|_)\) => BaseSecurityParams \{(.*?)\n            \}", base, re.S):
        def entry(field):
            return int(re.search(rf"{field}: (\d+)", body).group(1))
        primes = (251, 241, 239, 233, 229)[:entry("n_planes")]
        cap = 1 << int(re.search(r"sample_cap: 1 << (\d+)", body).group(1))
        # Two independent honest shares in the one-corrupt view.
        result = est.estimate(entry("d_lwe"), math.prod(primes), cap, 2)
        out.append(dict(profile="Everyday80", n=entry("d_lwe"), primes=list(primes),
                        primal_beta=result["primal"]["beta"], certified=False))
    single = source("single_server_fhe.rs")
    for name, kind, body in re.findall(r"pub fn (standard128_\w+)\(\) -> Self \{\s+Self::(Standard128\w+) \{ ([^}]+) \}", single):
        params = {k: int(v) for k, v in re.findall(r"(\w+): (\d+)", body)}
        n = params.get("ring_n", 1024)
        step = 254 * n
        candidate = ((1 << 30) - 1) // step * step + 1
        primes = []
        while len(primes) < params["l_data"] + params["l_special"]:
            if all(candidate % i for i in range(3, math.isqrt(candidate) + 1, 2)):
                primes.append(candidate)
            candidate -= step
        beta = val.primal_usvp(18*n, math.log(math.prod(primes)), math.sqrt(2/3), math.sqrt(1/2), False)["beta_gsa"]
        out.append(dict(profile=name, n=18*n, primes=primes, primal_beta=beta, certified=False))
    if len(out) != 6:
        raise ValueError("expected two Everyday80 plane profiles and four single-server constructors")
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--row", nargs="+", default=None)
    args = ap.parse_args()
    rows = [r for r in lean_rows() if args.row is None or r["row"] in args.row]
    bad, out = [], []
    print(f"{'row':20s} {'model':9s} | {'primal beta':>17s} | {'dual bits':>17s} | {'hybrid bits':>17s}")
    print(f"{'':20s} {'':9s} | {'Lean':>8s} {'Python':>8s} | {'Lean':>8s} {'Python':>8s} | {'Lean':>8s} {'Python':>8s}")
    for r in rows:
        o = oracle(r["n"], r["q"], r["honest"])
        if not (abs(o["sigma_s"] ** 2 - r["var_s"]) < 1e-12 and abs(o["sigma_e"] ** 2 - r["var_e"]) < 1e-12):
            sys.exit(f"{r['row']}: the estimator's variances differ from the Lean row's")
        quantum = r["tag"] == "quantum"
        py_beta = o["primal"]["beta"]
        py_dual = o["dual"]["quantum" if quantum else "classical"]
        py_hyb = (o["hybrid_q"] if quantum else o["hybrid"])["bits"]
        gap_h = GAP["hybrid_quantum" if quantum else "hybrid_classical"]
        # rows the generator proves at a fixed threshold (PLANES_FIXED, at PLANES_LOW_BITS), not at their optimum
        fixed = r["row"] in PLANES_FIXED
        if fixed and not (r["dual"] == r["hybrid"] == float(PLANES_LOW_BITS)):
            bad.append(f"{r['row']}.{r['tag']}: a fixed-threshold row is not stated at {PLANES_LOW_BITS} bits")
        tight = not fixed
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
                        stated_at_fixed_threshold=not tight))
    for r in [r for r in lean_ring_rows() if args.row is None or r["row"] in args.row]:
        o = ring_oracle(r)
        gap_h = RING_GAP["hybrid_quantum" if r["tag"] == "quantum" else "hybrid_classical"]
        checks = [
            ("primal", r["primal_beta"] <= o["primal_beta"], o["primal_beta"] - r["primal_beta"] <= RING_GAP["primal_beta"]),
            ("dual", r["dual"] <= o["dual"] + SLACK, o["dual"] - r["dual"] <= RING_GAP["dual"]),
            ("hybrid", r["hybrid"] <= o["hybrid"] + SLACK, o["hybrid"] - r["hybrid"] <= gap_h),
        ]
        for name, le, gap in checks:
            if not le:
                bad.append(f"{r['row']}.{r['tag']}: Lean {name} bound exceeds the Python estimate")
            if not gap:
                bad.append(f"{r['row']}.{r['tag']}: {name} gap between Python and Lean is larger than recorded")
        print(f"{r['row']:20s} {r['tag']:9s} | {r['primal_beta']:8d} {o['primal_beta']:8d} | {r['dual']:8.1f} {o['dual']:8.1f} | "
              f"{r['hybrid']:8.1f} {o['hybrid']:8.1f}")
        rows.append(r)
        out.append(dict(row=r["row"], model=r["tag"], n=r["n"], log2_q=math.log2(r["q"]), aut=r["aut"],
                        lean=dict(primal_beta=r["primal_beta"], dual_bits=r["dual"], hybrid_bits=r["hybrid"]),
                        python=dict(primal_beta=o["primal_beta"], dual_bits=o["dual"], hybrid_bits=o["hybrid"]),
                        estimator="validation/concrete_lattice_estimator.py (GSA primal)"))
    pairs = {(r["row"], r["tag"]) for r in rows}
    if args.row is None and (len(pairs) != EXPECTED_PAIRS or len(rows) != len(pairs)):
        bad.append(f"found {len(rows)} row/model statements ({len(pairs)} distinct) in the Lean files, "
                   f"expected {EXPECTED_PAIRS}")
    if not rows:
        bad.append("no row/model pair checked")
    if args.row is None:
        ph = primal_hybrid_bounds(rows)
        for record in ph:
            gap = record["python_bits"] - record["lean_bits"]
            if not -SLACK <= gap <= 2:
                bad.append(f"{record['row']}.{record['model']}: primal hybrid gap {gap}")
        profiles = profile_estimates()
        with open(os.path.join(HERE, "results", "lean_concrete_security_diff.json"), "w") as fh:
            json.dump(dict(gap_limits=GAP, ring_gap_limits=RING_GAP, rows=out, primal_hybrid=ph, estimated_profiles=profiles, failures=bad), fh, indent=1)
            fh.write("\n")
    for b in bad:
        print("FAIL", b)
    print("differential:", "FAIL" if bad else "ok", f"({len(rows)} row/model pairs)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
