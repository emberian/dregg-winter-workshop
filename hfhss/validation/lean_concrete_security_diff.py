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

It also parses the live Rust profile definitions (`bonsai_ternary_pouw.rs`, `private_finetune.rs`,
`c127_ctct_lora.rs`, `single_server_fhe.rs`) and requires EVERY shipped parameter set to have a
matching proved `RowBound` / `RowBoundAut` theorem in `ConcreteSecurity/Shipped/`.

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
SIEVE = {"spikeClassical": 0.292, "spikeQuantum": 0.265, "spikeQuantum257": 0.257}
GAP = {"primal_beta": 2, "dual": 0.45, "hybrid_classical": 3.5, "hybrid_quantum": 7.5}
SLACK = 0.06  # estimator float noise and its 0.1-bit reporting
RING_COEFF = {"validationClassical": val.CLASSICAL, "validationQuantum": val.QUANTUM}
RING_GAP = {"primal_beta": 2, "dual": 0.4, "hybrid_classical": 5.2, "hybrid_quantum": 8.2}
# Every shipped row and model: 16 plain-LWE rows and 13 ring rows, two cost models each, and the three
# `Everyday80` rows once more under `spikeQuantum257`.
EXPECTED_PAIRS = 61
EXPECTED_PH = 13
TAGS = r"(classical|quantum257|quantum)"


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
        for m in re.finditer(r"theorem (\w+)\." + TAGS + r" :\s+RowBound \1\.params (\w+) \1\.weights (\d+) "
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
    """Compare the ten certified guessing bounds against the estimator's BKZ grid."""
    path = os.path.join(LEAN_DIR, "PrimalHybridRows.lean")
    text = open(path).read()
    statements = re.findall(r"theorem (\w+)\." + TAGS + r"\.ph : PrimalHybridBound \1\.params (\w+) \1\.weights \((\d+), (\d+)\)", text)
    if len(statements) != EXPECTED_PH:
        raise ValueError(f"expected {EXPECTED_PH} PrimalHybridBound statements, found {len(statements)}")
    out = []
    for name, tag, model, num, den in statements:
        row = next(r for r in rows if r["row"] == name and r["tag"] == tag)
        pmf, ss, se = est.view(row["honest"])
        rate = -math.log2(max(pmf.values())) / (1 if tag == "classical" else 2)
        best, guess = math.inf, 0
        while guess < row["n"] and guess * rate < best:
            beta = est.primal_usvp(row["n"] - guess, row["q"], est.SAMPLE_CAP_DEFAULT, ss, se)["beta"]
            best = min(best, guess * rate + SIEVE[model] * beta)
            guess += 1
        bound = int(num) / int(den)
        out.append(dict(row=name, model=tag, lean_bits=bound, python_bits=best))
    return out


def rns30_primes(n, count):
    step = 254 * n
    candidate = ((1 << 30) - 1) // step * step + 1
    primes = []
    while len(primes) < count:
        if all(candidate % i for i in range(3, math.isqrt(candidate) + 1, 2)):
            primes.append(candidate)
        candidate -= step
    return primes


def certified_rust_profiles(rows, bad):
    """Verify every shipped Rust parameter profile has an exact matching Lean certificate in `rows`."""
    root = os.path.dirname(HERE)
    def source(file):
        return open(os.path.join(root, "crates", "dark-pouw", "src", file)).read()

    by_nq = {}
    for r in rows:
        if r["tag"] == "classical":
            by_nq.setdefault((r["n"], r["q"]), []).append(r)

    out = []
    base = source("private_finetune.rs")
    for prof, body in re.findall(r"\(Self::(Standard128|Everyday80), (?:1|_)\) => BaseSecurityParams \{(.*?)\n            \}", base, re.S):
        n_planes = int(re.search(r"n_planes: (\d+)", body).group(1))
        d_lwe = int(re.search(r"d_lwe: (\d+)", body).group(1))
        primes = (251, 241, 239, 233, 229, 227)[:n_planes]
        q = math.prod(primes)
        matches = [r for r in by_nq.get((d_lwe, q), []) if r.get("honest") == 2]
        if not matches:
            bad.append(f"private_finetune::{prof} ({n_planes} planes, d_lwe={d_lwe}): missing Lean RowBound certificate")
        out.append(dict(profile=f"private_finetune::{prof}_planes{n_planes}", n=d_lwe, primes=list(primes),
                        lean_row=matches[0]["row"] if matches else None,
                        primal_beta=matches[0]["primal_beta"] if matches else None,
                        certified=bool(matches)))

    # Each `private_finetune.rs` security figure is the Lean lower bound of its row, to the 0.1 bit it is printed at.
    ph_text = open(os.path.join(LEAN_DIR, "PrimalHybridRows.lean")).read()
    ph_bits = {(n, t): int(a) / int(b) for n, t, _, a, b in re.findall(
        r"theorem (\w+)\." + TAGS + r"\.ph : PrimalHybridBound \1\.params (\w+) \1\.weights \((\d+), (\d+)\)", ph_text)}
    for (prof, body), rec in zip(re.findall(
            r"\(Self::(Standard128|Everyday80), (?:1|_)\) => BaseSecurityParams \{(.*?)\n            \}", base, re.S), out):
        if not rec["certified"]:
            continue
        for tag, field in (("classical", "core_svp_classical_bits"), ("quantum", "core_svp_quantum_bits")):
            lean = next(r for r in rows if r["row"] == rec["lean_row"] and r["tag"] == tag)
            bound = min([SIEVE[lean["model"]] * lean["primal_beta"], lean["dual"], lean["hybrid"]]
                        + ([ph_bits[(rec["lean_row"], tag)]] if (rec["lean_row"], tag) in ph_bits else []))
            stated = float(re.search(field + r": ([0-9.]+)", body).group(1))
            rec[field] = dict(rust=stated, lean_lower_bound=bound)
            if stated > bound + 1e-9 or bound - stated >= 0.1:
                bad.append(f"private_finetune::{prof} ({rec['lean_row']}): {field} = {stated} is not the Lean bound {bound}")
        beta = int(re.search(r"bkz_beta: (\d+)", body).group(1))
        if beta != rec["primal_beta"]:
            bad.append(f"private_finetune::{prof} ({rec['lean_row']}): bkz_beta = {beta}, Lean proves {rec['primal_beta']}")

    # Everyday80 6-plane (`Q6`, `d_lwe = 1792`)
    q6 = 251 * 241 * 239 * 233 * 229 * 227
    m_ev6 = [r for r in by_nq.get((1792, q6), []) if r.get("honest") == 2]
    if not m_ev6:
        bad.append("Everyday80 6-plane (d_lwe=1792): missing Lean RowBound certificate")
    out.append(dict(profile="Everyday80_planes6", n=1792, primes=[251, 241, 239, 233, 229, 227],
                    lean_row=m_ev6[0]["row"] if m_ev6 else None,
                    primal_beta=m_ev6[0]["primal_beta"] if m_ev6 else None,
                    certified=bool(m_ev6)))

    # FheLoraSecurityParams (`fhe30_lora_params` Standard128 & Everyday80, and `fhe54_lora_params`)
    for prof, ring_n in [("Standard128", 512), ("Everyday80", 256)]:
        ps = rns30_primes(ring_n, 4)
        q = math.prod(ps)
        matches = by_nq.get((18 * ring_n, q), [])
        if not matches:
            bad.append(f"fhe30_lora_params({prof}, ring_n={ring_n}): missing Lean RowBoundAut certificate")
        out.append(dict(profile=f"fhe30_lora_{prof}", n=18 * ring_n, primes=ps,
                        lean_row=matches[0]["row"] if matches else None,
                        primal_beta=matches[0]["primal_beta"] if matches else None,
                        certified=bool(matches)))

    rns54 = [18_014_398_506_876_929, 18_014_398_492_311_553, 18_014_398_489_710_593]
    m54 = by_nq.get((18 * 512, math.prod(rns54)), [])
    if not m54:
        bad.append("fhe54_lora_params (ring_n=512): missing Lean RowBoundAut certificate")
    out.append(dict(profile="fhe54_lora_Standard128", n=18 * 512, primes=rns54,
                    lean_row=m54[0]["row"] if m54 else None,
                    primal_beta=m54[0]["primal_beta"] if m54 else None,
                    certified=bool(m54)))

    # SingleServerProfile constructors & production cap
    single = source("single_server_fhe.rs")
    ss_ctors = re.findall(r"pub fn (standard128_\w+)\(\) -> Self \{\s+Self::(Fast30|Flooded60) \{ ([^}]+) \}", single)
    if len(ss_ctors) != 3 or len(re.findall(r"pub fn standard128_\w+\(\) -> Self", single)) != 3:
        raise ValueError(f"expected three single-server constructors, found {len(ss_ctors)}")
    for name, _, body in ss_ctors:
        params = {k: int(v) for k, v in re.findall(r"(\w+): (\d+)", body)}
        ring_n = params["ring_n"]
        ps = rns30_primes(ring_n, params["l_data"] + params["l_special"])
        matches = by_nq.get((18 * ring_n, math.prod(ps)), [])
        if not matches:
            bad.append(f"SingleServerProfile::{name} (ring_n={ring_n}, {len(ps)} primes): missing Lean RowBoundAut certificate")
        out.append(dict(profile=name, n=18 * ring_n, primes=ps,
                        lean_row=matches[0]["row"] if matches else None,
                        primal_beta=matches[0]["primal_beta"] if matches else None,
                        certified=bool(matches)))

    # Also check the `is_production_secure()` caps: 11 primes at ring_n = 1024, 21 at ring_n = 2048
    caps = {int(n): int(c) for n, c in re.findall(r"pub const MAX_PRODUCTION_PRIMES_N(\d+): usize = (\d+);", single)}
    if caps != {1024: 11, 2048: 21}:
        raise ValueError(f"unexpected single-server production caps {caps}")
    for ring_n, cap in caps.items():
        ps = rns30_primes(ring_n, cap)
        m = by_nq.get((18 * ring_n, math.prod(ps)), [])
        if not m:
            bad.append(f"SingleServerProfile::is_production_secure (ring_n={ring_n}, {cap} primes): missing Lean RowBoundAut certificate")
        out.append(dict(profile=f"single_server_production_cap_n{ring_n}_p{cap}", n=18 * ring_n, primes=ps,
                        lean_row=m[0]["row"] if m else None,
                        primal_beta=m[0]["primal_beta"] if m else None,
                        certified=bool(m)))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--row", nargs="+", default=None)
    args = ap.parse_args()
    rows = [r for r in lean_rows() if args.row is None or r["row"] in args.row]
    bad, out = [], []
    print(f"{'row':22s} {'model':9s} | {'primal beta':>17s} | {'dual bits':>17s} | {'hybrid bits':>17s}")
    print(f"{'':22s} {'':9s} | {'Lean':>8s} {'Python':>8s} | {'Lean':>8s} {'Python':>8s} | {'Lean':>8s} {'Python':>8s}")
    for r in rows:
        o = oracle(r["n"], r["q"], r["honest"])
        if not (abs(o["sigma_s"] ** 2 - r["var_s"]) < 1e-12 and abs(o["sigma_e"] ** 2 - r["var_e"]) < 1e-12):
            sys.exit(f"{r['row']}: the estimator's variances differ from the Lean row's")
        quantum = r["tag"] != "classical"
        py_beta = o["primal"]["beta"]
        py_dual = o["dual"]["quantum" if quantum else "classical"]
        py_hyb = (o["hybrid_q"] if quantum else o["hybrid"])["bits"]
        if SIEVE[r["model"]] not in (0.292, 0.265):
            # The estimator's quantum line is 0.265 beta; restate it at this model's exponent.
            py_dual = o["dual"]["classical"] - (0.292 - SIEVE[r["model"]]) * o["dual"]["beta"]
            py_hyb = est.dual_hybrid(r["n"], r["q"], est.SAMPLE_CAP_DEFAULT, o["pmf"], o["sigma_s"], o["sigma_e"],
                                     quantum=True, quantum_sieve=SIEVE[r["model"]])["bits"]
        gap_h = GAP["hybrid_quantum" if quantum else "hybrid_classical"]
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
                bad.append(f"{r['row']}.{r['tag']}: {name} gap between Python ({py_hyb if name=='hybrid' else py_dual if name=='dual' else py_beta}) and Lean ({r[name if name!='primal' else 'primal_beta']}) is larger than recorded")
        print(f"{r['row']:22s} {r['tag']:10s} | {r['primal_beta']:8d} {py_beta:8d} | {r['dual']:8.1f} {py_dual:8.1f} | "
              f"{r['hybrid']:8.1f} {py_hyb:8.1f}")
        s = SIEVE[r["model"]]
        out.append(dict(row=r["row"], model=r["tag"], cost_model=r["model"], sieve_exponent=s,
                        n=r["n"], log2_q=math.log2(r["q"]), honest_shares=r["honest"],
                        lean=dict(primal_beta=r["primal_beta"], primal_bits=round(s * r["primal_beta"], 3),
                                  dual_bits=r["dual"], hybrid_bits=r["hybrid"],
                                  min_bits=min(s * r["primal_beta"], r["dual"], r["hybrid"])),
                        python=dict(primal_beta=py_beta, primal_bits=round(s * py_beta, 3), dual_bits=py_dual,
                                    hybrid_bits=py_hyb, min_bits=min(s * py_beta, py_dual, py_hyb)),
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
        print(f"{r['row']:22s} {r['tag']:9s} | {r['primal_beta']:8d} {o['primal_beta']:8d} | {r['dual']:8.1f} {o['dual']:8.1f} | "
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
        profiles = certified_rust_profiles(rows, bad)
        with open(os.path.join(HERE, "results", "lean_concrete_security_diff.json"), "w") as fh:
            json.dump(dict(gap_limits=GAP, ring_gap_limits=RING_GAP, rows=out, primal_hybrid=ph,
                           certified_profiles=profiles, failures=bad), fh, indent=1)
            fh.write("\n")
    for b in bad:
        print("FAIL", b)
    print("differential:", "FAIL" if bad else "ok", f"({len(rows)} row/model pairs)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
