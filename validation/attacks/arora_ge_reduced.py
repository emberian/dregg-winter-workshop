#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR MIT
"""Arora-Ge linearisation run at reduced dimension on the shipped error distributions.

An error with support `{-k, ..., k}` satisfies `prod_{c=-k..k} (e - c) = 0`, a degree-`D = 2k + 1` polynomial.
With known plaintext, `e = b - <a, s>`, so each sample gives one degree-`D` equation in `s`. Linearising
(one unknown per monomial of degree `<= D`) turns `M = C(n + D, D)` samples into a linear system mod `q`
whose solution contains `s` in its degree-1 block. This is the attack the estimator's `arora_ge` row
charges (`log2 C(n + D, D)` samples, `M^omega` time).

The script samples planted instances with `s` and `e` drawn as the shipped samplers draw them (same
distribution table as `primal_usvp_reduced.py`), builds the linearised system from `M + extra` samples,
solves it mod the prime `q` by Gaussian elimination, and records whether `s` is recovered, the rank, and
how many samples were needed. It also records the failure with fewer samples than monomials, which is the
quantity a per-key sample cap acts on.

    python arora_ge_reduced.py --dists tmhss,tier1_2c --ns 6,8,10,12 --q 1021 --out OUT.jsonl
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from primal_usvp_reduced import sample  # noqa: E402

# Error support half-width per view (sum of `honest` per-party errors, each in {-1, 0, 1}).
SUPPORT_K = {"tmhss": 1, "tier1_2c": 1, "tier1_1c": 2, "cmlwe_2c": 1, "cmlwe_1c": 2}


def monomials(n: int, deg: int) -> list[tuple[int, ...]]:
    """All multisets of variable indices of size <= deg (index tuples, sorted)."""
    out = [()]
    for d in range(1, deg + 1):
        out += list(itertools.combinations_with_replacement(range(n), d))
    return out


def poly_mul_linear(p: dict, lin: dict, q: int) -> dict:
    """p * lin, polynomials as {sorted index tuple: coeff}."""
    out: dict = {}
    for m1, c1 in p.items():
        for m2, c2 in lin.items():
            m = tuple(sorted(m1 + m2))
            out[m] = (out.get(m, 0) + c1 * c2) % q
    return out


def equation(a: list[int], b: int, k: int, q: int) -> dict:
    """prod_{c=-k..k} (b - <a, s> - c) as a polynomial in s."""
    p = {(): 1}
    for c in range(-k, k + 1):
        lin = {(): (b - c) % q}
        for j, aj in enumerate(a):
            if aj:
                lin[(j,)] = (-aj) % q
        p = poly_mul_linear(p, lin, q)
    return p


def solve_mod(rows: list[list[int]], rhs: list[int], q: int) -> tuple[int, list[int] | None]:
    """Gaussian elimination mod prime q. Returns (rank, unique solution or None)."""
    ncols = len(rows[0])
    A = [r[:] + [v] for r, v in zip(rows, rhs)]
    piv_cols = []
    r = 0
    for c in range(ncols):
        pr = next((i for i in range(r, len(A)) if A[i][c] % q), None)
        if pr is None:
            continue
        A[r], A[pr] = A[pr], A[r]
        inv = pow(A[r][c], q - 2, q)
        A[r] = [(x * inv) % q for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [(x - f * y) % q for x, y in zip(A[i], A[r])]
        piv_cols.append(c)
        r += 1
        if r == len(A):
            break
    if r < ncols:
        return r, None
    return r, [A[i][ncols] for i in range(ncols)]


def run(dist: str, n: int, q: int, extra: int, frac: float, seed: int) -> dict:
    rng = random.Random(seed)
    k = SUPPORT_K[dist]
    deg = 2 * k + 1
    mons = monomials(n, deg)
    idx = {m: i for i, m in enumerate(mons)}
    nm = len(mons)
    m = max(1, int(frac * nm)) + extra
    s, e = sample(dist, n, m, rng)
    rows, rhs = [], []
    t0 = time.time()
    for i in range(m):
        a = [rng.randrange(q) for _ in range(n)]
        b = (sum(x * y for x, y in zip(a, s)) + e[i]) % q
        p = equation(a, b, k, q)
        row = [0] * (nm - 1)
        for mono, c in p.items():
            if mono:
                row[idx[mono] - 1] = c
        rows.append(row)
        rhs.append((-p.get((), 0)) % q)
    rank, sol = solve_mod(rows, rhs, q)
    rec = None
    if sol is not None:
        lin = [sol[idx[(j,)] - 1] for j in range(n)]
        rec = [x if x <= q // 2 else x - q for x in lin]
    return dict(dist=dist, n=n, q=q, degree=deg, monomials=nm - 1, samples=m, frac=frac, rank=rank,
                recovered=(rec == s), solved=sol is not None, seconds=time.time() - t0,
                log2_monomials_formula=math.log2(math.comb(n + deg, deg)))


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dists", default="tmhss,tier1_2c,tier1_1c,cmlwe_2c,cmlwe_1c")
    ap.add_argument("--ns", default="6,8,10")
    ap.add_argument("--q", type=int, default=1021)
    ap.add_argument("--trials", type=int, default=3)
    ap.add_argument("--fracs", default="0.9,1.0")
    ap.add_argument("--extra", type=int, default=8)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    with open(a.out, "a") as f:
        for dist in a.dists.split(","):
            for n in (int(x) for x in a.ns.split(",")):
                for frac in (float(x) for x in a.fracs.split(",")):
                    for t in range(a.trials):
                        seed = int.from_bytes(hashlib.sha256(f"ag/{dist}/{n}/{frac}/{t}".encode()).digest()[:4], "little")
                        r = run(dist, n, a.q, a.extra if frac >= 1.0 else 0, frac, seed)
                        r["trial"] = t
                        f.write(json.dumps(r) + "\n")
                        f.flush()
                        print(json.dumps(r), file=sys.stderr)


if __name__ == "__main__":
    main()
