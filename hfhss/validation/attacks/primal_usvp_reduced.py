#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR MIT
"""Primal uSVP attacks at reduced dimension on current and historical distributions.

For each distribution and dimension `n` (modulus `q` near `2^10`, chosen so the predicted block size lands in
the range fplll reaches), the script samples planted LWE instances `b = A s + e (mod q)` with `s` and `e`
drawn from the distributions listed below, builds the scaled Kannan embedding at the `m` that minimises
the estimator's GSA prediction, and runs progressive BKZ 2.0 (one call of `max_loops` tours per block size,
block sizes 3, 4, 5, ...). After each block size it checks whether `+-(e, s, 1)` is a row of the basis. The
block size at which it first is is the measured success block size; the estimator's prediction for the same
`(n, m, q, sigma_s, sigma_e)` is `concrete_lattice_estimator.usvp_ok_gsa`, the criterion every shipped row's
primal number comes from.

The deployed Tier-1 sampler now draws unfiltered uniform ternary secret and error shares.
Its estimates are recorded by concrete_lattice_estimator.py. Labels with historical_ reproduce the older fixtures.

Distributions:
  tmhss       s uniform ternary (`sample_subring_secret`), e = bit - bit (`connector_traced`)
  historical_tier1_2c    s one retired Tier-1 share: P(+-1) = 1/9 each (former sampler), with the L1 filter
              `400 <= ||s||_1 <= 570` of 2304 mapped to the same standard-score window at dimension n;
              e one custodian's noise, P(+-1) = 1/8 each (`encrypt_3custodian_shares_with`)
  historical_tier1_1c    s, e sums of two such shares
  cmlwe_2c    s one compact-MLWE share, P(+-1) = 1/6 each (`CompactMlweKeyShare::keygen`); e with P(+-1) = 1/8 each
  cmlwe_1c    sums of two such shares

Runs on a build box (fpylll in a venv); the Mac is not the place for it.

    python primal_usvp_reduced.py --dists tmhss,historical_tier1_2c --ns 100,110,120 --trials 5 --jobs 14 --out OUT.jsonl
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import random
import sys
import time
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import concrete_lattice_estimator as E  # noqa: E402

TERN = {-1: 1 / 3, 0: 1 / 3, 1: 1 / 3}
BITDIFF = {-1: 1 / 4, 0: 1 / 2, 1: 1 / 4}
T1_SHARE = {-1: 1 / 9, 0: 7 / 9, 1: 1 / 9}
CM_SHARE = {-1: 1 / 6, 0: 2 / 3, 1: 1 / 6}
NOISE_P = {-1: 1 / 8, 0: 3 / 4, 1: 1 / 8}

# Historical Tier-1 share filter: ||s_p||_1 ~ Bin(2304, 2/9), kept in [400, 570].
_T1_MEAN = 2304 * 2 / 9
_T1_SD = math.sqrt(2304 * (2 / 9) * (7 / 9))
T1_Z = ((400 - _T1_MEAN) / _T1_SD, (570 - _T1_MEAN) / _T1_SD)


def draw(pmf: dict, rng: random.Random) -> int:
    u = rng.random()
    acc = 0.0
    for v, p in pmf.items():
        acc += p
        if u < acc:
            return v
    return v


def t1_share(n: int, rng: random.Random) -> list[int]:
    mean, sd = n * 2 / 9, math.sqrt(n * (2 / 9) * (7 / 9))
    lo, hi = mean + T1_Z[0] * sd, mean + T1_Z[1] * sd
    while True:
        s = [draw(T1_SHARE, rng) for _ in range(n)]
        l1 = sum(abs(x) for x in s)
        if lo <= l1 <= hi:
            return s


def add(a: list[int], b: list[int]) -> list[int]:
    return [x + y for x, y in zip(a, b)]


def sample(dist: str, n: int, m: int, rng: random.Random) -> tuple[list[int], list[int]]:
    if dist == "tmhss":
        return [draw(TERN, rng) for _ in range(n)], [draw(BITDIFF, rng) for _ in range(m)]
    if dist == "historical_tier1_2c":
        return t1_share(n, rng), [draw(NOISE_P, rng) for _ in range(m)]
    if dist == "historical_tier1_1c":
        return add(t1_share(n, rng), t1_share(n, rng)), [draw(NOISE_P, rng) + draw(NOISE_P, rng) for _ in range(m)]
    if dist == "cmlwe_2c":
        return [draw(CM_SHARE, rng) for _ in range(n)], [draw(NOISE_P, rng) for _ in range(m)]
    if dist == "cmlwe_1c":
        return ([draw(CM_SHARE, rng) + draw(CM_SHARE, rng) for _ in range(n)],
                [draw(NOISE_P, rng) + draw(NOISE_P, rng) for _ in range(m)])
    raise ValueError(dist)


# Model variances (what the estimator charges for the shipped row).
MODEL_VAR = {
    "tmhss": (2 / 3, 1 / 2),
    "historical_tier1_2c": (2 / 9, 1 / 4),
    "historical_tier1_1c": (4 / 9, 1 / 2),
    "cmlwe_2c": (1 / 3, 1 / 4),
    "cmlwe_1c": (2 / 3, 1 / 2),
}


def is_prime(x: int) -> bool:
    return x > 1 and all(x % d for d in range(2, int(x ** 0.5) + 1))


def predict(n: int, q: int, dist: str, bmax: int = 160) -> tuple[int, int] | None:
    """(beta, m) minimising the estimator's GSA uSVP criterion."""
    vs, ve = MODEL_VAR[dist]
    lq, ss, se = math.log(q), math.sqrt(vs), math.sqrt(ve)
    best = None
    for m in range(max(10, n // 4), 3 * n, 2):
        for b in range(2, min(n + m + 1, bmax)):
            if E.usvp_ok_gsa(n, m, lq, ss, se, b):
                if best is None or b < best[0]:
                    best = (b, m)
                break
    return best


def run_one(task: dict) -> dict:
    """One instance. A `ReductionError` (GSO precision lost) is rerun once from scratch in MPFR at
    `--mpfr-bits`; the row records the float type that produced it and the first error."""
    import traceback

    from fpylll import FPLLL
    from fpylll.util import ReductionError

    try:
        return _run_one(task)
    except ReductionError as exc:
        first = f"{type(exc).__name__}: {exc}"
    except Exception as exc:  # reported per task, never swallowed: the row records the failure
        return dict(task, beta=None, seconds=None, error=f"{type(exc).__name__}: {exc}", tb=traceback.format_exc())
    FPLLL.set_precision(task["mpfr_bits"])
    try:
        out = _run_one(dict(task, float_type="mpfr"))
        out.update(first_error=first)
        return out
    except Exception as exc:
        return dict(task, float_type="mpfr", beta=None, seconds=None, first_error=first,
                    error=f"{type(exc).__name__}: {exc}", tb=traceback.format_exc())


def _run_one(task: dict) -> dict:
    from fpylll import BKZ, GSO, LLL, IntegerMatrix
    from fpylll.algorithms.bkz2 import BKZReduction

    dist, n, q, m, seed, bmax, tours = (task[k] for k in ("dist", "n", "q", "m", "seed", "bmax", "tours"))
    strategies = task["strategies"] or BKZ.DEFAULT_STRATEGY
    rng = random.Random(seed)
    s, e = sample(dist, n, m, rng)
    A = [[rng.randrange(q) for _ in range(n)] for _ in range(m)]
    b = [(sum(A[i][j] * s[j] for j in range(n)) + e[i]) % q for i in range(m)]
    vs, ve = MODEL_VAR[dist]
    # Scale error coordinates by w_e and secret coordinates by w_s so both have stdev ~ 4 sigma_s sigma_e.
    w_e = max(1, round(4 * math.sqrt(vs)))
    w_s = max(1, round(4 * math.sqrt(ve)))
    emb = max(1, round(4 * math.sqrt(vs * ve)))
    d = m + n + 1
    B = [[0] * d for _ in range(d)]
    for i in range(m):
        B[i][i] = q * w_e
    for j in range(n):
        for i in range(m):
            B[m + j][i] = (-A[i][j] % q) * w_e
        B[m + j][m + j] = w_s
    for i in range(m):
        B[d - 1][i] = b[i] * w_e
    B[d - 1][d - 1] = emb
    # target: last row + sum_j s_j row_{m+j} + q-row combination = (e w_e, s w_s, emb)
    target = [x * w_e for x in e] + [x * w_s for x in s] + [emb]
    neg = [-x for x in target]
    A_int = IntegerMatrix.from_matrix(B)
    # Doubles lose the GSO at d ~ 250 with these entry sizes ("infinite loop in babai"); `--float-type`.
    M = GSO.Mat(A_int, float_type=task["float_type"])
    lll = LLL.Reduction(M)
    t0 = time.time()
    lll()

    def found() -> bool:
        for i in range(A_int.nrows):
            r = list(A_int[i])
            if r == target or r == neg:
                return True
        return False

    out = dict(task, s_l1=sum(abs(x) for x in s), s_sq=sum(x * x for x in s), e_sq=sum(x * x for x in e),
               w_e=w_e, w_s=w_s, emb=emb)
    if found():
        out.update(beta=2, seconds=time.time() - t0)
        return out
    bkz = BKZReduction(lll)
    for beta in range(3, bmax + 1):
        par = BKZ.Param(block_size=beta, strategies=strategies, max_loops=tours,
                        flags=BKZ.AUTO_ABORT | BKZ.MAX_LOOPS | BKZ.GH_BND)
        bkz(par)
        if found():
            out.update(beta=beta, seconds=time.time() - t0)
            return out
    out.update(beta=None, seconds=time.time() - t0)
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dists", default="tmhss,historical_tier1_2c,historical_tier1_1c,cmlwe_2c,cmlwe_1c")
    ap.add_argument("--ns", default="100,110,120")
    ap.add_argument("--q", type=int, default=1021)
    ap.add_argument("--trials", type=int, default=5)
    ap.add_argument("--tours", type=int, default=2)
    ap.add_argument("--bmax", type=int, default=70)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--out", required=True)
    ap.add_argument("--predict-only", action="store_true")
    ap.add_argument("--float-type", default="long double")
    ap.add_argument("--mpfr-bits", type=int, default=100)
    ap.add_argument("--strategies", default="", help="fplll strategies JSON (pip wheels do not ship one)")
    a = ap.parse_args()
    assert is_prime(a.q)
    done = set()
    if os.path.exists(a.out):
        for line in open(a.out):
            r = json.loads(line)
            if not r.get("error"):
                done.add((r["dist"], r["n"], r["q"], r["trial"], r["tours"]))
    tasks = []
    # dimension-major: every distribution at a dimension before the next, larger one
    for n in (int(x) for x in a.ns.split(",")):
        for dist in a.dists.split(","):
            pr = predict(n, a.q, dist)
            if pr is None:
                print(f"{dist} n={n}: no prediction below bmax", file=sys.stderr)
                continue
            beta_pred, m = pr
            print(f"{dist} n={n} q={a.q} m={m} predicted beta={beta_pred}", file=sys.stderr)
            for t in range(a.trials):
                if (dist, n, a.q, t, a.tours) in done:
                    continue
                tasks.append(dict(dist=dist, n=n, q=a.q, m=m, beta_pred=beta_pred, seed=int.from_bytes(hashlib.sha256(f"{dist}/{n}/{a.q}/{t}".encode()).digest()[:4], "little"),
                                  trial=t, bmax=a.bmax, tours=a.tours, strategies=a.strategies, float_type=a.float_type,
                                  mpfr_bits=a.mpfr_bits))
    if a.predict_only:
        return
    import fpylll  # noqa: F401  (cysignals must initialise in the main thread)
    with open(a.out, "a") as f, Pool(a.jobs) as pool:
        for r in pool.imap_unordered(run_one, tasks):
            f.write(json.dumps(r) + "\n")
            f.flush()
            print(json.dumps({k: r.get(k) for k in ("dist", "n", "trial", "beta_pred", "beta", "seconds", "error")}), file=sys.stderr)


if __name__ == "__main__":
    main()
