#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR MIT
"""Security of the 1-limb gap-rich uplift ingress (`crates/dark-pouw/src/partial_uplift.rs`).

The ingress ciphertext is `b = -a s + Delta m + e (mod q_0)` with `a` uniform in `R_sub = O_W[Y]/(Y^{n_sub} + 1)`
(`n_sub = n` for `IngressCiphertext1Limb`), `q_0 < 2^30`, `e` = bit - bit per coefficient (sigma_e^2 = 1/2), and the
sparse key of `keygen_sparse_subring_stride`: `s = s_0(Y) * 1_{O_W}`, `s_0` ternary with exactly `h` nonzeros.

The instance is NOT an `18 n_sub`-dimensional LWE instance. `1_{O_W}` is the identity of `O_W`, so in the `eta` basis
`a s = sum_w eta_w (a_w s_0)`: each channel gives 18 independent RLWE samples `(a_w, b_w)` over `Z[Y]/(Y^{n_sub} + 1)`
with the common secret `s_0`. The attacker faces LWE in dimension `n_sub` with a weight-`h` ternary secret and
`18 n_sub` samples per channel (more with more channels; every channel of a request shares `s_0`).

Attacks, quantum bits, each with the ring discount `- log2(18 n_sub)` applied to the lattice ones:
  * primal uSVP and dual (`compact_mlwe_lwe_estimate.py`), secret sigma_s^2 = h / n_sub, sieving 0.257 beta;
  * probability-ordered dual hybrid over the i.i.d. approximation of the weight-`h` secret (same file);
  * primal drop-and-solve hybrid: guess `k` coordinates zero (probability C(n-k, h) / C(n, h)), primal uSVP on the
    remaining `n - k`, repeated 1 / P times; the quantum line amplifies the guess (`- 0.5 log2 P`);
  * combinatorial search over the `S = C(n, h) 2^h` candidate secrets: MITM `S^(1/2)` classical, quantum claw finding
    `S^(1/3)`, and the representation-technique bracket `S^(1/4)` (May, "How to Meet Ternary LWE Keys", Crypto 2021,
    reports below-square-root exponents for sparse ternary keys; the 1/4 line is a conservative stand-in, not a
    derived cost).

`--certify` prints the table and asserts the pinned floor (`partial_uplift::INGRESS_MIN_*`):
the smallest `(n_sub, h)` whose minimum over every line above, including `S^(1/4)`, is >= 128.

Usage: python3 spikes/c127_subring_ingress_estimate.py [--n 256 512 1024 2048] [--h 32 64 ...] [--certify]
"""

import argparse
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import compact_mlwe_lwe_estimate as est  # noqa: E402

Q0 = (1 << 30) - 1   # upper bound on every 30-bit ingress prime (a larger q only helps the attacker)
SIGMA_E = math.sqrt(1 / 2)
QSIEVE = 0.257
FLOOR = 128.0
# Pinned in `partial_uplift.rs` (`INGRESS_MIN_N_SUB`, `INGRESS_MIN_H`): `--certify` re-derives and asserts them.
PINNED_N_SUB = 2048
PINNED_H = 264


def log2_binom(n, k):
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / math.log(2)


def sparse_pmf(n, h):
    p = h / n
    return {-1: p / 2, 0: 1 - p, 1: p / 2}


def primal_q(n, h, cap):
    r = est.primal_usvp(n, Q0, cap, math.sqrt(h / n), SIGMA_E)
    return QSIEVE * r["beta"], r


def dual_q(n, h, cap):
    r = est.dual(n, Q0, cap, math.sqrt(h / n), SIGMA_E)
    extra = r["classical"] - 0.292 * r["beta"]
    return QSIEVE * r["beta"] + extra, r


def drop_and_solve_q(n, h, cap):
    """min over k of primal(n - k) - 0.5 log2 P_k (quantum-amplified guessing of k zero coordinates)."""
    best = None
    k_grid = sorted(set(list(range(0, n - h - 64, max(1, n // 64))) + [0]))
    for k in k_grid:
        nr = n - k
        if nr < max(h, 64):
            break
        log2_p = log2_binom(n - k, h) - log2_binom(n, h)
        lat, r = primal_q(nr, h, cap)
        bits = lat - 0.5 * log2_p
        if best is None or bits < best[0]:
            best = (bits, k, r["beta"], log2_p)
    return best


def combinatorial(n, h):
    log2_s = log2_binom(n, h) + h
    return log2_s, log2_s / 2, log2_s / 3, log2_s / 4


def estimate(n, h, cap=None, hybrid=True):
    cap = cap or 8 * n
    ring = math.log2(18 * n)
    pq, pr = primal_q(n, h, cap)
    dq, dr = dual_q(n, h, cap)
    ds = drop_and_solve_q(n, h, cap)
    hy = est.dual_hybrid(n, Q0, cap, sparse_pmf(n, h), math.sqrt(h / n), SIGMA_E, quantum=True,
                         quantum_sieve=QSIEVE) if hybrid else None
    log2_s, mitm, claw, rep = combinatorial(n, h)
    lattice = {"primal": pq - ring, "dual": dq - ring, "drop": ds[0] - ring}
    if hy is not None:
        lattice["dual_hybrid"] = hy["bits"] - ring
    comb = {"mitm_1/2": mitm, "claw_1/3": claw, "rep_1/4": rep}
    allb = {**lattice, **comb}
    return {"n": n, "h": h, "lattice": lattice, "comb": comb, "log2_S": log2_s, "min": min(allb.values()),
            "argmin": min(allb, key=allb.get), "primal_beta": pr["beta"], "drop": ds}


def row(r):
    lat = r["lattice"]
    return (f"n_sub = {r['n']:5d}  h = {r['h']:4d} | primal {lat['primal']:6.1f}  dual {lat['dual']:6.1f}  "
            f"drop {lat['drop']:6.1f} (k = {r['drop'][1]})  dual-hyb {lat.get('dual_hybrid', float('nan')):6.1f} | "
            f"log2 S = {r['log2_S']:6.1f}: 1/2 {r['comb']['mitm_1/2']:6.1f}  1/3 {r['comb']['claw_1/3']:6.1f}  "
            f"1/4 {r['comb']['rep_1/4']:6.1f} | min {r['min']:6.1f} ({r['argmin']})")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, nargs="*", default=[256, 512, 1024, 2048])
    ap.add_argument("--h", type=int, nargs="*", default=[32, 64, 128, 192, 256, 260, 264, 384, 682])
    ap.add_argument("--no-hybrid", action="store_true", help="skip the (slow) dual hybrid")
    ap.add_argument("--certify", action="store_true")
    args = ap.parse_args()
    print(f"q_0 <= 2^30, sigma_e^2 = 1/2, quantum sieve {QSIEVE} beta, ring discount log2(18 n_sub); "
          f"LWE dimension = n_sub (s = s_0(Y) 1_O_W)")
    res = {}
    for n in args.n:
        for h in args.h:
            if h >= n:  # no zero coordinates left to guess; the dense limit is h = 2 n / 3
                continue
            r = estimate(n, h, hybrid=not args.no_hybrid)
            res[(n, h)] = r
            print(row(r), flush=True)
    if args.certify:
        r = res.get((PINNED_N_SUB, PINNED_H)) or estimate(PINNED_N_SUB, PINNED_H)
        assert r["min"] >= FLOOR, f"pinned (n_sub, h) = ({PINNED_N_SUB}, {PINNED_H}) is below {FLOOR}: {r['min']:.1f}"
        for (n, h), x in res.items():
            if x["min"] >= FLOOR:
                assert n >= PINNED_N_SUB, f"(n_sub, h) = ({n}, {h}) clears the floor below the pinned n_sub"
        lower = [x for (n, h), x in res.items() if n == PINNED_N_SUB and h < PINNED_H]
        assert all(x["min"] < FLOOR for x in lower), "a smaller h at the pinned n_sub clears the floor: re-pin"
        print(f"certified: (n_sub, h) = ({PINNED_N_SUB}, {PINNED_H}) -> {r['min']:.1f} quantum bits ({r['argmin']})")


if __name__ == "__main__":
    main()
