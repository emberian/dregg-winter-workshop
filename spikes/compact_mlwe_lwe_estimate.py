#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR MIT
"""Core-SVP estimate for the Compact Matrix-LWE layer (`crates/dark-pouw/src/compact_mlwe.rs`).

Zero dependencies. Models exactly the distributions the Rust code samples:

  * modulus   q = Q_PT6 = 251*241*239*233*229*227 (~2^47.315)
  * secret    s = s_0 + s_1 + s_2, each share coordinate from `next_mod(6)`:
              -1 w.p. 1/6, +1 w.p. 1/6, 0 w.p. 2/3                  (Var = 3 * 1/3 = 1)
  * noise     e = e_0 + e_1 + e_2, each party: nonzero w.p. 1/4, sign uniform
                                                                    (Var = 3 * 1/4 = 3/4)
  * samples   m = rows of `B = A S + Delta X + E` ever encrypted under one key `S`.
              Every column of `S` is an independent LWE secret sharing the same `A`,
              so each column sees exactly `m` samples. The Rust key enforces `m <= SAMPLE_CAP`.

Attacks (core-SVP, sieving exponent 0.292 classical / 0.265 quantum):

  * primal uSVP (ADPS16 success condition, Kannan embedding with the secret rescaled by
    nu = sigma_e / sigma_s):  sigma_e * sqrt(beta) <= delta(beta)^(2 beta - d) * Vol^(1/d),
    d = n + m + 1, Vol = q^m * nu^n.
  * dual distinguisher (NewHope/Kyber accounting, Bai-Galbraith rescaling c = sigma_s / sigma_e):
    lattice {(v, c w) : A^T v = w mod q} of dimension d = m + n and volume (c q)^n,
    l = delta^(d-1) * Vol^(1/d), tau = l sigma_e / q, eps = 4 exp(-2 pi^2 tau^2);
    cost = 0.292 beta + max(0, 2 log2(1/eps) - 0.2075 beta).

The attacker may use any m' <= m samples; both searches minimise over m' <= m.

Usage: python3 spikes/compact_mlwe_lwe_estimate.py [--cap M] [--n N ...]
"""

import argparse
import math

Q_PT6 = 251 * 241 * 239 * 233 * 229 * 227
Q5 = 251 * 241 * 239 * 233 * 229  # `bonsai_ternary_pouw::Q5` (5 planes, `D_LWE5 = 2048`)
SIGMA_S = math.sqrt(3 * (1 / 6 + 1 / 6))  # 1.0
SIGMA_E = math.sqrt(3 * (1 / 4))           # 0.8660
SAMPLE_CAP_DEFAULT = 1 << 16               # must equal `compact_mlwe::SAMPLE_CAP`
D_LWE_DEPLOYED = 2304                      # must equal `compact_mlwe::D_LWE`


def delta_of_beta(beta):
    b = float(beta)
    return ((math.pi * b) ** (1.0 / b) * b / (2.0 * math.pi * math.e)) ** (1.0 / (2.0 * (b - 1.0)))


def m_grid(cap, n):
    out, m = [], 64
    while m <= cap:
        out.append(m)
        m += 64 if m < 4 * n else 512
    if out[-1] != cap:
        out.append(cap)
    return out


def primal_usvp(n, q, cap):
    logq = math.log(q)
    nu = SIGMA_E / SIGMA_S
    best = None
    for m in m_grid(cap, n):
        d = n + m + 1
        log_vol = m * logq + n * math.log(nu)
        lo, hi = 50, d
        ok = lambda b: math.log(SIGMA_E * math.sqrt(b)) <= (2 * b - d) * math.log(delta_of_beta(b)) + log_vol / d
        if not ok(hi):
            continue
        while lo < hi:
            mid = (lo + hi) // 2
            if ok(mid):
                hi = mid
            else:
                lo = mid + 1
        if best is None or lo < best[0]:
            best = (lo, m, d)
    beta, m, d = best
    return {"beta": beta, "m": m, "d": d, "delta0": delta_of_beta(beta),
            "classical": 0.292 * beta, "quantum": 0.265 * beta}


def dual(n, q, cap):
    c = SIGMA_S / SIGMA_E
    best = None
    for m in m_grid(cap, n):
        d = m + n
        log2_vol = n * (math.log2(q) + math.log2(c))
        for beta in range(50, d + 1, 2):
            dl = delta_of_beta(beta)
            log2_l = (d - 1) * math.log2(dl) + log2_vol / d
            log2_tau = log2_l + math.log2(SIGMA_E) - math.log2(q)
            if log2_tau > 8.0:  # eps < 2^-(2^16): no distinguisher at this beta
                continue
            log2_inv_eps = (2 * math.pi ** 2 * 4.0 ** log2_tau) / math.log(2) - 2.0
            extra = max(0.0, 2 * max(log2_inv_eps, 0.0) - 0.2075 * beta)
            cl, qu = 0.292 * beta + extra, 0.265 * beta + extra
            if best is None or cl < best["classical"]:
                best = {"beta": beta, "m": m, "d": d, "delta0": dl, "log2_inv_eps": log2_inv_eps,
                        "classical": cl, "quantum": qu}
    return best


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cap", type=int, default=SAMPLE_CAP_DEFAULT, help="sample cap m (rows per key S)")
    ap.add_argument("--n", type=int, nargs="*", default=[768, 2048, D_LWE_DEPLOYED, 4096],
                    help="LWE dimensions d_LWE")
    ap.add_argument("--q5", action="store_true", help="use the 5-plane modulus Q5 instead of Q_PT6")
    args = ap.parse_args()
    q, qname = (Q5, "Q5") if args.q5 else (Q_PT6, "Q_PT6")
    print(f"q = {qname} = {q} (log2 q = {math.log2(q):.3f})")
    print(f"sigma_s = {SIGMA_S:.4f} (sum of 3 shares, P(+-1) = 1/6 each)")
    print(f"sigma_e = {SIGMA_E:.4f} (sum of 3 parties, P(nonzero) = 1/4)")
    print(f"sample cap m = {args.cap} rows per key S")
    for n in args.n:
        p = primal_usvp(n, q, args.cap)
        d = dual(n, q, args.cap)
        print(f"\nn = {n}")
        print(f"  primal uSVP : beta = {p['beta']:4d}  delta0 = {p['delta0']:.6f}  m* = {p['m']:6d}  d = {p['d']:6d}"
              f"  classical = {p['classical']:6.1f} b  quantum = {p['quantum']:6.1f} b")
        print(f"  dual        : beta = {d['beta']:4d}  delta0 = {d['delta0']:.6f}  m* = {d['m']:6d}  d = {d['d']:6d}"
              f"  log2(1/eps) = {d['log2_inv_eps']:5.1f}  classical = {d['classical']:6.1f} b  quantum = {d['quantum']:6.1f} b")
        cl = min(p["classical"], d["classical"])
        qu = min(p["quantum"], d["quantum"])
        verdict = "PASS" if cl >= 128 else "FAIL"
        print(f"  min         : classical = {cl:6.1f} b  quantum = {qu:6.1f} b  -> {verdict} (128-bit classical core-SVP)")
        if n == D_LWE_DEPLOYED and not args.q5:
            assert cl >= 128, f"deployed D_LWE = {n} is below 128-bit classical core-SVP ({cl:.1f} b)"


if __name__ == "__main__":
    main()
