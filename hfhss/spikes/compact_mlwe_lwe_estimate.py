#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR MIT
"""Core-SVP estimate for the Compact Matrix-LWE layer (`crates/dark-pouw/src/compact_mlwe.rs`).

Zero dependencies. Models exactly the distributions the Rust code samples:

  * modulus   q = Q_PT6 = 251*241*239*233*229*227 (~2^47.315); Q5 drops 227 (~2^39.49)
  * secret    s = s_0 + s_1 + s_2, each share coordinate from `next_mod(6)`:
              -1 w.p. 1/6, +1 w.p. 1/6, 0 w.p. 2/3                  (Var per share = 1/3)
  * noise     e = e_0 + e_1 + e_2, each party: nonzero w.p. 1/4, sign uniform
                                                                    (Var per party = 1/4)
  * samples   m = rows of `B = A S + Delta X + E` ever encrypted under one key `S`.
              Every column of `S` is an independent LWE secret sharing the same `A`,
              so each column sees exactly `m` samples. The Rust key enforces `m <= SAMPLE_CAP`.

Views (who attacks). The threat model is one corrupt custodian, which subtracts its own
`S_p` and `E_p` and faces the sum of the two honest shares:

  * joint        3 shares / 3 noise draws: sigma_s = 1,         sigma_e = sqrt(3/4), P(s_i = 0) = 0.407
  * one-corrupt  2 shares / 2 noise draws: sigma_s = sqrt(2/3), sigma_e = sqrt(1/2), P(s_i = 0) = 1/2
  * two-corrupt  1 share  / 1 noise draw:  sigma_s = sqrt(1/3), sigma_e = 1/2,       P(s_i = 0) = 2/3

The pinned security number is the one-corrupt view, minimised over every attack below.

Attacks (core-SVP, sieving exponent 0.292 classical / 0.265 quantum):

  * primal uSVP (ADPS16 success condition, Kannan embedding with the secret rescaled by
    nu = sigma_e / sigma_s):  sigma_e * sqrt(beta) <= delta(beta)^(2 beta - d) * Vol^(1/d),
    d = n + m + 1, Vol = q^m * nu^n.
  * dual distinguisher (NewHope/Kyber accounting, Bai-Galbraith rescaling c = sigma_s / sigma_e):
    lattice {(v, c w) : A^T v = w mod q} of dimension d = m + n and volume (c q)^n,
    l = delta^(d-1) * Vol^(1/d), tau = l sigma_e / q, eps = 4 exp(-2 pi^2 tau^2);
    cost = 0.292 beta + max(0, 2 log2(1/eps) - 0.2075 beta).
  * probability-ordered dual hybrid (the third ingredient of ePrint 2026/2117): guess g secret
    coordinates, enumerating candidate vectors in decreasing probability under the exact
    share-sum distribution, and run the dual distinguisher on the remaining n - g coordinates.
    The candidate list is the prefix of the probability order with mass P; its size N is
    computed exactly from the multinomial composition classes of the g-coordinate product
    distribution. The dual vectors depend only on A, so one reduction serves every candidate:
        N_vec = max(1, ln N) / eps^2 dual vectors (union bound over the N wrong candidates),
        lattice = 0.292 beta + max(0, log2 N_vec - 0.2075 beta),
        guess   = log2 N + log2 N_vec          (one inner product per (candidate, vector)),
        cost    = log2(2^lattice + 2^guess) - log2 P,
    minimised over g, beta and P. P = p_0^g with N = 1 is the classical "guess zeros" hybrid,
    so this term contains it. The quantum line charges 0.265 beta and a Grover search over the
    candidate list (log2 N / 2 in the guess term).

The attacker may use any m' <= m samples; every search minimises over m' <= m.

Usage: python3 spikes/compact_mlwe_lwe_estimate.py [--cap M] [--n N ...] [--q5] [--table] [--planes]
"""

import argparse
import math

Q_PT6 = 251 * 241 * 239 * 233 * 229 * 227
Q5 = 251 * 241 * 239 * 233 * 229  # `bonsai_ternary_pouw::Q5` (5 planes, `D_LWE5 = 2560`)
SIGMA_S = math.sqrt(3 * (1 / 6 + 1 / 6))  # 1.0, joint view
SIGMA_E = math.sqrt(3 * (1 / 4))           # 0.8660, joint view
SAMPLE_CAP_DEFAULT = 1 << 16               # must equal `compact_mlwe::SAMPLE_CAP`
D_LWE_DEPLOYED = 2560                      # must equal `compact_mlwe::D_LWE`
# One-corrupt min over attacks at (Q_PT6, D_LWE_DEPLOYED, SAMPLE_CAP_DEFAULT), classical / quantum.
# `compact_mlwe::tests` pins the same strings; `main` re-derives and asserts them.
ONE_CORRUPT_CLASSICAL_BITS = 149.5
ONE_CORRUPT_QUANTUM_BITS = 134.8

# Plane primes of the llama-dark-pouw miner (`tools/dark-pouw/dark-pouw.h::PRIMES`) and the LWE
# dimension it requires per plane count (`min_secure_d_lwe`). `--planes` verifies every row.
LLAMA_PRIMES = (251, 241, 239, 233, 229, 227, 223, 211, 199)
LLAMA_D_LWE_BY_PLANES = {1: 2048, 2: 2048, 3: 2048, 4: 2048, 5: 2048, 6: 2560, 7: 3072, 8: 3584, 9: 4096}

SHARE_PMF = {-1: 1 / 6, 0: 2 / 3, 1: 1 / 6}   # `keygen_3custodian`: `next_mod(6)` in {0 -> -1, 1 -> +1}
NOISE_PMF = {-1: 1 / 8, 0: 3 / 4, 1: 1 / 8}   # `sample_noise`: nonzero w.p. 1/4, sign uniform
VIEWS = (("joint", 3), ("one-corrupt", 2), ("two-corrupt", 1))  # name, honest shares the attacker faces


def convolve(a, b):
    out = {}
    for x, px in a.items():
        for y, py in b.items():
            out[x + y] = out.get(x + y, 0.0) + px * py
    return out


def sum_pmf(pmf, shares):
    out = {0: 1.0}
    for _ in range(shares):
        out = convolve(out, pmf)
    return out


def pmf_sigma(pmf):
    return math.sqrt(sum(p * x * x for x, p in pmf.items()))


def view(shares):
    """Secret pmf and both sigmas an attacker holding `3 - shares` custodian shares faces."""
    sp = sum_pmf(SHARE_PMF, shares)
    ep = sum_pmf(NOISE_PMF, shares)
    return sp, pmf_sigma(sp), pmf_sigma(ep)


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


def primal_usvp(n, q, cap, sigma_s=None, sigma_e=None):
    sigma_s = SIGMA_S if sigma_s is None else sigma_s
    sigma_e = SIGMA_E if sigma_e is None else sigma_e
    logq = math.log(q)
    nu = sigma_e / sigma_s
    best = None
    for m in m_grid(cap, n):
        d = n + m + 1
        log_vol = m * logq + n * math.log(nu)
        lo, hi = 50, d
        ok = lambda b: math.log(sigma_e * math.sqrt(b)) <= (2 * b - d) * math.log(delta_of_beta(b)) + log_vol / d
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


def dual(n, q, cap, sigma_s=None, sigma_e=None):
    sigma_s = SIGMA_S if sigma_s is None else sigma_s
    sigma_e = SIGMA_E if sigma_e is None else sigma_e
    c = sigma_s / sigma_e
    best = None
    for m in m_grid(cap, n):
        d = m + n
        log2_vol = n * (math.log2(q) + math.log2(c))
        for beta in range(50, d + 1, 2):
            dl = delta_of_beta(beta)
            log2_l = (d - 1) * math.log2(dl) + log2_vol / d
            log2_tau = log2_l + math.log2(sigma_e) - math.log2(q)
            if log2_tau > 8.0:  # eps < 2^-(2^16): no distinguisher at this beta
                continue
            log2_inv_eps = (2 * math.pi ** 2 * 4.0 ** log2_tau) / math.log(2) - 2.0
            extra = max(0.0, 2 * max(log2_inv_eps, 0.0) - 0.2075 * beta)
            cl, qu = 0.292 * beta + extra, 0.265 * beta + extra
            if best is None or cl < best["classical"]:
                best = {"beta": beta, "m": m, "d": d, "delta0": dl, "log2_inv_eps": log2_inv_eps,
                        "classical": cl, "quantum": qu}
    return best


# ---------------------------------------------------------------------------------------------
# Probability-ordered guessing over the share-sum distribution
# ---------------------------------------------------------------------------------------------

def _log2_add(a, b):
    if a == -math.inf:
        return b
    if b == -math.inf:
        return a
    hi, lo = max(a, b), min(a, b)
    return hi + math.log2(1.0 + 2.0 ** (lo - hi))


def _log2_sub(a, b):
    """log2(2^a - 2^b) for a >= b."""
    if b == -math.inf:
        return a
    if b >= a:
        return -math.inf
    return a + math.log2(1.0 - 2.0 ** (b - a))


def magnitude_classes(pmf):
    """Symmetric pmf -> [(log2 p of one vector entry, multiplicity, class mass)], most likely first."""
    out = []
    for x in sorted({abs(v) for v in pmf}):
        p = pmf[x]
        assert abs(pmf.get(-x, 0.0) - p) < 1e-15, "share-sum pmf must be symmetric"
        mult = 1 if x == 0 else 2
        out.append((math.log2(p), mult, mult * p))
    out.sort(key=lambda t: -t[0])
    return out


def ordered_guess_curve(g, pmf, log2_p_grid, log2_mass_cut=-200.0):
    """Exact size of the shortest candidate list (in decreasing-probability order) of g i.i.d.
    coordinates from `pmf` whose total mass reaches each target in `log2_p_grid`.

    The g-coordinate product distribution is constant on composition classes (counts of each
    |value|). Each class contributes `multinomial * prod mult^c` vectors of equal probability.
    Classes are visited in decreasing per-vector probability; the list may stop part-way through
    a class. Classes of total mass below 2^log2_mass_cut are skipped (they shift log2 N by less
    than the reported precision). Returns {target: log2 N} for every reachable target."""
    cls = magnitude_classes(pmf)
    k = len(cls)
    comps = []  # (log2 p per vector, log2 count, log2 class mass)
    lg = math.lgamma

    def rec(j, rem, log2_cond_mass, log2_pvec, log2_count, tail_mass):
        # tail_mass: total mass of classes j..k-1 (to condition the binomial on "not an earlier class")
        if j == k - 1:
            c = rem
            lm = log2_cond_mass + (c * math.log2(cls[j][2] / tail_mass) if c else 0.0)
            if lm < log2_mass_cut:
                return
            comps.append((log2_pvec + c * cls[j][0], log2_count + c * math.log2(cls[j][1]), lm))
            return
        q = cls[j][2] / tail_mass
        mean = rem * q
        sd = math.sqrt(max(rem * q * (1 - q), 1e-12))
        span = int(30 * sd + 30)
        lo, hi = max(0, int(mean) - span), min(rem, int(mean) + span)
        for c in range(lo, hi + 1):
            lb = (lg(rem + 1) - lg(c + 1) - lg(rem - c + 1)) / math.log(2)
            lm = log2_cond_mass + lb + (c * math.log2(q) if c else 0.0) + ((rem - c) * math.log2(1 - q) if rem - c else 0.0)
            if lm < log2_mass_cut:
                continue
            rec(j + 1, rem - c, lm, log2_pvec + c * cls[j][0],
                log2_count + lb + c * math.log2(cls[j][1]), tail_mass - cls[j][2])

    rec(0, g, 0.0, 0.0, 0.0, 1.0)
    comps.sort(key=lambda t: -t[0])
    targets = sorted(log2_p_grid, reverse=True)
    out = {}
    cum_m, cum_n = -math.inf, -math.inf
    ti = len(targets) - 1  # smallest target first
    for lpv, lcnt, lmass in comps:
        new_m = _log2_add(cum_m, lmass)
        while ti >= 0 and targets[ti] <= new_m:
            # stop inside this class: take (2^t - 2^cum_m) / p_vec more vectors
            need = _log2_sub(targets[ti], cum_m) - lpv
            out[targets[ti]] = _log2_add(cum_n, min(need, lcnt))
            ti -= 1
        cum_m, cum_n = new_m, _log2_add(cum_n, lcnt)
        if ti < 0:
            break
    return out


def dual_hybrid(n, q, cap, pmf, sigma_s, sigma_e, g_step=None, quantum=False, quantum_sieve=0.265):
    """Probability-ordered dual hybrid (see module docstring); returns the cheapest (g, beta, P).

    `quantum_sieve` is the quantum sieving exponent (0.265, or 0.257 for the `spikeQuantum257` Lean rows)."""
    sieve = quantum_sieve if quantum else 0.292
    c = sigma_s / sigma_e
    log2q = math.log2(q)
    # success probability P from 0.993 down to 2^-120 (finer where the optimum sits)
    p_grid = [-0.01, -0.02, -0.05] + [-0.1 * i for i in range(1, 20)] + [-0.5 * i for i in range(4, 40)] + [-1.0 * i for i in range(20, 121)]
    g_step = g_step or max(8, n // 64)
    g_grid = list(range(0, min(160, n - 64), 4)) + list(range(160, n - 64, g_step))
    best = None
    for g in g_grid:
        nr = n - g
        curve = ordered_guess_curve(g, pmf, p_grid) if g else {lp: 0.0 for lp in p_grid}
        curve_pts = sorted(curve.items(), reverse=True)
        # dual on nr coordinates: for each beta the optimal lattice dimension is closed form
        g_best = None
        for beta in range(60, 2 * n, 2):
            dl2 = math.log2(delta_of_beta(beta))
            a = nr * (log2q + math.log2(c))
            dd = min(max(nr + 1, int(math.sqrt(a / dl2))), nr + cap)
            if dd < beta:
                continue
            log2_l = (dd - 1) * dl2 + a / dd
            log2_tau = log2_l + math.log2(sigma_e) - log2q
            if log2_tau > 8.0:
                continue
            log2_inv_eps = max((2 * math.pi ** 2 * 4.0 ** log2_tau) / math.log(2) - 2.0, 0.0)
            if g_best is not None and sieve * beta > g_best["bits"]:
                break
            for lp, ln in curve_pts:
                lnvec = 2 * log2_inv_eps + math.log2(max(1.0, ln * math.log(2)))
                lat = sieve * beta + max(0.0, lnvec - 0.2075 * beta)
                guess = (0.5 * ln if quantum else ln) + lnvec
                bits = _log2_add(lat, guess) - lp
                if g_best is None or bits < g_best["bits"]:
                    g_best = {"bits": bits, "g": g, "beta": beta, "d": dd, "log2_p": lp, "log2_n": ln,
                              "log2_nvec": lnvec, "lattice": lat, "guess": guess}
        if g_best and (best is None or g_best["bits"] < best["bits"]):
            best = g_best
        if best is not None and g_best is not None and g_best["bits"] > best["bits"] + 6:
            break  # past the optimum in g
    return best


def estimate(n, q, cap, shares):
    pmf, ss, se = view(shares)
    p = primal_usvp(n, q, cap, ss, se)
    d = dual(n, q, cap, ss, se)
    hc = dual_hybrid(n, q, cap, pmf, ss, se)
    hq = dual_hybrid(n, q, cap, pmf, ss, se, quantum=True)
    cl = min(p["classical"], d["classical"], hc["bits"])
    qu = min(p["quantum"], d["quantum"], hq["bits"])
    return {"pmf": pmf, "sigma_s": ss, "sigma_e": se, "primal": p, "dual": d, "hybrid": hc,
            "hybrid_q": hq, "classical": cl, "quantum": qu}


def table(rows, cap):
    hdr = f"{'set':>13s} {'d':>5s} {'view':>12s} {'s_s':>6s} {'s_e':>6s} {'P(0)':>5s} | {'primal':>6s} {'dual':>6s} " \
          f"{'hybrid':>6s} (g, log2 P, log2 N) | {'min cl':>6s} {'min qu':>6s}"
    print(hdr)
    print("-" * len(hdr))
    out = {}
    for qname, q, n in rows:
        for vname, shares in VIEWS:
            r = estimate(n, q, cap, shares)
            h = r["hybrid"]
            print(f"{qname:>13s} {n:5d} {vname:>12s} {r['sigma_s']:6.4f} {r['sigma_e']:6.4f} {r['pmf'][0]:5.3f} | "
                  f"{r['primal']['classical']:6.1f} {r['dual']['classical']:6.1f} {h['bits']:6.1f} "
                  f"({h['g']:4d}, {h['log2_p']:5.1f}, {h['log2_n']:6.1f}) | {r['classical']:6.1f} {r['quantum']:6.1f}")
            out[(qname, n, vname)] = r
    return out


def planes_table(cap):
    """Verify `LLAMA_D_LWE_BY_PLANES` under the one-corrupt view at each plane count's log2 Q."""
    print("llama-dark-pouw min_secure_d_lwe(n_planes), one-corrupt view, min over primal / dual / hybrid")
    ok = True
    for planes, d in sorted(LLAMA_D_LWE_BY_PLANES.items()):
        q = math.prod(LLAMA_PRIMES[:planes])
        r = estimate(d, q, cap, 2)
        below = None
        if d > 2048 or planes == 5:
            rb = estimate(d - 512, q, cap, 2)
            below = rb["classical"]
        good = r["classical"] >= 128
        ok &= good
        tail = f"  (d - 512: {below:6.1f} b)" if below is not None else ""
        print(f"  planes = {planes}  log2 Q = {math.log2(q):6.2f}  d = {d:5d}  classical = {r['classical']:6.1f} b"
              f"  quantum = {r['quantum']:6.1f} b  {'PASS' if good else 'FAIL'}{tail}")
    assert ok, "a row of LLAMA_D_LWE_BY_PLANES is below 128-bit classical core-SVP (one-corrupt)"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cap", type=int, default=SAMPLE_CAP_DEFAULT, help="sample cap m (rows per key S)")
    ap.add_argument("--n", type=int, nargs="*", default=None, help="LWE dimensions d_LWE (per-dimension detail)")
    ap.add_argument("--q5", action="store_true", help="use the 5-plane modulus Q5 instead of Q_PT6 with --n")
    ap.add_argument("--table", action="store_true", help="only the views table")
    ap.add_argument("--planes", action="store_true", help="only the llama-dark-pouw plane-count table")
    args = ap.parse_args()

    if args.n:
        q, qname = (Q5, "Q5") if args.q5 else (Q_PT6, "Q_PT6")
        print(f"q = {qname} = {q} (log2 q = {math.log2(q):.3f}), sample cap m = {args.cap}")
        table([(qname, q, n) for n in args.n], args.cap)
        return

    if not args.planes:
        print(f"Q_PT6 log2 = {math.log2(Q_PT6):.3f}, Q5 log2 = {math.log2(Q5):.3f}, sample cap m = {args.cap}")
        res = table([("Q_PT6", Q_PT6, 2304), ("Q_PT6", Q_PT6, D_LWE_DEPLOYED), ("Q5", Q5, 2048)], args.cap)
        if args.cap == SAMPLE_CAP_DEFAULT:
            dep = res[("Q_PT6", D_LWE_DEPLOYED, "one-corrupt")]
            print(f"\ndeployed D_LWE = {D_LWE_DEPLOYED}, one-corrupt min: {dep['classical']:.1f} b classical, "
                  f"{dep['quantum']:.1f} b quantum")
            assert dep["classical"] >= 128, f"deployed D_LWE = {D_LWE_DEPLOYED} is below 128-bit classical ({dep['classical']:.1f} b)"
            assert round(dep["classical"], 1) == ONE_CORRUPT_CLASSICAL_BITS, (dep["classical"], ONE_CORRUPT_CLASSICAL_BITS)
            assert round(dep["quantum"], 1) == ONE_CORRUPT_QUANTUM_BITS, (dep["quantum"], ONE_CORRUPT_QUANTUM_BITS)
            q5 = res[("Q5", 2048, "one-corrupt")]
            assert q5["classical"] >= 128, f"Q5 / 2048 is below 128-bit classical one-corrupt ({q5['classical']:.1f} b)"
    if not args.table:
        print()
        planes_table(args.cap)


if __name__ == "__main__":
    main()
