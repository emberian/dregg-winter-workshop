#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR MIT
"""Certificate search for the Lean lattice bounds (`lean/Hfhss/ConcreteSecurity`).

The Lean theorems `primal_needs_beta`, `dual_cost_ge` and `hybrid_cost_ge` hold for whatever
threshold and certificate their checkers accept. This script is not trusted: it mirrors the Lean
checkers in exact integer arithmetic to find, for each shipped parameter row, the largest block
size / cost threshold the checkers accept and a block-and-band certificate for the hybrid bound,
and prints them as Lean definitions. A wrong output makes the Lean build fail; it cannot make a
false theorem check.

Usage: python3 validation/lattice_bound_certificates.py [--row NAME ...] [--out FILE]
"""

import argparse
import math
import sys
from fractions import Fraction as Fr

SB = 40
S = 1 << SB
MB = 100
EXPB = 60
PL, PH = 3141592653589793, 3141592653589794
EL, EH = 2718281828459045, 2718281828459046
TEN15 = 10 ** 15
DEN = 2000


def cdiv(x, y):
    return (x + y - 1) // y


def nat_log2(a):
    return a.bit_length() - 1 if a else 0


def log2lo(a, k=SB, p=MB):
    m, e = (a << p) >> nat_log2(a), nat_log2(a)
    for _ in range(k):
        t = (m * m) >> p
        if t >= 1 << (p + 1):
            m, e = t // 2, 2 * e + 1
        else:
            m, e = t, 2 * e
    return e if m >= 1 << p else 0


def log2hi(a, k=SB, p=MB):
    m, e = cdiv(a << p, 1 << nat_log2(a)), nat_log2(a)
    for _ in range(k):
        t = cdiv(m * m, 1 << p)
        if t > 1 << (p + 1):
            m, e = cdiv(t, 2), 2 * e + 1
        else:
            m, e = t, 2 * e
    return e + 1 if m <= 1 << (p + 1) else e + m


_L2 = {}


def L2(a):
    if a not in _L2:
        _L2[a] = (log2lo(a), log2hi(a))
    return _L2[a]


class Iv:
    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    def __add__(self, o):
        return Iv(self.lo + o.lo, self.hi + o.hi)

    def __sub__(self, o):
        return Iv(self.lo - o.hi, self.hi - o.lo)

    def smul(self, c):
        return Iv(c * self.lo, c * self.hi)


def ivlog(a):
    return Iv(*L2(a))


def const(c):
    return Iv(c * S, c * S)


LPI = Iv(L2(PL)[0] - L2(TEN15)[1], L2(PH)[1] - L2(TEN15)[0])
LE = Iv(L2(EL)[0] - L2(TEN15)[1], L2(EH)[1] - L2(TEN15)[0])

_W = {}


def ivW(b):
    if b not in _W:
        lb = ivlog(b)
        _W[b] = LPI + lb + (lb - const(1) - LPI - LE).smul(b)
    return _W[b]


EXPTAB = []
_prev, _w = 2 << EXPB, 1 << SB
for _ in range(24):
    _c = math.isqrt(_prev << EXPB)
    _w //= 2
    EXPTAB.append((_c, _w))
    _prev = _c


def exp_mant(f):
    m = 1 << EXPB
    for c, w in EXPTAB:
        if w <= f:
            f -= w
            m = (m * c) >> EXPB
    return m


class Params:
    def __init__(self, n, q, ss, se):
        self.n, self.q, self.ss, self.se = n, q, Fr(ss), Fr(se)
        self.lq = ivlog(q)
        self.ls = ivlog(self.ss.numerator) - ivlog(self.ss.denominator)
        self.lE = ivlog(self.se.numerator) - ivlog(self.se.denominator)
        self.adv = {}


class Model:
    def __init__(self, sieve, vec=415, zeta=1, eps=2, kannan=False, grover=False):
        self.sieve, self.vec, self.zeta, self.eps, self.kannan, self.grover = sieve, vec, zeta, eps, kannan, grover

    def lean(self):
        return f"⟨{self.sieve}, {self.vec}, {self.zeta}, {self.eps}, {str(self.kannan).lower()}, {str(self.grover).lower()}⟩"


def primal_excluded(P, kannan, b):
    w = ivW(b)
    a2 = P.lq.smul(2 * (P.n + 1)) - (P.lE - P.ls).smul(P.n)
    if kannan:
        a2 = a2 - P.lE
    y = w.smul(2) + (P.lq.smul(2) - P.lE - ivlog(b)).smul(b - 1)
    return w.lo > 0 and a2.lo > 0 and (y.hi <= 0 or b * y.hi * y.hi < 4 * (b - 1) * a2.lo * w.lo)


def primal_min_beta(P, kannan, cap=None):
    b = 50
    while primal_excluded(P, kannan, b) and (cap is None or b < cap):
        b += 1
    return b


def adv_lo(P, C, nr, b):
    key = (C.zeta, C.eps, nr, b)
    if key in P.adv:
        return P.adv[key]
    w = ivW(b)
    b2 = (P.lq.smul(2) + P.ls - P.lE).smul(nr)
    r = 0
    if w.lo > 0 and b2.lo > 0 and LE.lo > 0:
        d2 = 2 * b * (b - 1)
        rs = math.isqrt(b2.lo * w.lo // (2 * d2))
        t = 2 * d2 * rs - C.zeta * w.hi + b * (b - 1) * P.lE.lo - d2 * P.lq.hi
        ys = (2 * t) // d2
        n, f = ys // S, ys % S
        num = 4 * PL * PL * LE.lo * exp_mant(f) * (1 << max(n, 0))
        den = TEN15 * TEN15 * ((1 << EXPB) << max(-n, 0))
        r = max(num // den - 2 * C.eps * S, 0)
    P.adv[key] = r
    return r


def dual_ok(P, C, nr, T, b):
    tn, td = T.numerator, T.denominator
    return 2000 * tn <= C.sieve * b * td or \
        2000 * tn * S <= (C.sieve - C.vec) * b * S * td + 2000 * adv_lo(P, C, nr, b) * td


def beta_T(C, T):
    b = 50
    while 2000 * T.numerator > C.sieve * b * T.denominator:
        b += 1
    return b


def dual_bound_ok(P, C, T):
    return all(dual_ok(P, C, P.n, T, b) for b in range(50, beta_T(C, T)))


_RHO = {}


def rho_lo(w, ga, nu):
    key = (tuple(w), ga, nu)
    if key not in _RHO:
        wt, m2 = sum(w), sum(x * x for x in w)
        lam = math.isqrt(m2 ** ga >> nu)
        _RHO[key] = log2lo(lam * wt ** ga) - log2hi((1 << nu) * lam * lam + m2 ** ga)
    return _RHO[key]


def band_ok(C, T, adv, nuprev, rho, b):
    rp = max(rho, 0)
    tn, td = T.numerator, T.denominator
    if 2000 * tn * S <= C.sieve * b * S * td + 2000 * rp * td:
        return True
    if 2000 * tn * S <= (C.sieve - C.vec) * b * S * td + 2000 * (adv + rp) * td:
        return True
    if C.grover:
        return 2 * tn * S <= (nuprev * S + 2 * adv + 2 * rp) * td
    return tn * S <= (nuprev * S + adv + rp) * td


def block_ok(P, C, T, w, ga, nrmin, nus, blo=50):
    rhos = [rho_lo(w, ga, nu) for nu in nus]
    for b in range(blo, beta_T(C, T)):
        adv = adv_lo(P, C, nrmin, b)
        prev = 0
        for nu, r in zip(nus, rhos):
            if not band_ok(C, T, adv, prev, r, b):
                return False
            prev = nu
        if not band_ok(C, T, adv, prev, 0, b):
            return False
    return True


def full_bands(w, ga, T, grover):
    top = int(T * (2 if grover else 1)) + 2
    return [nu for nu in range(1, top + 1) if rho_lo(w, ga, nu) > 0]


def prune(P, C, T, w, ga, nrmin, nus, blo=50):
    """Greedily drop bands the block does not need."""
    nus = list(nus)
    step = max(1, len(nus) // 2)
    while step >= 1:
        i = 0
        while i < len(nus):
            trial = nus[:i] + nus[i + step:]
            if block_ok(P, C, T, w, ga, nrmin, trial, blo):
                nus = trial
            else:
                i += step
        step //= 2
    return nus


def hybrid_cert(P, C, T, w, width, do_prune=True):
    """(nr0, beta0, [(ga, nrmin, beta_lo, nus)]) accepted by `hybridOK` at threshold T, or None.

    The prefilter is the dual bound on nr0 coordinates (the fewest any non-tail block keeps) for every
    block size below beta0; the non-tail blocks are then only examined on [beta0, beta_T)."""
    wt, m2 = sum(w), sum(x * x for x in w)
    h2 = -math.log2(m2 / wt ** 2)
    gt = int(2 * (float(T) + 4) / h2) + 1
    spans, ga = [], 0
    while ga < gt:
        gb = min(ga + width(ga), gt)
        spans.append((ga, max(P.n - (gb - 1), 0)))
        ga = gb
    nr0 = spans[-1][1]
    bt = beta_T(C, T)
    b0 = 50
    while b0 < bt and dual_ok(P, C, nr0, T, b0):
        b0 += 1
    blocks = []
    for ga, nrmin in spans:
        nus = full_bands(w, ga, T, C.grover) if ga > 0 else []
        if not block_ok(P, C, T, w, ga, nrmin, nus, b0):
            return None
        blocks.append((ga, nrmin, b0, nus))
    nus = full_bands(w, gt, T, C.grover)
    if not block_ok(P, C, T, w, gt, 0, nus):
        return None
    blocks.append((gt, 0, 50, nus))
    if do_prune:
        blocks = [(ga, nr, blo, prune(P, C, T, w, ga, nr, nus, blo)) for ga, nr, blo, nus in blocks]
    return nr0, b0, blocks


def best(ok, hi, step=Fr(1, 10), lo=Fr(0)):
    t = hi
    while t > lo:
        r = ok(t)
        if r:
            return t, r
        t -= step
    return None, None


def conv(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def share_sum(share, k):
    out = [1]
    for _ in range(k):
        out = conv(out, share)
    return out


def variance(w):
    c = (len(w) - 1) // 2
    return Fr(sum(x * (i - c) ** 2 for i, x in enumerate(w)), sum(w))


# ---------------------------------------------------------------------------------------------
# Shipped rows
# ---------------------------------------------------------------------------------------------

LLAMA_PRIMES = (251, 241, 239, 233, 229, 227, 223, 211, 199)
LLAMA_D = {1: 2048, 2: 2048, 3: 2048, 4: 2048, 5: 2048, 6: 2560, 7: 3072, 8: 3584, 9: 4096}
CMLWE_SHARE = [1, 4, 1]   # P(+-1) = 1/6
CMLWE_NOISE = [1, 6, 1]   # P(+-1) = 1/8
CLASSICAL = Model(584)
QUANTUM = Model(530, grover=True)
VIEW = {"joint": 3, "oneCorrupt": 2, "twoCorrupt": 1}


def rows():
    out = []
    for planes in range(1, 10):
        q = math.prod(LLAMA_PRIMES[:planes])
        fixed = Fr(128) if planes <= 4 else None
        out.append((f"planes{planes}", q, LLAMA_D[planes], "oneCorrupt", fixed))
    q6, q5 = math.prod(LLAMA_PRIMES[:6]), math.prod(LLAMA_PRIMES[:5])
    for view in ("joint", "twoCorrupt"):
        out.append((f"pt6n2560{view[0].upper()}{view[1:]}", q6, 2560, view, None))
        out.append((f"q5n2048{view[0].upper()}{view[1:]}", q5, 2048, view, None))
    return out


def lean_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def emit_row(name, q, n, view, fixed, out):
    k = VIEW[view]
    w = share_sum(CMLWE_SHARE, k)
    ss, se = variance(w), variance(share_sum(CMLWE_NOISE, k))
    P = Params(n, q, ss, se)
    width = lambda g: 2 if g < 128 else 8
    out.append(f"\n/-! ### `{name}`: q = {q}, n = {n}, {view} view -/\n")
    out.append(f"def {name}.params : LweParams := ⟨{n}, {q}, {ss.numerator}, {ss.denominator}, {se.numerator}, {se.denominator}⟩")
    out.append(f"def {name}.weights : List Nat := {lean_list(w)}")
    for tag, C in (("classical", CLASSICAL), ("quantum", QUANTUM)):
        s = Fr(C.sieve, DEN)
        if fixed is None:
            pb = primal_min_beta(P, C.kannan)
            td, _ = best(lambda t: dual_bound_ok(P, C, t), (s * pb).__floor__() + Fr(2))
            th, cert = best(lambda t: hybrid_cert(P, C, t, w, width, do_prune=False), td)
            cert = hybrid_cert(P, C, th, w, width)
        else:
            pb = beta_T(C, fixed)
            assert primal_min_beta(P, C.kannan, cap=pb) == pb, name
            td = th = fixed
            assert dual_bound_ok(P, C, td), name
            cert = hybrid_cert(P, C, th, w, lambda g: 16)
            assert cert is not None, name
        pre = f"{name}.{tag}"
        out.append(f"def {pre}.primalBeta : Nat := {pb}")
        out.append(f"def {pre}.dualT : Nat × Nat := ({td.numerator}, {td.denominator})")
        out.append(f"def {pre}.dualBetaT : Nat := {beta_T(C, td)}")
        out.append(f"def {pre}.hybridT : Nat × Nat := ({th.numerator}, {th.denominator})")
        out.append(f"def {pre}.hybridBetaT : Nat := {beta_T(C, th)}")
        nr0, b0, blocks = cert
        out.append(f"def {pre}.prefilter : Nat × Nat := ({nr0}, {b0})")
        out.append(f"def {pre}.blocks : List Block :=\n  [" + ",\n   ".join(
            f"mkBlock {name}.weights {ga} {nr} {blo} {lean_list(nus)}" for ga, nr, blo, nus in blocks) + "]")
        print(f"{name:22s} {tag:9s} primal beta >= {pb} ({float(s * pb):.1f} b)  dual >= {float(td):.1f}  "
              f"hybrid >= {float(th):.1f}  blocks {len(blocks)}  bands {sum(len(b[3]) for b in blocks)}  "
              f"prefilter nr0 = {nr0}, beta0 = {b0}",
              file=sys.stderr, flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--row", nargs="*", default=None)
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    out = []
    for name, q, n, view, fixed in rows():
        if args.row is None or name in args.row:
            emit_row(name, q, n, view, fixed, out)
    text = "\n".join(out) + "\n"
    if args.out:
        with open(args.out, "w") as fh:
            fh.write(text)
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
