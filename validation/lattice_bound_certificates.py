#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR MIT
"""Certificate search for the Lean lattice bounds (`lean/Hfhss/ConcreteSecurity`).

The Lean theorems `primal_needs_beta`, `dual_cost_ge` and `hybrid_cost_ge` hold for whatever
threshold and certificate their checkers accept. This script is not trusted: it mirrors the Lean
checkers in exact integer arithmetic to find, for each shipped parameter row, the largest block
size / cost threshold the checkers accept and a block-and-band certificate for the hybrid bound,
and prints them as Lean definitions. A wrong output makes the Lean build fail; it cannot make a
false theorem check.

Usage: python3 validation/lattice_bound_certificates.py [--group FILE ...]
Writes `lean/Hfhss/ConcreteSecurity/Shipped/*.lean`. The bounds themselves are read back from those files by
`validation/lean_concrete_security_diff.py`.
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
    def __init__(self, sieve, vec=415, zeta=1, eps=2, kannan=False, grover=False, credit=0):
        self.sieve, self.vec, self.zeta, self.eps, self.kannan, self.grover = sieve, vec, zeta, eps, kannan, grover
        self.credit = credit  # 2^40 * (upper bound of log2 |Aut|), subtracted from the guessing term

    def with_aut(self, aut):
        return Model(self.sieve, self.vec, self.zeta, self.eps, self.kannan, self.grover, log2hi(aut))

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
        return 2 * tn * S <= (nuprev * S - 2 * C.credit + 2 * adv + 2 * rp) * td
    return tn * S <= (nuprev * S - C.credit + adv + rp) * td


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


def full_bands(w, ga, T, grover, credit=0):
    top = int((T + credit // S + 1) * (2 if grover else 1)) + 2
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
    gt = int(2 * (float(T) + 4 + C.credit / S) / h2) + 1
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
        nus = full_bands(w, ga, T, C.grover, C.credit) if ga > 0 else []
        if not block_ok(P, C, T, w, ga, nrmin, nus, b0):
            return None
        blocks.append((ga, nrmin, b0, nus))
    nus = full_bands(w, gt, T, C.grover, C.credit)
    if not block_ok(P, C, T, w, gt, 0, nus):
        return None
    blocks.append((gt, 0, 50, nus))
    if do_prune:
        blocks = [(ga, nr, blo, prune(P, C, T, w, ga, nr, nus, blo)) for ga, nr, blo, nus in blocks]
    return nr0, b0, blocks


def best(ok, hi, step=Fr(1, 10), lo=Fr(0)):
    """Largest t on the grid lo + k step, t <= hi, with ok(t) truthy, and ok(t); (None, None) if none.

    Bisection: assumes ok is monotone (accepted at t implies accepted below t). The answer is
    re-checked, and a failed monotonicity assumption only costs tightness, never soundness: every
    emitted threshold is the one the Lean checker re-evaluates."""
    lo_k, hi_k = 0, int((hi - lo) / step)
    if not ok(lo + lo_k * step):
        return None, None
    while lo_k < hi_k:
        mid = (lo_k + hi_k + 1) // 2
        if ok(lo + mid * step):
            lo_k = mid
        else:
            hi_k = mid - 1
    t = lo + lo_k * step
    return t, ok(t)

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
MODELS = (("classical", "spikeClassical", Model(584)), ("quantum", "spikeQuantum", Model(530, grover=True)))
VIEW = {"joint": 3, "oneCorrupt": 2, "twoCorrupt": 1}
TARGET_BITS = 128


def witness_ok(P, kannan, m, b):
    d2, d, w = 2 * b * (b - 1), P.n + m + 1, ivW(b)
    a = P.lq.smul(d2 * 2 * m) + (P.lE - P.ls).smul(d2 * P.n) + w.smul(4 * d * b)
    if kannan:
        a = a + P.lE.smul(d2)
    bb = w.smul(2 * d * d) + (P.lE + ivlog(b)).smul(d2 * d)
    return bb.hi <= a.lo


def witness_m(P, kannan, b):
    """Some m for which the witness test passes at block size b, or None."""
    for m in range(P.n // 4, 3 * P.n, 16):
        if witness_ok(P, kannan, m, b):
            return m
    return None



def need(cond, msg):
    """Stop generation (not an `assert`: it holds under `python -O` too)."""
    if not cond:
        sys.exit(f"lattice_bound_certificates: {msg}")

PLANES_LOW_BITS = 192
# the rows proved at PLANES_LOW_BITS rather than at a searched threshold
PLANES_FIXED = ("planes1", "planes2", "planes3")


def groups():
    """(file name, [(row name, q, n, view, fixed threshold or None, source note)])."""
    def q(planes):
        return math.prod(LLAMA_PRIMES[:planes])
    # planes 1-3 are proved at a fixed 192 bits (1.5 x the target): their optimal thresholds (260-700 bits)
    # need block sizes up to 2400 and add nothing to the claim; planes 4 is searched.
    out = [("Planes1to4", [(f"planes{p}", q(p), LLAMA_D[p], "oneCorrupt",
                            Fr(PLANES_LOW_BITS) if f"planes{p}" in PLANES_FIXED else None,
                            f"`min_secure_d_lwe({p})`") for p in range(1, 5)])]
    notes = {5: "`min_secure_d_lwe(5)`; also `bonsai_ternary_pouw::Q5`, `D_LWE5 = 2048`",
             6: "`min_secure_d_lwe(6)`; also `compact_mlwe::Q_PT6`, `D_LWE = 2560` (the pinned row)"}
    for p in range(5, 10):
        out.append((f"Planes{p}", [(f"planes{p}", q(p), LLAMA_D[p], "oneCorrupt", None,
                                    notes.get(p, f"`min_secure_d_lwe({p})`"))]))
    out.append(("Joint", [("pt6n2560Joint", q(6), 2560, "joint", None, "`compact_mlwe`, no custodian corrupt"),
                          ("q5n2048Joint", q(5), 2048, "joint", None, "`bonsai_ternary_pouw`, no custodian corrupt")]))
    out.append(("TwoCorrupt", [("pt6n2560TwoCorrupt", q(6), 2560, "twoCorrupt", None, "`compact_mlwe`, two custodians corrupt"),
                               ("q5n2048TwoCorrupt", q(5), 2048, "twoCorrupt", None, "`bonsai_ternary_pouw`, two custodians corrupt")]))
    return out


def lean_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def lean_params(P):
    return f"⟨{P.n}, {P.q}, {P.ss.numerator}, {P.ss.denominator}, {P.se.numerator}, {P.se.denominator}⟩"


def row_params(q, n, view):
    k = VIEW[view]
    w = share_sum(CMLWE_SHARE, k)
    return Params(n, q, variance(w), variance(share_sum(CMLWE_NOISE, k))), w, k



# Kernel work per declaration. Evaluating a block costs about one `advLo` per block size it scans
# (12-17 ms each in the kernel) plus about 1/24 of that per band; peak memory grows with the work of
# the declaration. Blocks are grouped into chunks of at most WORK_BUDGET units, and a block above
# the budget gets its own chunk with its scan split into slices of block sizes (`blockSliceOK`).
WORK_BUDGET = 360


def block_work(betaT, blk):
    ga, nr, blo, nus = blk
    return (betaT - max(blo, 50)) * (1 + len(nus) / 24)


def chunk_plan(betaT, blocks):
    """[(blocks, slices)]: slices is None for a chunk of whole blocks, else [(s, k)] covering
    [50, betaT) for its single block."""
    plan, cur, w = [], [], 0.0
    for blk in blocks:
        bw = block_work(betaT, blk)
        if bw > WORK_BUDGET:
            if cur:
                plan.append((cur, None)); cur, w = [], 0.0
            lo = max(blk[2], 50)
            # as many slices as the work needs, but no more than the block sizes scanned
            n = min(math.ceil(bw / WORK_BUDGET), betaT - lo)
            need(n >= 1, (betaT, blk[:3]))
            cuts = [lo + (betaT - lo) * j // n for j in range(n + 1)]
            slices = [(50, cuts[1] - 50)] + [(cuts[j], cuts[j + 1] - cuts[j]) for j in range(1, n)]
            need(all(k > 0 for _, k in slices) and sum(k for _, k in slices) == betaT - 50, (betaT, slices))
            need(all(a + k == b for (a, k), (b, _) in zip(slices, slices[1:])), slices)
            plan.append(([blk], slices))
            continue
        if cur and w + bw > WORK_BUDGET:
            plan.append((cur, None)); cur, w = [], 0.0
        cur.append(blk); w += bw
    if cur:
        plan.append((cur, None))
    return plan


def emit_hybrid_blocks(pre, wname, betaT, blocks, out):
    """`{pre}.blocks{i}` chunk definitions and `{pre}.blocks` as their right-nested append."""
    plan = chunk_plan(betaT, blocks)
    mk = lambda blk: f"mkBlock {wname} {blk[0]} {blk[1]} {blk[2]} {lean_list(blk[3])}"
    for i, (ch, slices) in enumerate(plan):
        if slices is None:
            out.append(f"\ndef {pre}.blocks{i} : List Block :=\n  [" + ",\n   ".join(mk(b) for b in ch) + "]")
        else:
            out.append(f"\ndef {pre}.blocks{i}.b : Block :=\n  {mk(ch[0])}")
            out.append(f"\ndef {pre}.blocks{i} : List Block := [{pre}.blocks{i}.b]")
    names = [f"{pre}.blocks{i}" for i in range(len(plan))]
    out.append(f"\ndef {pre}.blocks : List Block :=\n  " + " ++ (".join(names) + ")" * (len(names) - 1))
    return plan


def emit_hybrid_checks(pre, args, plan, out):
    """One `decide +kernel` theorem per chunk (per slice for a sliced block), the prefilter theorem,
    and the joined chunk proof term. `args` is `(P, C, credit, Tnum, Tden, w, betaH, nr0, beta0)`."""
    P, C, credit, tn, tdn, w, bh, nr0, b0 = args
    nchunks = len(plan)
    for i, (ch, slices) in enumerate(plan):
        if slices is None:
            out.append(f"\ntheorem {pre}.hyb{i} :\n    hybridChunkOK {P} {C} {credit} {tn} {tdn} {w} {bh} {nr0} {b0} "
                       f"{pre}.blocks{i} = true := by decide +kernel")
            continue
        for j, (st, k) in enumerate(slices):
            out.append(f"\ntheorem {pre}.hyb{i}.s{j} :\n    blockSliceOK {P} {C} {credit} {tn} {tdn} {w} {pre}.blocks{i}.b "
                       f"{st} {k} = true := by decide +kernel")
        term = f"{pre}.hyb{i}.s{len(slices) - 1}"
        for j in reversed(range(len(slices) - 1)):
            st, k = slices[j]
            rest = sum(kk for _, kk in slices[j + 1:])
            term = (f"(blockSliceOK_join (s' := {slices[j + 1][0]}) (k₂ := {rest}) (k := {k + rest})\n      "
                    f"{pre}.hyb{i}.s{j} {term} rfl rfl)")
        out.append(f"\ntheorem {pre}.hyb{i} :\n    hybridChunkOK {P} {C} {credit} {tn} {tdn} {w} {bh} {nr0} {b0} "
                   f"{pre}.blocks{i} = true :=\n  hybridChunkOK_singleton (blockOK_of_slice (by decide)\n    {term})")
    out.append(f"\ntheorem {pre}.hybPre :\n    hybridPreOK {P} {C} {tn} {tdn} {w} {bh} {nr0} {b0} {pre}.blocks = true "
               f":= by decide +kernel")

    def tail(j):
        return " ++ (".join(f"{pre}.blocks{i}" for i in range(j, nchunks)) + ")" * (nchunks - j - 1)
    # the append arguments are given explicitly: left to unification, `?a ++ ?b =?= {pre}.blocks` makes the
    # elaborator evaluate the list instead of unfolding `{pre}.blocks`
    term = f"{pre}.hyb{nchunks - 1}"
    for i in reversed(range(nchunks - 1)):
        term = f"(hybridChunkOK_append (a := {pre}.blocks{i}) (b := {tail(i + 1)})\n      {pre}.hyb{i} {term})"
    return term


def emit_row(name, q, n, view, fixed, note, sink, summary):
    """`sink(None)`: the row's data; `sink(tag)`: one model's certificate and theorems (separate files)."""
    P, w, k = row_params(q, n, view)
    width = lambda g: 2 if g < 128 else 8
    out = sink(None)
    out.append(f"\n/-! ## `{name}`: {note}\n\n`q = {q}`, `n = {n}`, {view} view ({k} honest shares). -/\n")
    out.append(f"def {name}.params : LweParams := {lean_params(P)}")
    out.append(f"def {name}.weights : List Nat := {lean_list(w)}")
    out.append(f"\ntheorem {name}.view : Views.ViewOK {name}.params {name}.weights {k} := by decide")
    for tag, cname, C in MODELS:
        out = sink(tag)
        s = Fr(C.sieve, DEN)
        if fixed is None:
            pb = primal_min_beta(P, C.kannan)
            td, _ = best(lambda t: dual_bound_ok(P, C, t), (s * pb).__floor__() + Fr(2))
            th, _ = best(lambda t: hybrid_cert(P, C, t, w, width, do_prune=False), td, lo=max(Fr(0), td - 40))
            if th is None:
                th, _ = best(lambda t: hybrid_cert(P, C, t, w, width, do_prune=False), td)
            need(th is not None, f"{name} {tag}: no hybrid threshold up to the dual one")
            cert = hybrid_cert(P, C, th, w, width)
        else:
            pb = beta_T(C, fixed)
            need(primal_min_beta(P, C.kannan, cap=pb) == pb, name)
            td = th = fixed
            need(dual_bound_ok(P, C, td), name)
            cert = hybrid_cert(P, C, th, w, lambda g: 16)
            need(cert is not None, name)
        nr0, b0, blocks = cert
        pre = f"{name}.{tag}"
        plan = emit_hybrid_blocks(pre, f"{name}.weights", beta_T(C, th), blocks, out)
        hch = emit_hybrid_checks(pre, (f"{name}.params", cname, 0, th.numerator, th.denominator, f"{name}.weights",
                                       beta_T(C, th), nr0, b0), plan, out)
        out.append(f"\n/-- `{name}`, {tag}: primal `β ≥ {pb}` ({float(s * pb):.1f} bits), dual `≥ {float(td):.1f}`, "
                   f"hybrid `≥ {float(th):.1f}` bits. -/")
        out.append(f"theorem {pre} :\n    RowBound {name}.params {cname} {name}.weights {pb} "
                   f"({td.numerator}, {td.denominator}) ({th.numerator}, {th.denominator}) :=\n"
                   f"  rowBound_of_parts (βd := {beta_T(C, td)}) (βh := {beta_T(C, th)}) (nr0 := {nr0}) (β0 := {b0})\n"
                   f"    (blocks := {pre}.blocks) (by decide) (by decide +kernel) (by decide) (by decide)\n"
                   f"    (by decide +kernel) (by exact {pre}.hybPre)\n    (by exact {hch})")
        if fixed is None:
            # tightness of the dual threshold under the checker, and of the primal block size under the model
            tn = td + Fr(1, 10)
            out.append(f"\n/-- The dual check does not pass at `{float(tn):.1f}` bits. -/")
            out.append(f"theorem {pre}.dual_check_fails_above :\n    allFrom (dualOK {name}.params {cname} {P.n} "
                       f"{tn.numerator} {tn.denominator}) 50 ({beta_T(C, tn)} - 50) = false := by decide +kernel")
            if tag == "classical":
                m = witness_m(P, C.kannan, pb)
                need(m is not None, f"{name}: no sample count attains the primal block size {pb}")
                out.append(f"\n/-- The primal block size `{pb}` is attained with `m = {m}` samples. -/")
                out.append(f"theorem {name}.primalAttained : PrimalAttainedAt {name}.params {cname} {m} {pb} :=\n"
                           f"  primalAttainedAt_of_witness (by decide) {m} {pb} (by decide) (by decide +kernel)")
        summary.append(dict(row=name, model=tag, q=q, n=n, view=view, primal_beta=pb,
                            primal_bits=float(s * pb), dual_bits=float(td), hybrid_bits=float(th)))
        print(f"{name:22s} {tag:9s} primal beta >= {pb} ({float(s * pb):.1f} b)  dual >= {float(td):.1f}  "
              f"hybrid >= {float(th):.1f}  blocks {len(blocks)}  bands {sum(len(b[3]) for b in blocks)}  "
              f"prefilter nr0 = {nr0}, beta0 = {b0}",
              file=sys.stderr, flush=True)


# ---- primal hybrid (`PrimalHybrid.lean`): guess g coordinates, then primal uSVP on n - g ----

PH_STEP = 8


def ph_gbits(w):
    """`guessBitsLo w`: 2^40 (log2 W - log2 wmax), rounded down."""
    return log2lo(sum(w)) - log2hi(max(w))


def ph_cost_ok(C, T, gb, g0, X):
    """`PhCost`."""
    return 2000 * T.numerator * S <= C.sieve * X * S * T.denominator + 2000 * g0 * gb * T.denominator


_PH_MIN = {}


def ph_min_beta(P, g, kannan):
    need(0 <= g < P.n, (g, P.n))
    key = (P.n, P.q, P.ss, P.se, g, kannan)
    if key not in _PH_MIN:
        _PH_MIN[key] = primal_min_beta(Params(P.n - g, P.q, P.ss, P.se), kannan)
    return _PH_MIN[key]


def ph_rate(C, w):
    """The largest `gb` with `GuessRateOK C w gb`: `guessBitsLo w`, halved (rounded down) under Grover."""
    g = ph_gbits(w)
    return g // 2 if C.grover else g


def ph_cert(P, C, T, w):
    """Blocks `(g0, X)` of width `PH_STEP` with `X` BKZ's least block size at the block's smallest
    dimension, ending with the guess-only block; None if some block's cost falls short of `T`."""
    gb = ph_rate(C, w)
    if gb <= 0:
        return None
    glast = -(-(T.numerator * S) // (gb * T.denominator))
    blocks, g0 = [], 0
    while g0 < glast:
        g1 = min(g0 + PH_STEP, glast)
        X = ph_min_beta(P, g1 - 1, C.kannan)
        if not ph_cost_ok(C, T, gb, g0, X):
            return None
        blocks.append((g0, X))
        g0 = g1
    blocks.append((glast, 0))
    return blocks


def emit_primal_hybrid_row(name, q, n, view, out, summary):
    P, w, k = row_params(q, n, view)
    out.append(f"\n/-! ## `{name}`: primal hybrid -/\n")
    for tag, cname, C in MODELS:
        gb = ph_rate(C, w)
        T, blocks = best(lambda t: ph_cert(P, C, t, w), Fr(400), lo=Fr(50))
        need(T is not None, f"{name} {tag}: no primal-hybrid threshold in [50, 400]")
        pre = f"{name}.{tag}.ph"
        for i, ((g0, X), (g1, _)) in enumerate(zip(blocks, blocks[1:])):
            out.append(f"theorem {pre}.scan{i} :\n    allFrom (primalExcluded ({name}.params.drop {g1 - 1}) {cname}.kannan) 50 "
                       f"({X} - 50) = true := by decide +kernel")
        term = f"(phBlocks_last (by decide +kernel))"
        for i in reversed(range(len(blocks) - 1)):
            term = f"(phBlocks_cons (by decide) (by decide) (by decide) {pre}.scan{i} (by decide +kernel)\n      {term})"
        lst = "[" + ", ".join(f"({g0}, {X})" for g0, X in blocks) + "]"
        out.append(f"\ndef {pre}.blocks : List (Nat × Nat) := {lst}")
        out.append(f"\ntheorem {pre}.ok :\n    PrimalHybridOK {name}.params {cname} {T.numerator} {T.denominator} {name}.weights ({gb})\n"
                   f"      {pre}.blocks :=\n  ⟨by decide, by decide, by decide, by decide +kernel, by decide, by decide +kernel, rfl,\n"
                   f"    {term}⟩")
        out.append(f"\n/-- `{name}`, {tag}: the primal hybrid costs at least `{float(T):.1f}` bits for every guess count. -/")
        out.append(f"theorem {pre} : PrimalHybridBound {name}.params {cname} {name}.weights ({T.numerator}, {T.denominator}) :=\n"
                   f"  primalHybridBound_of_ok (by decide) {pre}.ok")
        # teeth
        tn = T + Fr(1, 10)
        need(ph_cert(P, C, tn, w) is None, f"{name} {tag}: certificate still passes above its threshold")
        bad = next((i for i, (g0, X) in enumerate(blocks) if not ph_cost_ok(C, tn, gb, g0, X)), None)
        need(bad is not None, f"{name} {tag}: no block of the certificate falls short one notch above {float(T)}")
        out.append(f"\n/-- One notch above, the block checker rejects the same certificate (block `g₀ = {blocks[bad][0]}` falls "
                   f"short); it evaluates only up to that block. -/")
        out.append(f"theorem {pre}.check_fails_above :\n    phBlocksCheck {name}.params {cname} {tn.numerator} {tn.denominator} ({gb}) "
                   f"{pre}.blocks = false := by decide +kernel")
        g0, X = blocks[0]
        g1 = blocks[1][0]
        Pd = Params(P.n - (g1 - 1), P.q, P.ss, P.se)
        m = witness_m(Pd, C.kannan, X)
        need(m is not None, f"{name} {tag}: no sample count attains beta = {X} at n = {Pd.n}")
        out.append(f"\n/-- The primal test does not exclude BKZ-`{X}` at dimension `n - {g1 - 1}`: the scan of the first "
                   f"block stops where it must. -/")
        out.append(f"theorem {pre}.scan0_tight :\n    primalExcluded ({name}.params.drop {g1 - 1}) {cname}.kannan {X} = false "
                   f":= by decide +kernel")
        out.append(f"\n/-- The first block's bound is attained: at dimension `n - {g1 - 1}`, BKZ-`{X}` with `m = {m}` "
                   f"samples satisfies the primal condition. -/")
        out.append(f"theorem {pre}.first_block_attained :\n    PrimalAttainedAt ({name}.params.drop {g1 - 1}) {cname} {m} {X} :=\n"
                   f"  primalAttainedAt_of_witness (by decide) {m} {X} (by decide) (by decide +kernel)")
        if C.grover:
            out.append(f"\n/-- Under Grover the certificate may not use the classical guessing rate `{ph_gbits(w)}`. -/")
            out.append(f"theorem {pre}.rate_halved :\n    ¬ GuessRateOK {cname} {name}.weights ({ph_gbits(w)}) := by decide +kernel")
        summary.append(dict(row=name, model=tag, attack="primal_hybrid", bits=float(T), blocks=len(blocks)))
        print(f"{name:22s} {tag:9s} primal hybrid >= {float(T):.1f}  blocks {len(blocks)}  binding g0 = {blocks[bad][0]}",
              file=sys.stderr, flush=True)


P61 = (1 << 61) - (1 << 54) + 1
RING_MODELS = (("classical", "validationClassical", Model(584, zeta=0, eps=0, kannan=True)),
               ("quantum", "validationQuantum", Model(514, zeta=0, eps=0, kannan=True, grover=True)))


def ring_groups():
    """Rows of `validation/concrete_lattice_estimator.py` over C_127^(7)[Y]/(Y^ny + 1), rank 18 ny.
    (file, [(name, q, n, var_s, var_e, secret weights, Lean term for the error weights, |Aut|, note,
    (share, honest) or None)])."""
    q6 = math.prod(LLAMA_PRIMES[:6])
    tm = (1 << 27) * P61
    ring = [
        ("tmhssN2304", tm, 2304, Fr(2, 3), Fr(1, 2), [1, 1, 1], "[1, 2, 1]", 2304,
         "TM-HSS half-size ring, `q = 2^27 p61`; uniform ternary secret, bit-minus-bit error", None),
        ("tmhssN4608", tm, 4608, Fr(2, 3), Fr(1, 2), [1, 1, 1], "[1, 2, 1]", 4608,
         "TM-HSS deployed ring, `q = 2^27 p61`; uniform ternary secret, bit-minus-bit error", None),
        ("tier2RingFhe", P61, 4608, Fr(2, 3), Fr(21, 2), [1, 1, 1], "(Views.shareSum [1, 2, 1] 21)", 4608,
         "`ring_fhe.rs`, `q = p61`; uniform ternary secret, centred binomial error `cbd21`", None),
        ("bonsai4Plane", 257 * 251 * 241 * 239, 2304, Fr(2, 3), Fr(3, 4), [1, 1, 1],
         "(Views.shareSum Views.cmlweNoise 3)", 2304,
         "4-plane variant of the Tier-1 ring; uniform ternary secret, three quarter-ternary error draws", None),
    ]
    tier1 = []
    for view, k in (("Joint", 3), ("OneCorrupt", 2), ("TwoCorrupt", 1)):
        # `pt6_ternary`: every share coefficient and per-party noise uniform on {-1, 0, 1}
        w = share_sum([1, 1, 1], k)
        tier1.append((f"tier1{view}", q6, 2304, variance(w), Fr(2 * k, 3), w, f"(Views.shareSum [1, 1, 1] {k})",
                      2304, f"`subring_ct_pt.rs` Tier-1, `Q_PT6`, {k} honest share{'s' if k > 1 else ''} "
                      f"and per-party noise{'s' if k > 1 else ''} (weights `1 : 1 : 1` each)", ("[1, 1, 1]", k)))
    return [("Ring", ring), ("Tier1", tier1)]


def emit_ring_row(name, q, n, ss, se, w, noise, aut, note, shares, sink, summary):
    P = Params(n, q, ss, se)
    width = lambda g: 2 if g < 128 else 8
    out = sink(None)
    out.append(f"\n/-! ## `{name}`: {note}\n\n`q = {q}`, `n = {n}`, `|Aut| = {aut}`. -/\n")
    out.append(f"def {name}.params : LweParams := {lean_params(P)}")
    out.append(f"def {name}.weights : List Nat := {lean_list(w)}")
    out.append(f"\ntheorem {name}.dist : Views.VarOK {name}.params {name}.weights {noise} := by decide")
    if shares is not None:
        out.append(f"\ntheorem {name}.shares : {name}.weights = Views.shareSum {shares[0]} {shares[1]} := by decide")
    for tag, cname, C0 in RING_MODELS:
        out = sink(tag)
        C = C0.with_aut(aut)
        s = Fr(C.sieve, DEN)
        pb = primal_min_beta(P, C.kannan)
        td, _ = best(lambda t: dual_bound_ok(P, C, t), (s * pb).__floor__() + Fr(2))
        th, _ = best(lambda t: hybrid_cert(P, C, t, w, width, do_prune=False), td, lo=max(Fr(0), td - 40))
        if th is None:
            th, _ = best(lambda t: hybrid_cert(P, C, t, w, width, do_prune=False), td)
        nr0, b0, blocks = hybrid_cert(P, C, th, w, width)
        pre = f"{name}.{tag}"
        plan = emit_hybrid_blocks(pre, f"{name}.weights", beta_T(C, th), blocks, out)
        hch = emit_hybrid_checks(pre, (f"{name}.params", cname, f"(log2Hi {aut})", th.numerator, th.denominator,
                                       f"{name}.weights", beta_T(C, th), nr0, b0), plan, out)
        out.append(f"\n/-- `{name}`, {tag}: primal `β ≥ {pb}` ({float(s * pb):.1f} bits), dual `≥ {float(td):.1f}`, "
                   f"hybrid `≥ {float(th):.1f}` bits. -/")
        out.append(f"theorem {pre} :\n    RowBoundAut {name}.params {cname} {aut} {name}.weights {pb} "
                   f"({td.numerator}, {td.denominator}) ({th.numerator}, {th.denominator}) :=\n"
                   f"  rowBoundAut_of_parts (βd := {beta_T(C, td)}) (βh := {beta_T(C, th)}) (nr0 := {nr0}) (β0 := {b0})\n"
                   f"    (blocks := {pre}.blocks) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)\n"
                   f"    (by decide +kernel) (by exact {pre}.hybPre)\n    (by exact {hch})")
        if tag == "classical":
            m = witness_m(P, C.kannan, pb)
            need(m is not None, f"{name}: no sample count attains the primal block size {pb}")
            out.append(f"\n/-- The primal block size `{pb}` is attained with `m = {m}` samples. -/")
            out.append(f"theorem {name}.primalAttained : PrimalAttainedAt {name}.params {cname} {m} {pb} :=\n"
                       f"  primalAttainedAt_of_witness (by decide) {m} {pb} (by decide) (by decide +kernel)")
            if C.sieve * pb < DEN * TARGET_BITS:
                out.append(f"\n/-- Finding: this row has an explicit primal attack below {TARGET_BITS} bits "
                           f"({float(s * pb):.1f}). -/")
                out.append(f"theorem {name}.primalAttackBelow{TARGET_BITS} :\n    PrimalAttackBelow {name}.params {cname} "
                           f"{TARGET_BITS} :=\n  primalAttackBelow_of_witness (by decide) {m} {pb} (by decide) "
                           f"(by decide +kernel) (by decide)")
        summary.append(dict(row=name, model=tag, q=q, n=n, aut=aut, primal_beta=pb,
                            primal_bits=float(s * pb), dual_bits=float(td), hybrid_bits=float(th)))
        print(f"{name:22s} {tag:9s} primal beta >= {pb} ({float(s * pb):.1f} b)  dual >= {float(td):.1f}  "
              f"hybrid >= {float(th):.1f}  blocks {len(blocks)}  bands {sum(len(b[3]) for b in blocks)}  "
              f"prefilter nr0 = {nr0}, beta0 = {b0}", file=sys.stderr, flush=True)


def emit_teeth(out):
    """For each plane count with a tight row: the largest dimension d - 512 k at which the model itself
    has a primal attack below the target, as an explicit (m, beta)."""
    C = MODELS[0][2]
    out.append("\n/-! ## Teeth: a smaller dimension admits an explicit primal attack below "
               f"{TARGET_BITS} bits -/\n")
    for p in range(5, 10):
        q = math.prod(LLAMA_PRIMES[:p])
        n = LLAMA_D[p]
        while True:
            n -= 512
            need(n > 0, f"planes {p}: no dimension below the shipped one admits a primal attack")
            P, _, _ = row_params(q, n, "oneCorrupt")
            pb = primal_min_beta(P, C.kannan)
            m = witness_m(P, C.kannan, pb)
            if m is not None and C.sieve * pb < DEN * TARGET_BITS:
                break
        notch = (LLAMA_D[p] - n) // 512
        out.append(f"/-- `planes = {p}` at `d = {n}` ({notch} step{'s' if notch > 1 else ''} of 512 below the shipped "
                   f"`{LLAMA_D[p]}`): BKZ-{pb} with `m = {m}` samples succeeds, {float(Fr(C.sieve, DEN) * pb):.1f} bits. -/")
        out.append(f"theorem planes{p}.rejects_d{n} : PrimalAttackBelow {lean_params(P)} spikeClassical {TARGET_BITS} :=\n"
                   f"  primalAttackBelow_of_witness (by decide) {m} {pb} (by decide) (by decide +kernel) (by decide)\n")
        print(f"tooth planes{p}: d = {n}, beta = {pb}, m = {m}", file=sys.stderr, flush=True)


HEADER = """import Hfhss.ConcreteSecurity.Rows

/-!
# {title}

Generated by `validation/lattice_bound_certificates.py`. The script searches for thresholds and
certificates and is not trusted: every theorem below is closed by kernel evaluation of the Lean
checkers (`decide +kernel`), whose soundness is proved in `Primal.lean`, `Dual.lean`, `Hybrid.lean`.
-/

-- With asynchronous elaboration the data of every checked declaration stays resident until the end
-- of the file, so the file's peak memory grows with its number of kernel evaluations (a file whose
-- declarations each check in under 1.8 GB peaked at 3.0 GB). Synchronous elaboration frees each one.
set_option Elab.async false

namespace Hfhss.ConcreteSecurity.Shipped

open Hfhss.ConcreteSecurity
"""
FOOTER = "\nend Hfhss.ConcreteSecurity.Shipped\n"


def main():
    import os
    ap = argparse.ArgumentParser()
    ap.add_argument("--group", nargs="*", default=None, help="only these files (e.g. Planes6 Teeth)")
    ap.add_argument("--lean-dir", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lean",
                                                       "Hfhss", "ConcreteSecurity", "Shipped"))
    args = ap.parse_args()
    os.makedirs(args.lean_dir, exist_ok=True)
    summary = []

    def write_group(fname, kind, rws, emit):
        """`Shipped/<fname>/<row>.lean` (data), `Shipped/<fname>/<row>_<model>.lean` (one model's
        certificate and theorems) and `Shipped/<fname>.lean` importing them: the kernel's memory grows
        with the declarations of a file, so each model's evaluations get a file of their own."""
        sub = os.path.join(args.lean_dir, fname)
        os.makedirs(sub, exist_ok=True)
        mods = []
        for row in rws:
            name = row[0]
            bufs = {}
            emit(*row, lambda tag: bufs.setdefault(tag, []), summary)
            base = f"Hfhss.ConcreteSecurity.Shipped.{fname}.{name}"
            with open(os.path.join(sub, name + ".lean"), "w") as fh:
                fh.write("\n".join([HEADER.format(title=f"Shipped {kind} row `{name}`: data "
                                                         f"(`ConcreteSecurity/Shipped/{fname}/{name}.lean`)")]
                                    + bufs[None]) + "\n" + FOOTER)
            for tag in [t for t in bufs if t is not None]:
                with open(os.path.join(sub, f"{name}_{tag}.lean"), "w") as fh:
                    fh.write("\n".join([HEADER.replace("import Hfhss.ConcreteSecurity.Rows", f"import {base}")
                                        .format(title=f"Shipped {kind} row `{name}`, {tag} "
                                                      f"(`ConcreteSecurity/Shipped/{fname}/{name}_{tag}.lean`)")]
                                        + bufs[tag]) + "\n" + FOOTER)
                mods.append(f"{base}_{tag}")
        with open(os.path.join(args.lean_dir, fname + ".lean"), "w") as fh:
            fh.write("".join(f"import {m}\n" for m in mods)
                     + f"\n/-!\n# Shipped {kind} rows: `{fname}` (`ConcreteSecurity/Shipped/{fname}.lean`)\n\n"
                     f"Generated by `validation/lattice_bound_certificates.py`: the rows of this group, one file per\n"
                     f"row and model under `Shipped/{fname}/`.\n-/\n")

    for fname, rws in groups():
        if args.group is not None and fname not in args.group:
            continue
        write_group(fname, "lattice", rws, emit_row)
    for fname, rws in ring_groups():
        if args.group is not None and fname not in args.group:
            continue
        write_group(fname, "ring", rws, emit_ring_row)
    if args.group is None or "PrimalHybridRows" in args.group:
        out = [HEADER.replace("import Hfhss.ConcreteSecurity.Rows",
                              "import Hfhss.ConcreteSecurity.Shipped.Planes6\nimport Hfhss.ConcreteSecurity.PrimalHybrid")
               .format(title="Primal hybrid for the deployed row (`ConcreteSecurity/Shipped/PrimalHybridRows.lean`)")
               .replace("`Primal.lean`, `Dual.lean`, `Hybrid.lean`", "`Primal.lean` and `PrimalHybrid.lean`")]
        emit_primal_hybrid_row("planes6", math.prod(LLAMA_PRIMES[:6]), LLAMA_D[6], "oneCorrupt", out, summary)
        with open(os.path.join(args.lean_dir, "PrimalHybridRows.lean"), "w") as fh:
            fh.write("\n".join(out) + "\n" + FOOTER)
    if args.group is None or "Teeth" in args.group:
        out = [HEADER.format(title="Teeth for the plane table (`ConcreteSecurity/Shipped/Teeth.lean`)")]
        emit_teeth(out)
        with open(os.path.join(args.lean_dir, "Teeth.lean"), "w") as fh:
            fh.write("\n".join(out) + FOOTER)


if __name__ == "__main__":
    main()
