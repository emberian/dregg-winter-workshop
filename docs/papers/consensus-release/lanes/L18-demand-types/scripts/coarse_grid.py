#!/usr/bin/env python3
"""L18: what a COARSE grid release of the aggregate indirect utility reveals.

Take the (K+1)-th mixed difference at stride s (differences of the released values only).
Its response to one dot at b is a bump w_s(b - p).  Check: the bump is nonnegative, has finite support,
and its translates by s*Z^K sum to a constant (a partition of unity up to scale), so the coarse release is
the vector of bump-weighted dot counts.

Stdlib only.  Run: python3 -I coarse_grid.py
"""
import itertools


def ell(b, p):
    return max(0, max(bi - pi for bi, pi in zip(b, p)))


def Dstride(K, s, b, p):
    """(Delta^s_{e_1} ... Delta^s_{e_K} Delta^s_{1}) ell_b at p, with Delta^s_v h(p) = h(p + s v) - h(p)."""
    ops = [tuple(1 if k == i else 0 for k in range(K)) for i in range(K)] + [tuple([1] * K)]
    tot = 0
    for signs in itertools.product((0, 1), repeat=len(ops)):
        q = list(p)
        for sg, v in zip(signs, ops):
            if sg:
                q = [a + s * c for a, c in zip(q, v)]
        tot += (-1) ** (len(ops) - sum(signs)) * ell(b, q)
    return tot


for K in (1, 2, 3):
    for s in (1, 2, 3, 4):
        R = 3 * s + 2
        zero = tuple([0] * K)
        bump = {}
        for b in itertools.product(range(-R, R + 1), repeat=K):
            v = Dstride(K, s, b, zero)   # response at coarse point 0 to a dot at b
            if v:
                bump[b] = v
        nonneg = all(v >= 0 for v in bump.values())
        # partition of unity: for any dot position b, sum over coarse points p in s*Z^K of response
        sums = set()
        for b in itertools.product(range(0, s), repeat=K):
            tot = 0
            for c in itertools.product(range(-6, 7), repeat=K):
                p = tuple(s * ci for ci in c)
                tot += Dstride(K, s, b, p)
            sums.add(tot)
        lo = tuple(min(b[i] for b in bump) for i in range(K))
        hi = tuple(max(b[i] for b in bump) for i in range(K))
        print(f"K={K} stride={s}: bump support box {lo}..{hi}, {len(bump)} points, max weight {max(bump.values())}, nonnegative {nonneg}, sum over coarse translates = {sorted(sums)}")
