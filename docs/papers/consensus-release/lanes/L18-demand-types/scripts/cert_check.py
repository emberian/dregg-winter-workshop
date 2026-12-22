#!/usr/bin/env python3
"""L18: is a per-dot local check a sound and complete equilibrium certificate?

Certificate: price p, and for every dot a good in {0 (reject), 1..K}.
Local check per dot: the chosen good attains max_i (b_i - p_i) over i in {0..K} (b_0 = p_0 = 0).
Global check: the signed counts per good sum to the supply t.

Stdlib only.  Run: python3 -I cert_check.py [seed]
"""
import itertools
import random
import sys


def argmax_goods(b, p):
    s = [0] + [bi - pi for bi, pi in zip(b, p)]
    m = max(s)
    return [i for i, v in enumerate(s) if v == m]


def u_from_dots(dots, K):
    u = {}
    for assign in itertools.product(range(K + 1), repeat=len(dots)):
        x = [0] * K
        val = 0
        for b, a in zip(dots, assign):
            if a:
                x[a - 1] += 1
                val += b[a - 1]
        x = tuple(x)
        u[x] = max(u.get(x, val), val)
    return u


def dem(u, p):
    best = max(v - sum(a * b for a, b in zip(p, x)) for x, v in u.items())
    return {x for x, v in u.items() if v - sum(a * b for a, b in zip(p, x)) == best}


def per_dot_bundles(bids, p, K):
    """All signed bundles reachable by letting each dot independently pick a good it demands."""
    out = set()
    for choice in itertools.product(*[argmax_goods(b, p) for b, _ in bids]):
        x = [0] * K
        for (b, w), c in zip(bids, choice):
            if c:
                x[c - 1] += w
        out.add(tuple(x))
    return out


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 18
    rng = random.Random(seed)
    # (1) positive dots only: per-dot bundles == demand set, at every price
    for K, T, n in ((2, 8, 400), (3, 5, 200)):
        bad = 0
        for _ in range(n):
            dots = [tuple(rng.randint(0, T) for _ in range(K)) for _ in range(rng.randint(1, 4))]
            u = u_from_dots(dots, K)
            bids = [(d, 1) for d in dots]
            for p in itertools.product(range(T + 2), repeat=K):
                if per_dot_bundles(bids, p, K) != dem(u, p):
                    bad += 1
        print(f"positive dots, K={K}: per-dot argmax choices generate exactly the owner's demand set at every grid price: {bad == 0} ({n} random bid lists, prices 0..{T + 1})")
    # (2) with a negative dot (BGKL Example 2): the per-dot check accepts bundles outside the demand set
    bob = [((2, 4), 1), ((4, 2), 1), ((4, 4), -1), ((6, 6), 1)]
    ub = {(0, 0): 0, (1, 0): 6, (0, 1): 6, (2, 0): 8, (0, 2): 8, (1, 1): 10}
    unsound = []
    for p in itertools.product(range(9), repeat=2):
        extra = per_dot_bundles(bob, p, 2) - dem(ub, p)
        if extra:
            unsound.append((p, sorted(extra)))
    print(f"BGKL Example 2 (one negative dot): prices in 0..8^2 where per-dot choices reach a bundle outside the demand set: {len(unsound)}")
    for p, ex in unsound[:6]:
        print(f"   p={p}: accepted but not demanded: {ex}; true demand set: {sorted(dem(ub, p))}")
    # is the per-dot set always a superset (complete)?
    incomplete = [p for p in itertools.product(range(9), repeat=2) if not dem(ub, p) <= per_dot_bundles(bob, p, 2)]
    print(f"   prices where some demanded bundle is NOT reachable per-dot: {len(incomplete)}")


if __name__ == "__main__":
    main()
