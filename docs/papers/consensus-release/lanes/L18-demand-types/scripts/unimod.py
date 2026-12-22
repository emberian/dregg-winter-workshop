#!/usr/bin/env python3
"""L18: unimodularity of candidate demand types, and the hotel-room failure.

Stdlib only.  Run:  python3 -I unimod.py

Test used: Baldwin-Klemperer 2019, Corollary 4.5: if the vectors of D span R^n, equilibrium is
guaranteed for all concave valuations of type D iff every n-subset has determinant in {0,+1,-1}.
Every set below contains or spans R^n; `spans` is reported.
"""
import itertools
from fractions import Fraction


def det(rows):
    n = len(rows)
    m = [[Fraction(x) for x in r] for r in rows]
    d = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if m[r][c] != 0), None)
        if piv is None:
            return 0
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            d = -d
        d *= m[c][c]
        for r in range(c + 1, n):
            f = m[r][c] / m[c][c]
            if f:
                m[r] = [a - f * b for a, b in zip(m[r], m[c])]
    return int(d)


def check(name, vecs):
    vecs = sorted(set(tuple(v) for v in vecs))
    n = len(vecs[0])
    worst, witness, spans = 0, None, False
    for sub in itertools.combinations(vecs, n):
        d = abs(det(sub))
        if d:
            spans = True
        if d > worst:
            worst, witness = d, sub
    verdict = "UNIMODULAR" if worst <= 1 and spans else ("not unimodular" if spans else "does not span (test inapplicable)")
    print(f"{name:<74} n={n:<2} |D|/2={len(vecs):<3} max|det|={worst}  {verdict}")
    if worst > 1:
        print(f"      witness: {witness}")
    return worst


def e(n, i):
    return tuple(1 if k == i else 0 for k in range(n))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def vsum(vs, n):
    out = [0] * n
    for v in vs:
        out = [a + b for a, b in zip(out, v)]
    return tuple(out)


def strong_subst(n):
    return [e(n, i) for i in range(n)] + [sub(e(n, i), e(n, j)) for i in range(n) for j in range(i + 1, n)]


def intervals(n):
    return [vsum([e(n, k) for k in range(i, j + 1)], n) for i in range(n) for j in range(i, n)]


print("== classes named in Baldwin-Klemperer 2019 ==")
for n in (2, 3, 4, 5):
    check(f"strong substitutes: e_i, e_i - e_j", strong_subst(n))
check("hotel rooms: (1,-1),(1,0),(0,1) with the complement (1,1)", [(1, -1), (1, 0), (0, 1), (1, 1)])
check("B&K sec 6.1 4x9 'specialists + supervisor' matrix D (pure complements)",
      [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)])
check("B&K sec 6.1: (1,-3),(1,-4),(0,1)", [(1, -3), (1, -4), (0, 1)])
for n in (3, 4, 5):
    check(f"consecutive games: all intervals sum_(k=i..j) e_k", intervals(n))
for n in (3, 4, 5):
    cyc = [vsum([e(n, i), e(n, (i + 1) % n)], n) for i in range(n)]
    check(f"circular ones: e_i + e_(i+1 mod n)  (B&K: guaranteed iff n even)", cyc)

print("\n== dClutch simplex market (n outcomes; complete set = all-ones) ==")
for n in (2, 3, 4, 5, 6):
    check("single-Egg limit orders + complete-set split/merge: e_i, 1", [e(n, i) for i in range(n)] + [tuple([1] * n)])
check("... + DUAL_IS_THE_MEASURE sec 6.3 baskets (1,2,0),(0,1,2)", [e(3, i) for i in range(3)] + [(1, 1, 1), (1, 2, 0), (0, 1, 2)])
for n in (3, 4, 5, 6):
    check("... + every interval basket (digital range claims)", [e(n, i) for i in range(n)] + intervals(n))
for n in (4, 5):
    check("... + every 0/1 basket (arbitrary event claims)",
          [e(n, i) for i in range(n)] + [v for v in itertools.product((0, 1), repeat=n) if sum(v) >= 2])
for n in (2, 3, 4):
    check("... + one-for-one OR bids between outcomes: e_i - e_j", strong_subst(n) + [tuple([1] * n)])
check("... + interval baskets + a call-spread ramp (0,1,2)", [e(3, i) for i in range(3)] + intervals(3) + [(0, 1, 2)])

print("\n== energy: goods are (node, period); index = node*T + period ==")


def g(N, T, a, t):
    return e(N * T, a * T + t)


for N, T in ((2, 2), (2, 3), (3, 2)):
    n = N * T
    units = [g(N, T, a, t) for a in range(N) for t in range(T)]
    transport = [sub(g(N, T, a, t), g(N, T, b, t)) for t in range(T) for a in range(N) for b in range(a + 1, N)]
    storage = [sub(g(N, T, a, t), g(N, T, a, s)) for a in range(N) for t in range(T) for s in range(t + 1, T)]
    blocks = [vsum([g(N, T, a, k) for k in range(i, j + 1)], n) for a in range(N) for i in range(T) for j in range(i + 1, T)]
    check(f"N={N},T={T}: unit lots + lossless transport + lossless storage", units + transport + storage)
    check(f"N={N},T={T}: unit lots + consecutive-hour blocks at one node (no network)", units + blocks)
    check(f"N={N},T={T}: unit lots + blocks + storage (no network)", units + blocks + storage)
    check(f"N={N},T={T}: unit lots + blocks + transport", units + blocks + transport)

print("\n== the hotel example (B&K sec 1, 4.2.1): no equilibrium at supply (1,1) ==")
us = {(0, 0): 0, (1, 0): 40, (0, 1): 30, (1, 1): 40}   # max(40 x1, 30 x2)
uc = {(0, 0): 0, (1, 0): 0, (0, 1): 0, (1, 1): 50}     # min(50 x1, 50 x2)
uc2 = {(0, 0): 0, (1, 0): 0, (0, 1): 0, (1, 1): 100}   # min(100 x1, 100 x2)


def dem(u, p):
    best = max(v - p[0] * x[0] - p[1] * x[1] for x, v in u.items())
    return [x for x, v in u.items() if v - p[0] * x[0] - p[1] * x[1] == best]


for label, c in (("u_c = min(50x1,50x2)", uc), ("u_c* = min(100x1,100x2)", uc2)):
    for supply in ((1, 1), (2, 1), (1, 2), (1, 0), (0, 1), (2, 2), (0, 0)):
        eq = [(p1, p2) for p1 in range(0, 121) for p2 in range(0, 121)
              if any((a[0] + b[0], a[1] + b[1]) == supply for a in dem(us, (p1, p2)) for b in dem(c, (p1, p2)))]
        print(f"  u_s = max(40x1,30x2), {label}, supply {supply}: integer equilibrium prices in 0..120^2: {len(eq)}" + (f", e.g. {eq[0]}" if eq else ""))
# half-integer prices too, for supply (1,1) with u_c
eq = [(p1 / 2, p2 / 2) for p1 in range(0, 241) for p2 in range(0, 241)
      if any((a[0] + b[0], a[1] + b[1]) == (1, 1) for a in dem(us, (p1 / 2, p2 / 2)) for b in dem(uc, (p1 / 2, p2 / 2)))]
print(f"  u_s, u_c, supply (1,1), half-integer prices: {len(eq)}")
print(f"  aggregate demand at (30,20): {sorted(set((a[0] + b[0], a[1] + b[1]) for a in dem(us, (30, 20)) for b in dem(uc, (30, 20))))}  (B&K: (1,0),(0,1),(2,1),(1,2))")
