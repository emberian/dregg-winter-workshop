#!/usr/bin/env python3
"""L18 extra checks.  Stdlib only.  Run: python3 -I extra_checks.py [seed]

(1) Hotel example: the Lyapunov function has minimisers although no equilibrium exists at supply (1,1);
    at a minimiser the supply is in the convex hull of aggregate demand but not in aggregate demand.
(2) Least-price test: a minimiser p of g is the componentwise-least minimiser iff g(p - chi_S) > g(p) for all nonempty S.
"""
import importlib.util
import itertools
import os
import random
import sys

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("pma", os.path.join(here, "pma_experiment.py"))
pma = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pma)

us = {(0, 0): 0, (1, 0): 40, (0, 1): 30, (1, 1): 40}
uc = {(0, 0): 0, (1, 0): 0, (0, 1): 0, (1, 1): 50}
t = (1, 1)
g = {}
for p in itertools.product(range(0, 81), repeat=2):
    g[p] = pma.demand_set(us, p)[0] + pma.demand_set(uc, p)[0] + t[0] * p[0] + t[1] * p[1]
m = min(g.values())
arg = sorted(p for p in g if g[p] == m)
print(f"hotel, supply (1,1): min of Lyapunov function over integer prices 0..80^2 = {m}; minimisers: {arg}")
for p in arg:
    D = sorted({(a[0] + b[0], a[1] + b[1]) for a in pma.demand_set(us, p)[1] for b in pma.demand_set(uc, p)[1]})
    print(f"   at {p}: aggregate demand {D}; supply in it: {t in D}")
# brute-force welfare for comparison
best = max(us[a] + uc[b] for a in us for b in uc if (a[0] + b[0], a[1] + b[1]) == t)
print(f"   best integer welfare at supply (1,1) = {best}; Lyapunov minimum = {m} (a gap means no equilibrium)")

seed = int(sys.argv[1]) if len(sys.argv) > 1 else 18
rng = random.Random(seed)
for K, T, n in ((2, 10, 200), (3, 7, 100)):
    ok = tot = 0
    for _ in range(n):
        agents, tt = pma.random_instance(rng, K, T, 3, 3 if K == 2 else 2, K == 2 and rng.random() < 0.5)
        bids = [bw for b, _ in agents for bw in b]

        def gv(p):
            return pma.f_bids(bids, p) + sum(a * b for a, b in zip(tt, p))
        pts = list(pma.grid(T, K))
        vals = {p: gv(p) for p in pts}
        mn = min(vals.values())
        mins = [p for p in pts if vals[p] == mn]
        lo = tuple(min(p[i] for p in mins) for i in range(K))
        for p in mins:
            test = all(gv(pma.add(p, S, -1)) > mn for S in pma.subsets(K))
            tot += 1
            ok += (test == (p == lo))
    print(f"K={K}: 'no downward neighbour is a minimiser' identifies the least minimiser: {ok}/{tot} minimisers over {n} books")
