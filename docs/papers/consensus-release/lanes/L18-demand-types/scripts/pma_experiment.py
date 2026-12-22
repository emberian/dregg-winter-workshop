#!/usr/bin/env python3
"""L18 experiment: product-mix ("dot") bids, Lyapunov minimisation, brute-force
Walrasian equilibrium, and what a grid release of the aggregate reveals.

Stdlib only.  Run:  python3 -I pma_experiment.py [seed]

Objects (notation follows Baldwin-Goldberg-Klemperer-Lock, arXiv 1909.07313):
  dot / bid  b = (b_1..b_K ; w),  w in {+1,-1}
  indirect utility of a bid list  f_B(p) = sum_b w(b) * max(0, max_i (b_i - p_i))   [their eq. (3)]
  Lyapunov function               g_t(p) = f_B(p) + t.p                              [their eq. (5)]
"""
import itertools
import random
import sys
from collections import Counter

# ----------------------------------------------------------------- basics

def f_bids(bids, p):
    """Indirect utility of a bid list at price p (BGKL eq. 3)."""
    return sum(w * max(0, max(bi - pi for bi, pi in zip(b, p))) for b, w in bids)


def valuation_from_positive_dots(dots, K):
    """Brute force u(x) = best assignment of each dot to one good or to 'reject'
    with exactly x_i dots on good i.  Returns dict bundle -> value."""
    u = {}
    for assign in itertools.product(range(K + 1), repeat=len(dots)):  # 0 = reject
        x = [0] * K
        val = 0
        for b, a in zip(dots, assign):
            if a:
                x[a - 1] += 1
                val += b[a - 1]
        x = tuple(x)
        if x not in u or val > u[x]:
            u[x] = val
    return u


def demand_set(u, p):
    best = None
    out = []
    for x, v in u.items():
        s = v - sum(pi * xi for pi, xi in zip(p, x))
        if best is None or s > best:
            best, out = s, [x]
        elif s == best:
            out.append(x)
    return best, out


def minkowski(sets):
    acc = {tuple([0] * len(sets[0][0]))}
    for S in sets:
        acc = {tuple(a + b for a, b in zip(x, y)) for x in acc for y in S}
    return acc


def grid(T, K):
    return itertools.product(range(T + 1), repeat=K)


def subsets(K):
    for r in range(1, K + 1):
        for S in itertools.combinations(range(K), r):
            yield S


def add(p, S, s=1):
    q = list(p)
    for i in S:
        q[i] += s
    return tuple(q)

# BGKL Example 2 ("Bob"): bids {(2,4;+1),(4,2;+1),(4,4;-1),(6,6;+1)},
# valuation u(0,1)=u(1,0)=6, u(0,2)=u(2,0)=8, u(1,1)=10, u(0,0)=0.
BOB_BIDS = [((2, 4), 1), ((4, 2), 1), ((4, 4), -1), ((6, 6), 1)]
BOB_U = {(0, 0): 0, (1, 0): 6, (0, 1): 6, (2, 0): 8, (0, 2): 8, (1, 1): 10}


def shifted_bob(c):
    bids = [((b[0] + c[0], b[1] + c[1]), w) for b, w in BOB_BIDS]
    u = {x: v + c[0] * x[0] + c[1] * x[1] for x, v in BOB_U.items()}
    return bids, u

# ----------------------------------------------------------------- one instance

def random_instance(rng, K, T, n_agents, max_dots, with_bob):
    agents = []  # (bids, u)
    for _ in range(n_agents):
        nd = rng.randint(1, max_dots)
        dots = [tuple(rng.randint(0, T - 1) for _ in range(K)) for _ in range(nd)]
        agents.append(([(d, 1) for d in dots], valuation_from_positive_dots(dots, K)))
    if with_bob and K == 2:
        c = (rng.randint(0, T - 7), rng.randint(0, T - 7))
        agents.append(shifted_bob(c))
    # supply: any bundle in the aggregate domain, found as a sum of one bundle per agent
    t = [0] * K
    for _, u in agents:
        x = rng.choice(list(u))
        t = [a + b for a, b in zip(t, x)]
    t = tuple(t)
    # auctioneer: buys back unsold units at price 0 (BGKL sec. 2.5 places ||t||_1+1 bids at 0;
    # ||t||_1 suffice here because supply never exceeds what the bidders can take)
    nz = sum(t)
    zdots = [tuple([0] * K)] * nz
    u0 = {x: 0 for x in itertools.product(range(nz + 1), repeat=K) if sum(x) <= nz}
    agents.append(([(d, 1) for d in zdots], u0))
    return agents, t


def analyse(agents, t, K, T):
    out = {}
    all_bids = [bw for bids, _ in agents for bw in bids]
    pts = list(grid(T, K))
    # (1) dots <-> valuations: f from the bid list equals max_x u(x) - p.x for each agent
    ok = True
    for bids, u in agents:
        for p in pts:
            if f_bids(bids, p) != demand_set(u, p)[0]:
                ok = False
    out["dots_match_valuation"] = ok
    # (2) brute-force equilibrium prices on the grid
    eq = []
    for p in pts:
        D = [demand_set(u, p)[1] for _, u in agents]
        if t in minkowski(D):
            eq.append(p)
    out["n_eq_prices"] = len(eq)
    # (3) Lyapunov minimisers
    g = {p: f_bids(all_bids, p) + sum(a * b for a, b in zip(t, p)) for p in pts}
    gmin = min(g.values())
    argmin = [p for p in pts if g[p] == gmin]
    out["argmin_equals_eq"] = (sorted(argmin) == sorted(eq))
    # lattice: componentwise min / max of the minimiser set are minimisers
    lo = tuple(min(p[i] for p in argmin) for i in range(K))
    hi = tuple(max(p[i] for p in argmin) for i in range(K))
    out["lattice_min_max_in_argmin"] = (lo in argmin and hi in argmin)
    out["pmin"], out["pmax"] = lo, hi
    # (4) first welfare theorem check by brute force over allocations
    doms = [list(u) for _, u in agents]
    best = None
    for combo in itertools.product(*doms):
        if tuple(map(sum, zip(*combo))) == t:
            w = sum(agents[j][1][x] for j, x in enumerate(combo))
            if best is None or w > best:
                best = w
    # at an equilibrium price, welfare = sum of indirect utilities + p.t  = g(p)
    out["welfare_equals_gmin"] = (best == gmin)
    # (5) local optimality certificate: 2(2^K-1) neighbours decide global optimality
    def gval(p):
        return f_bids(all_bids, p) + sum(a * b for a, b in zip(t, p))
    local_ok = True
    for p in pts:
        loc = all(gval(add(p, S, +1)) >= g[p] and gval(add(p, S, -1)) >= g[p] for S in subsets(K))
        if loc != (g[p] == gmin):
            local_ok = False
    out["local_min_iff_global_min"] = local_ok
    # (6) steepest ascent from 0 (Murota AscendMinimal): minimal minimiser X of g(p + chi_X)
    p = tuple([0] * K)
    steps = evals = 0
    while True:
        cands = [((), g[p])] + [(S, gval(add(p, S))) for S in subsets(K)]
        evals += len(cands) - 1
        m = min(v for _, v in cands)
        mins = [set(S) for S, v in cands if v == m]
        X = set.intersection(*mins) if mins else set()
        # minimisers of a submodular function form a lattice, so the intersection is the minimal one
        if not X:
            break
        p = add(p, sorted(X))
        steps += 1
    out["ascent_reaches_pmin"] = (p == lo)
    out["ascent_steps"] = steps
    out["ascent_steps_equals_linf"] = (steps == max(lo))
    out["ascent_evals"] = evals
    out["grid_points"] = len(pts)
    out["cert_evals"] = 2 * (2 ** K - 1) + 1
    # (7) do prices alone allocate?  At p_min, let each agent pick independently from its demand set.
    D = [demand_set(u, lo)[1] for _, u in agents]
    out["agents_with_ties_at_pmin"] = sum(1 for d in D if len(d) > 1)
    n_combo = 1
    for d in D:
        n_combo *= len(d)
    clear = sum(1 for combo in itertools.product(*D) if tuple(map(sum, zip(*combo))) == t) if n_combo <= 200000 else None
    out["tie_combos"] = n_combo
    out["tie_combos_that_clear"] = clear
    # same at a non-minimal interior equilibrium price, if one has unique demands (a "robust" price)
    robust = 0
    for q in eq:
        if all(len(demand_set(u, q)[1]) == 1 for _, u in agents):
            robust += 1
    out["eq_prices_with_unique_demands"] = robust
    return out

# ----------------------------------------------------------------- leakage of a full grid release

def dots_from_aggregate(fgrid, K, lo, hi):
    """Apply Delta_{e_1}...Delta_{e_K} Delta_{e_1+...+e_K} to the aggregate f.
    Returns Counter of nonzero responses.  Delta_v h(p) = h(p+v) - h(p)."""
    h = dict(fgrid)
    box = list(itertools.product(range(lo, hi + 1), repeat=K))
    # K+1 factors: one unit difference per good, and one along the all-ones direction.
    # For K=1 this is the second difference (the butterfly).
    ops = [(i,) for i in range(K)] + [tuple(range(K))]
    for S in ops:
        h2 = {}
        for p in box:
            q = add(p, S)
            if q in h and p in h:
                h2[p] = h[q] - h[p]
        h = h2
    return Counter({p: v for p, v in h.items() if v != 0})


def leakage_demo(rng, K, T, ndots):
    lo, hi = -4, T + 4
    dots = [(tuple(rng.randint(0, T) for _ in range(K)), rng.choice([1, 1, 1, -1])) for _ in range(ndots)]
    box = list(itertools.product(range(lo, hi + 1), repeat=K))
    # kernel: response of the operator to one dot at the origin
    one = {p: f_bids([(tuple([0] * K), 1)], p) for p in box}
    kern = dots_from_aggregate(one, K, lo, hi)
    f = {p: f_bids(dots, p) for p in box}
    resp = dots_from_aggregate(f, K, lo, hi)
    # predicted response = sum of translated kernels
    pred = Counter()
    for b, w in dots:
        for off, v in kern.items():
            pred[tuple(o + bi for o, bi in zip(off, b))] += w * v
    pred = Counter({p: v for p, v in pred.items() if v != 0})
    recovered = None
    if len(kern) == 1:
        (off, v), = kern.items()
        recovered = Counter()
        for p, r in resp.items():
            recovered[tuple(pi - oi for pi, oi in zip(p, off))] += r // v
        truth = Counter()
        for b, w in dots:
            truth[b] += w
        recovered = ({p: v for p, v in recovered.items() if v} == {p: v for p, v in truth.items() if v})
    return kern, (resp == pred), recovered

# ----------------------------------------------------------------- main

def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 18
    rng = random.Random(seed)
    # sanity: BGKL Example 2
    okb = all(f_bids(BOB_BIDS, p) == demand_set(BOB_U, p)[0] for p in grid(8, 2))
    print(f"BGKL Example 2 (Bob, with a negative bid): bid-list indirect utility == conjugate of stated valuation on 0..8^2: {okb}")
    print(f"  demand set at (4,4): {sorted(demand_set(BOB_U, (4, 4))[1])}  (paper: (1,0),(0,1),(1,1))")
    for K, T, n_agents, max_dots, n_inst, bob in [(2, 10, 3, 3, 300, True), (3, 7, 3, 2, 150, False)]:
        agg = Counter()
        steps = []
        evals = []
        ties = []
        clear_frac = []
        robust = 0
        neq = []
        for _ in range(n_inst):
            agents, t = random_instance(rng, K, T, n_agents, max_dots, bob and rng.random() < 0.5)
            r = analyse(agents, t, K, T)
            for k in ("dots_match_valuation", "argmin_equals_eq", "lattice_min_max_in_argmin",
                      "welfare_equals_gmin", "local_min_iff_global_min", "ascent_reaches_pmin",
                      "ascent_steps_equals_linf"):
                agg[k] += bool(r[k])
            agg["has_eq"] += r["n_eq_prices"] > 0
            steps.append(r["ascent_steps"])
            evals.append(r["ascent_evals"])
            ties.append(r["agents_with_ties_at_pmin"])
            neq.append(r["n_eq_prices"])
            if r["tie_combos_that_clear"] is not None:
                clear_frac.append(r["tie_combos_that_clear"] / r["tie_combos"])
            robust += r["eq_prices_with_unique_demands"] > 0
        print(f"\nK={K} goods, prices 0..{T} per good, {n_agents} bidders (+auctioneer), {n_inst} random instances, seed {seed}")
        for k, v in sorted(agg.items()):
            print(f"  {k}: {v}/{n_inst}")
        print(f"  grid points (T+1)^K = {(T + 1) ** K}; certificate check = {2 * (2 ** K - 1) + 1} evaluations of g")
        print(f"  equilibrium prices per instance on the integer grid: min {min(neq)}, median {sorted(neq)[len(neq) // 2]}, max {max(neq)}")
        print(f"  ascent steps: mean {sum(steps) / len(steps):.2f}, max {max(steps)}; g-evaluations by ascent: mean {sum(evals) / len(evals):.1f}, max {max(evals)}")
        print(f"  agents with a tie at p_min: mean {sum(ties) / len(ties):.2f}; instances with >=1 tie: {sum(1 for x in ties if x)}/{n_inst}")
        print(f"  independent tie-breaking at p_min clears the market in a fraction of choice profiles: mean {sum(clear_frac) / len(clear_frac):.3f}, min {min(clear_frac):.3f}")
        print(f"  instances with some integer equilibrium price at which every agent's demand is unique: {robust}/{n_inst}")
    print("\nWhat a full-grid release of the aggregate indirect utility reveals")
    for K, T, nd in [(1, 12, 6), (2, 9, 6), (3, 5, 6), (4, 3, 5)]:
        kern, lin_ok, rec = leakage_demo(rng, K, T, nd)
        print(f"  K={K}: (K+1)-th mixed difference of one dot at 0 gives {dict(kern)}; response to {nd} dots is the sum of shifted kernels: {lin_ok}; dots recovered exactly: {rec}")


if __name__ == "__main__":
    main()
