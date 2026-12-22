#!/usr/bin/env python3
"""L18: what does the minimal equilibrium price itself pin down about the book?

Claim tested: at p_min, every good with positive price is linked to the reject good 0 through a chain of
dots that are marginal (tied) between two goods.  So p_min is K relations of the form
p_i = b_i or p_i - p_j = b_i - b_j, each satisfied by some committed dot.
Also: costs of the release designs (arithmetic only).

Stdlib only.  Run: python3 -I price_support.py [seed]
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


def tie_graph_connected(all_bids, p, K):
    adj = {i: set() for i in range(K + 1)}
    for b, _ in all_bids:
        s = [0] + [bi - pi for bi, pi in zip(b, p)]
        m = max(s)
        tied = [i for i, v in enumerate(s) if v == m]
        for i in tied:
            for j in tied:
                if i != j:
                    adj[i].add(j)
    seen, stack = {0}, [0]
    while stack:
        for j in adj[stack.pop()]:
            if j not in seen:
                seen.add(j)
                stack.append(j)
    return all((i + 1) in seen for i in range(K) if p[i] > 0), sum(len(v) for v in adj.values()) // 2


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 18
    rng = random.Random(seed)
    for K, T, n in ((2, 10, 300), (3, 7, 150)):
        ok = 0
        for _ in range(n):
            agents, t = pma.random_instance(rng, K, T, 3, 3 if K == 2 else 2, False)
            all_bids = [bw for bids, _ in agents for bw in bids]
            pts = list(pma.grid(T, K))
            g = {p: pma.f_bids(all_bids, p) + sum(a * b for a, b in zip(t, p)) for p in pts}
            m = min(g.values())
            lo = tuple(min(p[i] for p in pts if g[p] == m) for i in range(K))
            c, _ = tie_graph_connected(all_bids, lo, K)
            ok += c
        print(f"K={K}: every positively priced good is tied to 'reject' through marginal dots at p_min: {ok}/{n} (positive-dot books)")
    print("\nSizes (32-bit field elements, n = 100 operators, one ML-KEM-768 ciphertext of 1,088 B per operator wrap)")
    print(f"{'K':>2} {'T':>4} {'grid T^K':>12} {'table order (a)':>16} {'tensor order/dot (a2)':>22} {'release per operator':>21} {'ascent evals <= T(2^K-1)':>25} {'certificate evals':>18}")
    for K, T in ((1, 256), (2, 32), (2, 64), (2, 256), (3, 32), (3, 64), (3, 256), (4, 32)):
        grid = T ** K
        table = 100 * (1088 + 4 * grid)
        tensor = 100 * (1088 + 4 * K * T)
        rel = 4 * grid

        def h(x):
            for u in ("B", "kB", "MB", "GB", "TB"):
                if x < 1000:
                    return f"{x:.3g} {u}"
                x /= 1000
            return f"{x:.3g} PB"
        print(f"{K:>2} {T:>4} {grid:>12,} {h(table):>16} {h(tensor):>22} {h(rel):>21} {T * (2 ** K - 1):>25,} {2 * (2 ** K - 1) + 1:>18}")


if __name__ == "__main__":
    main()
