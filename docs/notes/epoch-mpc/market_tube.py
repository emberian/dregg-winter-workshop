#!/usr/bin/env python3
"""Decision barriers on hidden_elimination.py's permit-constrained routes.

Run python3 -B docs/notes/epoch-mpc/market_tube.py. Clear synthetic data.
See market_tube.md for the proof, trace and cost model.
"""
from itertools import product
from fractions import Fraction

import numpy as np

from hidden_elimination import U, check, order, sequential, wiring


def priorities(n):
    """Visit boundary n first, then split points in dispatch tree preorder."""
    spans = [(i, []) for i in range(1, n+1)]
    while len(spans) > 1:
        merged = [(b, [a] + left + right)
                  for (a, left), (b, right) in zip(spans[::2], spans[1::2])]
        spans = merged + (spans[-1:] if len(spans) % 2 else [])
    return [n] + spans[0][1]


class Routes:
    """Trellis vertex = (state, permits spent). All final states must be 0.

    Each menu entry is ONE cost variable, even when several arcs use it.
    An arc stores next vertex, menu address, fixed reduced cost and tie digit.
    """
    def __init__(self, low):
        n, s, _, k = low.shape
        radix = max(2, s*k)
        weight = [0]*(n+1)
        for p, i in enumerate(reversed(priorities(n))):
            weight[i] = radix**p
        self.layers = [None]*n
        h = [0]*(s*k)
        self.arcs = 0
        for i in reversed(range(n)):
            layer, current = {}, [0]*(s*k)
            for u in range(s*k if i else 1):
                a, spent = divmod(u, k)
                row = []
                for t, r in product(range(s if i+1 < n else 1), range(k-spent)):
                    v = t*k + spent + r
                    e = i, a, t, r
                    row.append((v, e, int(low[e])+h[v], weight[i+1]*v))
                current[u] = min(a[2] for a in row)
                layer[u] = [(v, e, c-current[u], rank) for v, e, c, rank in row]
                self.arcs += len(row)
            self.layers[i], h = layer, current
        self.base = h[0]

    def optimistic(self, delta):
        """Best path at current lower bounds, with initial h held fixed."""
        policy, tail = [], {}
        for layer in reversed(self.layers):
            values, choice = {}, {}
            for u, row in layer.items():
                def key(arc):
                    v, e, c, rank = arc
                    cost, tie = tail.get(v, (0, 0))
                    return c + delta.get(e, 0) + cost, rank + tie
                choice[u] = min(row, key=key)
                values[u] = key(choice[u])
            tail = values
            policy.append(choice)
        u, path = 0, []
        for choice in reversed(policy):
            arc = choice[u]
            path.append(arc)
            u = arc[0]
        return path

    def threats(self, path, delta, widths):
        """One best strictly winning *single excursion* per departure.

        Stop the suffix at the first reunion. Even away from the incumbent
        vertex a shared menu address cancels, including its uncertainty.
        """
        tails, policy, departures = {}, [None]*len(path), []
        for i in reversed(range(len(path))):
            start = path[i-1][0] if i else 0
            dest, chosen, base, priority = path[i]
            upper = base + int(delta.get(chosen, widths[chosen]))
            current, choice = {}, {}
            for u, row in self.layers[i].items():
                best = None
                for v, e, reduced, rank in row:
                    if u == start and v == dest:
                        continue
                    diff = reduced + (upper-base if e == chosen else delta.get(e, 0)) - upper
                    score, tie = (0, 0) if v == dest else tails.get(v, (0, 0))
                    candidate = diff + score, rank - priority + tie
                    if best is None or candidate < best:
                        best = candidate
                        choice[u] = v, e
                if u != start:
                    current[u] = best
                elif best is not None and best < (0, 0):
                    departures.append((i, u))
            policy[i], tails = choice, current

        # Recover the union in linear work even for many overlapping paths.
        seen, edges = set(), set()
        for i, u in departures:
            while i < len(path) and (i, u) not in seen:
                seen.add((i, u))
                v, e = policy[i][u]
                dest, chosen, _, _ = path[i]
                if e != chosen:
                    edges.update((e, chosen))
                if v == dest:
                    break
                i, u = i+1, v
        return {e for e in edges if widths[e] and e not in delta}, len(departures)


def certify(lo, hi, reveal, *, both=False):
    """Bounds are integer arrays. Trust all unopened bounds separately."""
    if lo.shape != hi.shape or np.any(lo > hi):
        raise ValueError("bad bounds")
    widths = hi.astype(np.int64) - lo.astype(np.int64)
    graph = Routes(lo)
    delta, trace = {}, []
    while True:
        path = graph.optimistic(delta)
        batch, threats = graph.threats(path, delta, widths)
        if not threats:
            return [arc[1] for arc in path], trace, graph.arcs
        if not both:
            batch.intersection_update(arc[1] for arc in path)
        assert batch  # a fully resolved improving excursion contradicts optimism
        for e in sorted(batch):
            exact = reveal(e)
            if type(exact) is not int or not int(lo[e]) <= exact <= int(hi[e]):
                raise ValueError("invalid refinement")
            delta[e] = exact - int(lo[e])
        trace.append((threats, len(batch)))


def balanced(costs):
    """Independent exact oracle using the dispatcher's group order directly."""
    n, s, _, k = costs.shape
    left, right, sizes = wiring(s, k)
    offsets = np.cumsum([0] + sizes)
    layer = costs.astype(np.int64).reshape(n, -1)
    stack = []
    while len(layer) > 1:
        m = len(layer)//2
        pairs = layer[:2*m:2, left] + layer[1:2*m:2, right]
        picked = np.stack([i + pairs[:, i:j].argmin(axis=1)
                           for i, j in zip(offsets, offsets[1:])], axis=1)
        stack.append(picked)
        layer = np.concatenate([np.take_along_axis(pairs, picked, axis=1), layer[2*m:]])
    active = [int(layer[0, :k].argmin())]
    for picked in reversed(stack):
        ordered = []
        for i, slot in enumerate(active[:len(picked)]):
            index = picked[i, slot]
            ordered.extend([left[index], right[index]])
        active = ordered + active[len(picked):]
    return [(i, slot//(s*k), slot//k % s, slot % k) for i, slot in enumerate(active)]


def trial(costs, step, *, audit=False, fixed=None, both=False):
    lo = costs.astype(np.int64) // step * step
    hi = lo + (step-1)
    if fixed is not None:
        lo[fixed] = hi[fixed] = costs[fixed]
    opened = set()

    def reveal(e):
        assert e not in opened
        opened.add(e)
        return int(costs[e])

    path, trace, arcs = certify(lo, hi, reveal, both=both)
    assert balanced(costs) == path
    corner = lo.copy()
    for e in path:
        corner[e] = hi[e]
    for e in opened:
        corner[e] = costs[e]
    assert balanced(corner) == path
    actions = [e[1:] for e in path]
    assert path[0][1] == path[-1][2] == 0
    assert all(a[2] == b[1] for a, b in zip(path, path[1:]))
    assert (sum(int(costs[e]) for e in path), sum(e[3] for e in path)) == sequential(costs)
    if audit:
        check(costs, int(costs.max()), small=True, expected=actions)
    return actions, trace, len(opened), arcs


def trace_control():
    """Two different requests despite identical externally visible answers."""
    logs = []
    for rows in ([7, 3, 11, 4, 2, 2, 8, 8, 9, 6, 9, 0],
                 [6, 1, 11, 6, 1, 3, 8, 10, 11, 6, 9, 0]):
        costs = np.array(rows).reshape(3, 2, 2, 1)
        lo = costs // 4 * 4
        log = []

        def reveal(e):
            log.append(e)
            return int(costs[e])

        path, trace, _ = certify(lo, lo+3, reveal)
        assert path == [(i, 0, 0, 0) for i in range(3)] == balanced(costs)
        assert sum(costs[e] for e in path) == 18
        assert trace == [(2, 3), (2, 2), (2, 2)]
        assert lo.flatten().tolist() == [4, 0, 8, 4, 0, 0, 8, 8, 8, 4, 8, 0]
        logs.append(log)
    assert logs[0][:-1] == logs[1][:-1] and logs[0][-1] != logs[1][-1]


def smoothing_control():
    # One cost-0 completion versus three cost-1 completions.
    costs = np.zeros((3, 3, 3, 1), dtype=U)
    costs[0, 0, :, 0] = [0, 1, 100]
    costs[1, 0, :, 0] = [0, 100, 100]
    mass = [sum(Fraction(2)**(-int(costs[0, 0, a, 0] + costs[1, a, b, 0]))
                for b in range(3)) for a in range(3)]
    assert mass[1] == Fraction(3, 2) and mass[1] > mass[0] > mass[2]
    assert balanced(costs)[0][2] == 0


def controls():
    rng = np.random.default_rng(73)
    for n, s, k in product(range(1, 6), (1, 2), (1, 2, 3)):
        for bound in (1, 3, 20):
            costs = rng.integers(bound, size=(n, s, s, k), dtype=U)
            trial(costs, 4, audit=True)

    # A single wrong last row flips a forced corridor at every layer.
    # Conversely an exact h and a tie can make every departure uncertain.
    n = 64
    corridor = np.full((n, 2, 2, 1), 100, dtype=U)
    corridor[:, 0, 0, 0] = corridor[:, 1, 1, 0] = 0
    corridor[0, 0, 1, 0] = corridor[-1, 1, 0, 0] = 0
    fixed = np.ones_like(corridor, dtype=bool)
    fixed[-1, 0, 0, 0] = False
    before = trial(corridor, 2, fixed=fixed)
    corridor[-1, 0, 0, 0] = 1
    after = trial(corridor, 2, fixed=fixed)
    assert before[1] == after[1] == [(1, 1)]
    assert all(a != b for a, b in zip(before[0], after[0]))
    tied = trial(np.zeros_like(corridor), 2)
    assert tied[1] == [(n-1, n)]
    assert trial(np.zeros_like(corridor), 2, both=True)[1] == [(n-1, 3*n-2)]
    trace_control()
    smoothing_control()
    print("90 dispatch and exhaustive controls. Corridor and tied controls", after[1], tied[1])


def main():
    controls()
    rng = np.random.default_rng(452)
    print("fixture n states step uncertain policy opens batches threats arcs/pass arc_budget")
    for n, s, k in [(64, 2, 3), (512, 2, 3), (4096, 2, 3), (512, 4, 3)]:
        dense = rng.integers(1001, size=(n, s, s, k), dtype=U)
        for d in (4, 16):
            report("dense", dense, d)
    n = 4096
    actions = [(0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 0, 0)]
    offers = np.random.default_rng(20261216).integers(1, 201, size=(n, 4)).tolist()
    sparse = np.stack([order(n, 2, 2, 100, {
        a: v if a == (1, 0, 0) else -v for a, v in zip(actions, row) if v <= 100
    })[0] for row in offers])
    fixed = sparse == n*100+1
    fixed[:, 0, 0, 0] = True
    report("sparse", sparse, 4, fixed)
    report("tied", np.zeros((512, 2, 2, 3), dtype=U), 4)


def report(name, costs, step, fixed=None):
    for both in (False, True):
        _, trace, opens, arcs = trial(costs, step, fixed=fixed, both=both)
        print(name, len(costs), costs.shape[1], step, costs.size-np.count_nonzero(fixed),
              "both" if both else "inc", opens, len(trace), sum(d for d, _ in trace),
              arcs, (3+2*len(trace))*arcs)


if __name__ == "__main__":
    main()
