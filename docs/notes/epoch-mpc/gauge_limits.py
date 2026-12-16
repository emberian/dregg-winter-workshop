#!/usr/bin/env python3
"""Finite counterexamples and controls for using a cost shift as a balance test.

Run python3 -B docs/notes/epoch-mpc/gauge_limits.py. All arithmetic is local.
For Df=b, replacing c by c+D^T s adds s.b to every feasible objective.
On publication, each signed cycle h exposes h.c because h.D^T s=0.
With jitter e this exposes h.(c+e), within ||h||_1 ||e||_infty of h.c.
All examples use integer comparisons unless a field test is explicit.
"""
from itertools import product

from cycle_probe import P, dot, incidence


def equal_sum_difference(costs):
    """Two distinct subsets have the same sum if 2^k > 1 + sum |cost_i|."""
    seen = {}
    for bits in product((0, 1), repeat=len(costs)):
        value = dot(bits, costs)
        if value in seen:
            return tuple(x - y for x, y in zip(bits, seen[value], strict=True))
        seen[value] = bits
    raise AssertionError("expected a collision")


def balance():
    # Unit shipment along a path. A direct alternative costs one more.
    # Internal path edges are free and all edges allow two units.
    # The endpoint labels stay fixed as only the internal labels matter.
    edges = tuple((i, i + 1) for i in range(7)) + ((0, 7),)
    f = (1,) * 7 + (0,)
    b = incidence(8, edges, f)
    c = (0,) * 7 + (1,)
    # Use 32 ticks per unit, so even secret jitter of +/- one tick is
    # below the proposed margin 1/(2 |E|). Rounding works for every sign.
    scale = 32
    jitter = (1, -1) * 4
    assert 2 * len(edges) * max(map(abs, jitter)) < scale
    for interior in product(range(P), repeat=6):
        s = (0,) + interior + (1,)
        masked = tuple(scale * (cost + s[v] - s[u]) + error
                       for (u, v), cost, error in zip(edges, c, jitter, strict=True))
        rounded = tuple((m + scale // 2) // scale for m in masked)
        assert rounded[-1] - sum(rounded[:-1]) == 1  # exact route gap
        # The choice below depends only on published internal costs.
        # 32 subset sums occupy at most 21 consecutive integer values.
        delta = equal_sum_difference(rounded[1:6])
        g = (1,) + tuple(1 + d for d in delta) + (1, 0)
        assert min(g) >= 0 and max(g) <= 2 and dot(c, g) == dot(c, f) == 0
        assert dot(rounded, g) == dot(rounded, f) == dot(s, b)
        assert dot(masked, g) - dot(jitter, g) == scale * dot(s, b)
        defect = tuple(x - y for x, y in zip(incidence(8, edges, g), b, strict=True))
        assert defect[0] == defect[-1] == 0 and any(defect)
        assert all(abs(d) < P for d in defect)
        if not any(interior):
            fixed = defect[1:-1]

    # Bind the full flow first. For any fixed nonzero defect modulo p,
    # fixing all fresh coordinates but one leaves one passing value.
    passed = sum(dot(challenge, fixed) % P == 0
                 for challenge in product(range(P), repeat=len(fixed)))
    assert passed == P ** (len(fixed) - 1)
    print(f"Exposed shift missed an adaptive imbalance for all {P**6} interior keys."
          f" A fresh test missed the fixed imbalance {passed}/{P**6} times.")


def perturbation():
    # One lot can move either one or six units. The two feasible integer
    # plans satisfy f0 + 6 f1 = 6. A Boolean edge-count bound fails here.
    f, g = (6, 0), (0, 1)
    c, e = (0, 5), (1, 0)
    gap = dot(c, g) - dot(c, f)
    assert 2 * len(c) * max(e) < gap < dot(e, f) - dot(e, g)
    # Field representatives need an ordered lift. Parallel edges with
    # costs (0,1) shifted by 2 over F5 become (2,-2) when centered.
    assert (2 + 1) % P == (-2) % P and 2 > -2
    print("Six-unit lot reversed by unit jitter. Centered field lift reversed parallel edges.")


def preclear():
    edges = ((0, 1), (0, 1), (1, 0))
    c = (0, 10, -1)
    choices = tuple(product(range(2), repeat=3))
    loops = [h for h in choices if incidence(2, edges, h) == (0, 0)]
    h = min(loops, key=lambda x: dot(c, x))
    assert h == (1, 0, 1)
    flows = [f for f in choices if incidence(2, edges, f) == (-1, 1)]
    optimum = min(dot(c, f) for f in flows)
    # Committing h restricts completions to f >= h. Allowing signed
    # residuals -h <= d <= 1-h instead recovers the full feasible set.
    locked = min(dot(c, f) for f in flows if all(x >= y for x, y in zip(f, h, strict=True)))
    residuals = [d for d in product(*(range(-x, 2 - x) for x in h))
                 if incidence(2, edges, d) == (-1, 1)]
    recovered = dot(c, h) + min(dot(c, d) for d in residuals)
    assert locked == 9 and optimum == recovered == 0
    print(f"Joint cost {optimum}, irrevocable cycle first {locked}, reversible residual {recovered}.")


if __name__ == "__main__":
    balance()
    perturbation()
    preclear()
