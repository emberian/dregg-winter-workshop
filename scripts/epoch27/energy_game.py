"""Adaptive energy error game. No model, setup or cryptographic assumptions."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import log2

P = 7


def update(e, c, d, r):
    return (e + 2 * r * c + (r * r - 1) * d) % P


def scalar(e, other):
    # A false input has two repair points. Pick the pair using another
    # lane's prior discrepancy, before seeing any of this round's coins.
    u = 2 + other % 2
    return 0, (e * pow(1 - u * u, -1, P)) % P


def play(reuse):
    # Tensor difference (1,-1,-1,1) vanishes exactly when one r²=1.
    # It preserves the total and can arise from two nonnegative tables.
    # Following just the scalar prefactor suffices for these two rounds.
    draws = (
        [(r, r, r) for r in range(P)] if reuse else list(product(range(P), repeat=3))
    )
    states = Counter({(1, 1, 1): 1})
    for step in range(4):
        nxt = Counter()
        for e, count in states.items():
            if step < 2:
                tables = [[(1 - r * r) * a % P for r in range(P)] for a in e]
            else:
                moves = [scalar(e[j], e[(j + 1) % 3]) for j in range(3)]
                tables = [
                    [update(a, *m, r) for r in range(P)]
                    for a, m in zip(e, moves, strict=True)
                ]
            a, b, c = tables
            for i, j, k in draws:
                nxt[a[i], b[j], c[k]] += count
        states = nxt
    assert sum(states.values()) == len(draws) ** 4
    return Fraction(states[0, 0, 0], len(draws) ** 4)


def main():
    # Exhaust all messages for every still-false scalar. A leaked point
    # permits choosing a corrective message at *every* point.
    for e in range(1, P):
        hit = [
            [update(e, c, d, r) == 0 for r in range(P)]
            for c, d in product(range(P), repeat=2)
        ]
        assert max(map(sum, hit)) == 2
        assert all(any(column) for column in zip(*hit, strict=True))
    lane = 1 - Fraction(P - 2, P) ** 4
    good, bad = play(False), play(True)
    assert good == lane**3
    assert bad == lane
    p = 2**61 - 1
    limit = (1 - Fraction(p - 2, p) ** 45) ** 3
    assert limit < Fraction(1, 2**163)
    print(f"p={P} rounds=4 fresh={good} reused={bad} leaked=1")
    print(f"p={p} rounds=45 lanes=3 bits={-log2(limit):.6f}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    main()
