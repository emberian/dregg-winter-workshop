"""One operator call can certify a ReLU equilibrium winner.

The arithmetic checker takes the model input and an arbitrary nonnegative
integer proposal in common ticks. Only the independent test oracle enumerates
supports. No floating point, learned quality claim or proof protocol.
"""
import json
from fractions import Fraction
from math import lcm
from random import Random


MU = 2
N = 8
# Skew conference matrix of order 8 from the nonzero squares modulo 7.
S = tuple(tuple(0 if i == j else
                1 if i == 7 else -1 if j == 7 else
                1 if (i - j) % 7 in (1, 2, 4) else -1
                for j in range(N)) for i in range(N))
M = tuple(tuple(s + MU * (i == j) for j, s in enumerate(row))
          for i, row in enumerate(S))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def operator(y, b):
    return [dot(row, y) - t for row, t in zip(M, b)]


def top(x):
    w = max(range(N), key=x.__getitem__)
    return w, x[w] - max(v for i, v in enumerate(x) if i != w)


def relaxed(y, b, h, winner, margin):
    """Verify a public winner with a proposed lower margin and relaxed h."""
    if any(len(v) != N for v in (y, b, h)) or not 0 <= winner < N or margin <= 0:
        return False
    if min(y) < 0 or min(h) < 0:
        return False
    if any(t < 2 * MU * u - v for t, u, v in zip(h, y, operator(y, b))):
        return False
    if any(h[winner] - v < margin for i, v in enumerate(h) if i != winner):
        return False
    return margin**2 > 2 * (dot(h, h) - 4 * MU * dot(b, y))


def check(y, b):
    """One shared evaluation, four independently sufficient tests."""
    if len(y) != N or len(b) != N or min(y) < 0:
        raise ValueError("expected a feasible witness and an input of width 8")
    a = operator(y, b)
    # Minimum-norm element of A(y) + N_+(y).
    r = [v if u else min(v, 0) for u, v in zip(y, a)]
    wy, my = top(y)
    # The literal, unit-step prox residual. Here the squared margin
    # threshold is (3 + 2 sqrt(2)) ||e||^2. Compare without square roots.
    e = [u - max(u - v, 0) for u, v in zip(y, a)]
    e2 = dot(e, e)
    spare = my**2 - 3 * e2
    fixed = spare > 0 and spare**2 > 8 * e2**2
    inclusion = MU**2 * my**2 > 2 * dot(r, r)
    # Complete the square using monotonicity and that same inclusion.
    q = [2 * MU * u - v for u, v in zip(y, r)]
    wq, mq = top(q)
    shifted = mq**2 > 2 * dot(r, r)
    # Pay the exact minimum over the orthant at the scaled proximal step.
    h = [max(2 * MU * u - v, 0) for u, v in zip(y, a)]
    d = dot(h, h) - 4 * MU * dot(b, y)
    wh, mh = top(h)
    assert 0 <= d <= dot(r, r)
    return (wy if fixed else None, wy if inclusion else None,
            wq if shifted else None,
            wh if mh**2 > 2 * d else None), h, d, e2


def support_inverse(mask):
    """Scale the principal inverse to a common integer denominator."""
    ids = [i for i in range(N) if mask >> i & 1]
    n = len(ids)
    rows = [[Fraction(M[i][j]) for j in ids] +
            [Fraction(int(i == j)) for j in ids] for i in ids]
    for k in range(n):
        rows[k] = [v / rows[k][k] for v in rows[k]]
        for i in range(n):
            if i != k:
                rows[i] = [a - rows[i][k] * b for a, b in zip(rows[i], rows[k])]
    denom = lcm(*(v.denominator for row in rows for v in row[n:]))
    return ids, [[int(v * denom) for v in row[n:]] for row in rows], denom


def reference(b, inverses):
    for ids, rows, denom in inverses:
        rhs = [b[i] for i in ids]
        x = [0] * N
        for i, row in zip(ids, rows):
            x[i] = dot(row, rhs)
            if x[i] <= 0:
                break
        else:
            a = operator(x, [denom * t for t in b])
            if min(a) >= 0 and dot(x, a) == 0:
                return x, denom
    raise AssertionError("no complementary solution")


def run():
    if not __debug__:
        raise RuntimeError("checks need assertions")
    for i in range(N):
        for j in range(N):
            assert S[i][j] == -S[j][i] and dot(S[i], S[j]) == 7 * (i == j)
    inverses = [support_inverse(m) for m in range(1 << N)]
    # A false winner certified by the erroneous 1/mu fixed-point bound.
    y = [23, 4, 4, 0, 4, 0, 0, 12]
    b = [19, -64, -64, -64, -64, -64, -64, 60]
    x, denom = reference(b, inverses)
    assert x == [98, 0, 0, 0, 0, 0, 0, 101] and denom == 5
    decisions, _, _, e2 = check(y, b)
    assert e2 == 58 and MU**2 * top(y)[1]**2 > 2 * e2 and top(y)[0] != top(x)[0]
    assert all(w is None for w in decisions)
    rng = Random(16027)
    examples = 512
    steps = (4, 8, 16, 32, 64)
    counts = {(bits, k): [0] * 6 for bits in (0, 2, 4, 8) for k in steps}
    ties = 0
    for _ in range(examples):
        b = [rng.randint(-31, 31) for _ in range(N)]
        x, denom = reference(b, inverses)
        winner, lead = top(x)
        ties += lead == 0
        for bits in (0, 2, 4, 8):
            rhs = [t << bits for t in b]
            truth = [v << bits for v in x]
            y = [0] * N
            for k in range(1, max(steps) + 1):
                # Projected step size 1/8, round to nearest tick, ties up.
                y = [max(0, (8 * u - v + 4) // 8)
                     for u, v in zip(y, operator(y, rhs))]
                if k not in steps:
                    continue
                decisions, h, d, e2 = check(y, rhs)
                assert sum((denom * u - 2 * MU * v)**2
                           for u, v in zip(h, truth)) <= denom**2 * d
                assert sum((2 * MU * u - v)**2 for u, v in zip(y, h)) <= d
                err2 = sum((denom * u - v)**2 for u, v in zip(y, truth))
                rest = 2 * err2 - 3 * denom**2 * e2
                assert rest <= 0 or rest**2 <= 8 * (denom**2 * e2)**2
                exact = err2 == 0
                assert (d == 0) == exact
                assert all(w is None or (w == winner and lead > 0) for w in decisions)
                wh, mh = top(h)
                assert relaxed(y, rhs, h, wh, mh) == (decisions[-1] is not None)
                # Inflate one coordinate and try to submit a new winner.
                inflated = h.copy()
                rival = (wh + 1) % N
                inflated[rival] = h[wh] + 1
                assert not relaxed(y, rhs, inflated, *top(inflated))
                if decisions[-1] is not None:
                    assert top(y)[0] == winner
                tests = [top(y)[0] == winner,
                         *(w is not None for w in decisions),
                         decisions[-1] is not None and not exact]
                totals = counts[bits, k]
                for i, passed in enumerate(tests):
                    totals[i] += passed
    print(json.dumps(dict(seed=16027, inputs=examples, tied_references=ties,
                          columns=["bits", "steps", "y_match", "fixed",
                                   "inclusion", "shifted", "gap", "gap_inexact"],
                          rows=[[bits, k, *v] for (bits, k), v in counts.items()])))


if __name__ == "__main__":
    run()
