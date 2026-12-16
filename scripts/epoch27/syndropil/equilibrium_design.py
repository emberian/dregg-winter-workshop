"""A live 64-layer feedback test for a transported equilibrium residual.

Run with python3 -B scripts/epoch27/syndropil/equilibrium_design.py.
Exact integer arithmetic. The fixture exposes all values, including weights.
"""
import json
from functools import lru_cache
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import equilibrium_gap as eq
import lossless_signal as fast

# Eight slow coordinates, 64 gates. Everything in the slow path is in ticks.
N, MU, TICK = eq.N, eq.MU, 44
ZERO = (0,) * N
E = (1,) + ZERO[1:]
U = tuple(TICK * (-1)**i for i in range(N))
# M M^T = 11 I. Registration checks these two images once.
V = tuple(TICK * m // 11 for m in eq.M[0])
B = tuple(eq.operator(U, ZERO))
C = tuple(TICK * t for t in E)
BASE = tuple((5 + i) * TICK for i in range(N))
B0 = tuple(eq.operator(BASE, ZERO))
# Stand-in for arbitrary solver output. It is deliberately inexact.
Y = tuple(x + 2 * e for x, e in zip(BASE, E))
R = tuple(eq.operator(Y, B0))
RHO = 1 + isqrt(eq.dot(R, R))
THRESH = tuple((5 + j) * TICK + TICK // 2 for j in range(8))
assert tuple(eq.operator(V, ZERO)) == C
assert eq.dot(R, R) == 44


def shift(x, r, d, u, v):
    return tuple(a + r*b + d*c for a, b, c in zip(x, u, v))


def gates(x, scale):
    return tuple(int(x[i] > scale * threshold) for threshold in THRESH for i in range(N))


def certify(r, d, rank):
    """No call to the dense operator here. Only rank two reuses R unchanged."""
    a, b = (r if rank else 0), (d if rank == 2 else 0)
    y = shift(Y, a, b, U, V)
    if min(y) < 0:
        return None
    residual = R if rank == 2 else shift(R, a-r, b-d, B, C)
    center = [2*MU*z - t for z, t in zip(y, residual)]
    margin = RHO if rank == 2 else 1 + isqrt(eq.dot(residual, residual))
    if any(abs(z - 2*MU*threshold) < margin for threshold in THRESH for z in center):
        return None
    return gates(center, 2*MU)


@lru_cache(maxsize=1)
def inverses():
    return [eq.support_inverse(mask) for mask in range(1 << N)]


@lru_cache(maxsize=None)
def truth(r, d):
    # Test oracle only. Enumerate exact rational complementary solutions.
    return eq.reference(shift(B0, r, d, B, C), inverses())


def exact_gates(r, d, x, den):
    """Independent check on a supplied fallback witness. One more dense pass."""
    if len(x) != N or den <= 0 or min(x) < 0:
        raise ValueError("invalid complementary witness")
    b = shift(B0, r, d, B, C)
    slack = eq.operator(x, [t * den for t in b])
    if min(slack) < 0 or eq.dot(x, slack):
        raise ValueError("invalid complementary witness")
    return gates(x, den)


def run(amplitude, mode):
    x, layers = fast.program()
    energy = fast.energy(x)
    token, aggregate = fast.INITIAL_TOKEN, 0
    ids, clipped_count, fallback = [], 0, 0
    coverage, prefixes = [0]*3, [0]*3
    last, flips = None, 0
    for t in range(fast.DRAWS):
        r = (aggregate + token) % 9 - 4
        d = amplitude * (token % 3 - 1)
        if mode == "transport":
            exact = certify(r, d, 2)
            if exact is None:
                # Oracle supplies the witness, never the decision.
                exact = exact_gates(r, d, *truth(r, d))
                fallback += 1
        else:
            solution, den = truth(r, d)
            exact = gates(solution, den)
            clipped_count += min(solution) == 0
            if mode == "oracle":
                for rank in range(3):
                    result = certify(r, d, rank)
                    if result is not None:
                        assert result == exact
                        coverage[rank] += 1
                        prefixes[rank] += prefixes[rank] == t
        if last is not None:
            flips += sum(a != b for a, b in zip(exact, last))
        last = exact
        # The stale control freezes only the slow gates. Fast feedback stays on.
        if t == 0:
            first = exact
        aggregate = 0
        for j, (wiring, signs) in enumerate(layers):
            gain = (first if mode == "stale" else exact)[j]
            adjusted = signs.copy()
            adjusted[0] *= 1 - 2*gain
            x = fast.execute(x, fast.permutation(wiring, token, j), adjusted)
            aggregate += x[0]
        token = fast.race(x)
        ids.append(token)
    assert energy == fast.energy(x)
    return ids, (x, aggregate), dict(amplitude=amplitude, clipped=clipped_count,
                 flips=flips, coverage=coverage, valid_prefix=prefixes, fallback=fallback)


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    assert fast.DEPTH == fast.DRAWS == 64
    for amplitude in (0, 1, 2, 4, 8, 16, 32):
        ids, state, stats = run(amplitude, "oracle")
        stale_ids, _, _ = run(amplitude, "stale")
        checked, checked_state, actual = run(amplitude, "transport")
        assert checked == ids and checked_state == state
        stats["fallback"] = actual["fallback"]
        assert stats["fallback"] == fast.DRAWS - stats["coverage"][2]
        diffs = [i for i, pair in enumerate(zip(ids, stale_ids), 1) if pair[0] != pair[1]]
        assert diffs and diffs[0] > 1
        # Exhaust all 27 possible slow inputs, independent of the visited path.
        full = 0
        for r in range(-4, 5):
            for d in (-amplitude, 0, amplitude):
                x, den = truth(r, d)
                assert max(max(x), den) <= 65535
                correct = exact_gates(r, d, x, den)
                result = certify(r, d, 2)
                assert result is None or result == correct
                full += result is not None
                try:
                    exact_gates(r, d, [x[0]+1, *x[1:]], den)
                except ValueError:
                    pass
                else:
                    raise AssertionError("altered fallback accepted")
        print(json.dumps(dict(**stats, all_27=full, first_wrong_stale_id=diffs[0],
                              wrong_stale_ids=len(diffs))))


if __name__ == "__main__":
    main()
