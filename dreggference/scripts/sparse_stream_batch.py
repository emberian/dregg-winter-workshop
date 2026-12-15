"""Sparse StreamReinsPIRe adjoint checks over the production residue field.

Synthetic public maps and key vectors, no encryption or commitment. Every
row uses one key vector and every column uses one adjoint. Fix the job set
before sampling. This is a check of the factorization, not a receipt.
"""
from itertools import product
from random import Random

Q = 288230373735792641


def factors(holes, layers, q=Q):
    """Row polynomials vanish exactly at missing layer labels."""
    assert 0 < layers <= q
    width = 1 + max(map(len, holes))
    left = []
    for missing in holes:
        coeff = [1]
        for j in sorted(missing):
            assert 0 <= j < layers
            coeff = [(a - j * b) % q for a, b in zip([0] + coeff, coeff + [0])]
        left.append(coeff + [0] * (width - len(coeff)))
    right = [[pow(j, h, q) for h in range(width)] for j in range(layers)]
    return left, right


def dot(a, b, q=Q):
    return sum(x * y for x, y in zip(a, b, strict=True)) % q


def check(holes, layers, size, seed):
    rng = Random(seed)
    u, v = factors(holes, layers)
    weights = [[dot(row, col) for col in v] for row in u]
    for t, row in enumerate(weights):
        assert {j for j, x in enumerate(row) if not x} == holes[t]
    # A one-output layer suffices to test the contraction. Its probe is scalar.
    keys = [[rng.randrange(Q) for _ in range(size)] for _ in u]
    maps = [[rng.randrange(Q) for _ in range(size)] for _ in v]
    responses = [(t, j, dot(k, h)) for t, k in enumerate(keys)
                 for j, h in enumerate(maps) if j not in holes[t]]
    alpha = [rng.randrange(Q) for _ in u]
    rho = [rng.randrange(Q) for _ in v]
    lhs = sum(alpha[t] * rho[j] * weights[t][j] * y for t, j, y in responses) % Q
    rhs = 0
    for i in range(len(u[0])):
        a = [x * row[i] % Q for x, row in zip(alpha, u)]
        b = [x * row[i] % Q for x, row in zip(rho, v)]
        rhs += dot([dot(a, col) for col in zip(*keys)],
                   [dot(b, col) for col in zip(*maps)])
    assert lhs == rhs % Q
    # This deterministic trial detects a unit error at every included job.
    assert all(alpha[t] * rho[j] * weights[t][j] % Q for t, j, _ in responses)
    print(f"{len(responses)} jobs, {size} coordinates, {len(u[0])} terminal dots")


def exhaustive():
    # All nonzero error patterns on a 2 by 2 grid with (0, 0) absent.
    q = 5
    u, v = factors([{0}, set()], 2, q)
    w = [dot(u[t], v[j], q) for t, j in ((0, 1), (1, 0), (1, 1))]
    worst = 0
    for e in product(range(q), repeat=3):
        if not any(e):
            continue
        x, y, z = [a * b for a, b in zip(w, e)]
        misses = sum((a * d * x + b * c * y + b * d * z) % q == 0
                     for a, b, c, d in product(range(q), repeat=4))
        worst = max(worst, misses)
    assert worst == 2 * q**3 - q**2
    print(f"F_5 worst fixed residual missed by {worst}/{q**4} draws")


if __name__ == "__main__":
    exhaustive()
    check([set()] * 8, 8, 32_768, 1)
    check([{i} for i in range(8)], 8, 32_768, 2)
    check([{i, (i + 1) % 8} for i in range(8)], 8, 32_768, 3)
    check([{1}, set(), {0, 3}, {2}], 5, 257, 4)
