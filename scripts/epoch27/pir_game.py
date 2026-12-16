"""Small exact checks for docs/notes/private-memory-security.md.

No lattice code. In the transcript test, one-time additive pads provide
ideal query hiding. The real protocol instead needs a multi-query LWE
assumption. Exhaustive tests distinguish these claims.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt

MOD = 4
VECTORS = list(product(range(MOD), repeat=2))
BITS = list(product(range(2), repeat=2))
CHECKS = list(product(BITS, repeat=2))
D = ((1, 0), (2, 3))
ZERO = (0, 0)


def times(matrix, v):
    return tuple((a * v[0] + b * v[1]) % MOD for a, b in matrix)


def plus(x, y):
    return tuple((a + b) % MOD for a, b in zip(x, y, strict=True))


def minus(x, y):
    return tuple((a - b) % MOD for a, b in zip(x, y, strict=True))


def image(c):
    columns = list(zip(*D, strict=True))
    return tuple(times(columns, row) for row in c)


def distance(u, v):
    keys = u.keys() | v.keys()
    return (
        sum(abs(Fraction(u[k], u.total()) - Fraction(v[k], v.total())) for k in keys)
        / 2
    )


def read(i, pad, c, offset):
    """Check Cy = Zu before using the private pad correction."""
    e = (1 - i, i)
    u = plus(e, pad)
    y = plus(times(D, u), offset)
    verdict = times(c, y) == times(image(c), u)
    if not verdict:
        return (u, y, verdict), None
    answer = minus(y, times(D, pad))
    if offset == ZERO:
        assert answer == times(D, e)
    return (u, y, verdict), answer


def transcript(i):
    """Two fixed slots, fresh pads, private adaptive second index, one reused C."""
    views = Counter()
    content_indices = set()
    for c, a, b in product(CHECKS, VECTORS, VECTORS):
        # The response may depend on the public query. This branch exercises
        # correct and incorrect replies, with a second error chosen from
        # the first verdict. The client's local answer is never disclosed.
        u = plus((1 - i, i), a)
        first, value = read(i, a, c, ZERO if u[0] == 0 else (2, 0))
        j = value[0] % 2 if value is not None else 0
        if value is not None:
            content_indices.add(j)
        second, _ = read(j, b, c, (0, 2) if first[-1] else (2, 2))
        views[first, second] += 1
    assert content_indices == {1 - i}
    return views


def run():
    # A malicious transcript with no verdict dependence on the chosen
    # address should preserve equality of views for this finite example.
    lhs, rhs = transcript(0), transcript(1)
    assert lhs == rhs
    print(f"two-slot adaptive runs/world={lhs.total()} TV={distance(lhs, rhs)}")

    # Abstract selective failure experiment. The payload-only checker
    # accepts exactly the requests in a subset. Hide or reveal its status.
    statuses = [Counter({i == 0: 1}) for i in range(2)]
    fixed = [Counter({"always send": 1}) for _ in range(2)]
    assert distance(*statuses) == 1 and distance(*fixed) == 0
    print(
        f"visible status TV={distance(*statuses)} fixed schedule TV={distance(*fixed)}"
    )

    errors = [v for v in VECTORS if v != ZERO]
    missed = {v: {c for c in CHECKS if times(c, v) == ZERO} for v in errors}
    one = max(map(len, missed.values()))
    # Until first false acceptance, every attempted nonzero offset yielded
    # rejection. The two attempts on that branch form a fixed pair.
    two = max(len(missed[u] | missed[v]) for u, v in product(errors, repeat=2))
    assert (one, two) == (4, 7)
    print(
        f"one wrong reply worst={one}/{len(CHECKS)} two attempts worst={two}/{len(CHECKS)}"
    )

    # Bytes using 32-bit words in Z/(2^32), bit-packed C. No framing,
    # key-derivation scratch or materialized public matrix A.
    n, page, dim, rows = 2**16, 8192, 2048, 160
    size = n * page
    # m*b fixed. H+Z in raw 32-bit words has the continuous AM-GM
    # lower bound 8 sqrt(d*k*size) bytes, then round up to one byte.
    floor_bytes = isqrt(64 * dim * rows * size - 1) + 1

    def table_bytes(b):
        return 4 * (dim * b + rows * (size // b))

    best = min((table_bytes(1 << bits), 1 << bits) for bits in range(size.bit_length()))
    assert best == (table_bytes(page), page) and best[0] >= floor_bytes
    print(
        {
            "min_H_Z_bytes_fixed_layout": floor_bytes,
            "best_pow2_page": best[1],
            "db": n * page,
            "H": 4 * page * dim,
            "C": rows * page // 8,
            "Z": 4 * rows * n,
            "query": 4 * n,
            "reply": 4 * page,
            "check_terms": (n + page) * rows,
            "setup_products_dense": n * page * (dim + rows),
        }
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    run()
