"""Late polynomial fingerprints over C127's own 30-bit prime limbs.

Run with python3 -B pilot_extension.py [VFHE_EXPORT_DIGITS_directory].
The no-argument branch checks all 26 primes. An optional fixture exercises
the channel pullback for every real centered tensor digit at every surviving
target prime. This does not check a key switch or prove a committed opening.

The projective MLE identity uses (1, alpha^(2^i)) on bit i. Standard MLE
openings require normalization by the product of (1 + alpha^(2^i)). A zero
factor must be handled separately. The challenge coins here are PUBLIC test
data. A sound test needs independent late coins and authenticated operands.
"""

import argparse
import random
from pathlib import Path

import numpy as np
from ring_check import primes

ONE = (1,) + (0,) * 7
ZERO = (0,) * 8
U = (0, 1) + (0,) * 6
FAST = primes(1024, 11)
WIDE = primes(2048, 21)


class Ext8:
    """Polynomial arithmetic modulo u^8-c over F_p."""

    def __init__(self, p, c):
        self.p, self.c = p, c

    def add(self, x, y):
        return tuple((a + b) % self.p for a, b in zip(x, y, strict=True))

    def mul(self, x, y):
        out = [0] * 8
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                out[(i + j) % 8] += a * b * (self.c if i + j >= 8 else 1)
        return tuple(v % self.p for v in out)

    def power(self, x, n):
        acc = ONE
        while n:
            if n & 1:
                acc = self.mul(acc, x)
            x = self.mul(x, x)
            n >>= 1
        return acc

    def mle(self, data, alpha):
        values = [(x,) + (0,) * 7 for x in data]
        while len(values) > 1:
            values = [
                self.add(x, self.mul(alpha, y))
                for x, y in zip(values[::2], values[1::2], strict=True)
            ]
            alpha = self.mul(alpha, alpha)
        return values[0]

    def dot(self, data, powers):
        value = ZERO
        for x, v in zip(data, powers, strict=True):
            value = self.add(value, tuple(int(x) * a for a in v))
        return value


def field_checks(alpha, rng):
    ps = sorted(set(FAST + WIDE))
    assert len(ps) == 26
    for p in ps:
        assert p % 8 == 1
        candidates = [7, 11, 13] + ([6239] if p in FAST else [])
        good = [c for c in candidates if pow(c, (p - 1) // 2, p) == p - 1]
        assert any(c in good for c in (7, 11, 13))
        if p in FAST:
            assert 6239 in good
        for c in good:
            e = Ext8(p, c)
            # Rabin's degree-eight criterion: f divides X^(p^8)-X and
            # gcd(f, X^(p^4)-X)=1. The second remainder is -2u, a unit.
            assert e.power(U, p**4) == (0, p - 1) + (0,) * 6
            assert e.power(U, p**8) == U
            powers = [ONE]
            for _ in range(63):
                powers.append(e.mul(powers[-1], alpha))
            y = [rng.randrange(p) for _ in range(64)]
            assert e.mle(y, alpha) == e.dot(y, powers)
            assert e.dot([1, -2, 1], powers[4:7]) != ZERO
        # A tempting reduction constant 1 gives zero divisors. Multiplying
        # the nonzero elements 1-u and 1+u+...+u^7 annihilates both.
        assert Ext8(p, 1).mul((1, -1) + (0,) * 6, (1,) * 8) == ZERO
    print(
        "primes=26 shared_constant_1024=6239 tiny_union=7,11,13 "
        "frobenius=pass mle=pass second_difference=detected reducible_control=pass"
    )


def safe_matmul(a, b, p):
    # At most eight products of values of magnitude <2^30 in each signed
    # 64-bit dot. Reduce partial sums before accumulating across blocks.
    n = a.shape[1] // 8
    return (
        sum(
            (x @ y) % p
            for x, y in zip(np.split(a, n, axis=1), np.split(b, n), strict=True)
        )
        % p
    )


def fixture(root, alpha):
    rows = groups = 0
    for layer, level in enumerate((10, 8, 6)):
        w = (
            np.fromfile(root / f"{layer}.weights", dtype=np.int8)
            .reshape(128, 64)
            .astype(np.int64)
        )
        assert np.abs(w).max() <= 1
        tables = []
        for p in FAST[: level - 2]:
            e = Ext8(p, 6239)
            r = np.array([e.power(alpha, i) for i in range(64)], dtype=np.int64)
            tables.append((p, r, (w @ r) % p))
        for digit, source in enumerate(FAST[:level]):
            x = (
                np.fromfile(root / f"{layer}-{digit}.digits", dtype="<i4")
                .reshape(128, 18432)
                .T.astype(np.int64)
            )
            assert np.abs(x).max() <= source // 2
            y = x @ w
            for p, r, pull in tables:
                left = safe_matmul(y % p, r, p)
                right = safe_matmul(x, pull, p)
                assert np.array_equal(left, right)
                last = y[-1:].copy()
                last[0, -1] += 1
                assert not np.array_equal(safe_matmul(last % p, r, p), right[-1:])
                rows += len(x)
                groups += 1
    assert (groups, rows) == (152, 2801664)
    print(
        f"groups={groups} rows={rows} extension_coordinates={8 * rows} "
        "pullback=pass changed_final_word=detected"
    )


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("directory", type=Path, nargs="?")
    args = ap.parse_args()
    if not __debug__:
        ap.error("assertions required")
    rng = random.Random(20261216)
    a = tuple(rng.randrange(1 << 20) for _ in range(8))
    field_checks(a, rng)
    if args.directory is not None:
        fixture(args.directory, a)
