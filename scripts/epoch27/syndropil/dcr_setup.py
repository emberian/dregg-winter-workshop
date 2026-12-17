#!/usr/bin/env python3
"""Check the systematic syndrome and packed small-field projection. Public toy coins."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from plan import BONSAI

PRIMES = (61, 67, 71, 73, 79)
M = prod(PRIMES)
P = 2**31 - 1
BOUND = 697_866_057


def crt(residues):
    total = 0
    for x, r in zip(residues, PRIMES, strict=True):
        cofactor = M // r
        total += x * cofactor * pow(cofactor, -1, r)
    return total % M


def center(x):
    return (x + M // 2) % M - M // 2


def elimination():
    """All invertible scalar pivots, two retained rows, both real and uniform labels."""
    r = 3
    real, null = Counter(), Counter()
    for pivot, u, v in product(range(1, r), range(r), range(r)):
        b = tuple((-x * pow(pivot, -1, r)) % r for x in (u, v))
        for s, h, e, f in product(range(r), repeat=4):
            labels = (pivot * s + h, u * s + e, v * s + f)
            z = tuple((x + a * labels[0]) % r for a, x in zip(b, labels[1:]))
            assert z == ((e + b[0] * h) % r, (f + b[1] * h) % r)
            real[b, (h, e, f)] += 1
        for a, c, d in product(range(r), repeat=3):
            null[b, ((c + b[0] * a) % r, (d + b[1] * a) % r)] += 1
    assert len(real) == r**5 and set(real.values()) == {(r - 1) * r}
    assert len(null) == r**4 and set(null.values()) == {(r - 1) * r}
    print("F3 elimination", sum(real.values()), "real,", sum(null.values()), "uniform")


def multiply(x, w):
    return [sum(a * b for a, b in zip(x, col, strict=True))
            for col in zip(*w, strict=True)]


def add(x, y, sign=1):
    return [(a + sign * b) % M for a, b in zip(x, y, strict=True)]


def sparse(x, w):
    out = [0] * len(w[0])
    for a, row in zip(x, w, strict=True):
        if a:
            out = add(out, [a * b for b in row])
    return out


def packed_test():
    rng = Random(20261216)
    k, n, d = 64, 47, 32
    w = [[rng.randint(-127, 127) for _ in range(n)] for _ in range(k)]
    # Store G=B^T, so all vectors are row vectors.
    g = [[crt(rng.randrange(r) for r in PRIMES) for _ in range(k)] for _ in range(d)]
    hint = [[v % M for v in multiply(row, w)] for row in g]

    def errors(length):
        return [crt(rng.randrange(r) if rng.randrange(32) == 0 else 0 for r in PRIMES)
                for _ in range(length)]

    probes = [[rng.randrange(P) for _ in range(4)] for _ in range(n)]
    tags = [multiply(row, probes) for row in w]

    def valid(x, y):
        return [v % P for v in multiply(x, tags)] == [v % P for v in multiply(y, probes)]

    x = [rng.randint(-511, 511) for _ in range(k)]
    for _ in range(9):
        h, e = errors(d), errors(k)
        pad = add(sparse(h, g), e)
        correction = add(sparse(h, hint), sparse(e, w))
        q = add(x, pad)
        z = [v % M for v in multiply(q, w)]
        recovered = [center(v) for v in add(z, correction, -1)]
        assert recovered == multiply(x, w) and valid(x, recovered)
        z[0] = (z[0] + M // 61) % M
        assert not valid(x, [center(v) for v in add(z, correction, -1)])
        for r in PRIMES:
            # Independent direct computation without the hint or sparse routines.
            field_pad = [(a + b) % r for a, b in zip(
                multiply([v % r for v in h], [[v % r for v in row] for row in g]), e
            )]
            assert field_pad == [v % r for v in pad]
            assert [v % r for v in multiply(field_pad, w)] == [v % r for v in correction]
        x = [v % 1023 - 511 for v in (recovered + x)[:k]]
    assert 2 * BOUND < M < P and BOUND + M // 2 < P
    for v in (-BOUND, -1, 0, 1, BOUND):
        assert center(crt(v % r for r in PRIMES)) == v
    # A single changed CRT limb evades a uniform ring probe for 1/61 of draws.
    delta = M // PRIMES[0]
    assert sum((a * delta) % M == 0 for a in range(PRIMES[0])) == 1
    assert delta % P != 0
    # Empty h in one field leaves every zero-error coordinate unchanged there.
    h = [M // 67] * d
    assert all(v % 61 == 0 for v in sparse(h, g))
    print("9 adaptive rows, 45 field checks, 9 changed replies rejected, lift endpoints, ring and empty-tail controls")


def costs():
    x = sum(k for k, _ in BONSAI)
    y = sum(n for _, n in BONSAI)
    size = sum(k * n for k, n in BONSAI)
    assert (len(BONSAI), x, y, size) == (256, 2162688, 3899392, 24326963200)
    assert max(k for k, _ in BONSAI) * 127 * (M - 1) < 2**63
    assert M == 1673450759 and all(
        all(r % i for i in range(2, r)) for r in PRIMES
    )
    rates = [Fraction(r - 1, 32 * r) for r in PRIMES]
    union = 1 - prod(1 - p for p in rates)
    print("M", M, "packed support", float(union), "eW", round(9 * size * union))
    for d in (512, 4096):
        assert max(PRIMES) <= (d.bit_length() - 1)**2
        assert all(p**5 * d**3 >= 1 for p in rates)  # rate >= d^(-3/5)
        work = 9 * union * (size + d * (x + y))
        empty = [float((1 - p) ** d) for p in rates]
        print(d, dict(
            G_bytes=4*d*sum({k for k, _ in BONSAI}),
            hint_bytes=4*d*y,
            setup_mac=d*size,
            expected_mac=round(work),
            direct_fraction=float(work / (9 * size)),
            max_empty=max(empty),
            expected_empty_rows_fields=9*len(BONSAI)*sum(empty),
        ))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    elimination()
    packed_test()
    costs()
