#!/usr/bin/env python3
"""One-buyer M31 mask algebra and whole-trunk accounting. Public test coins only."""

import sys
from itertools import product
from math import comb
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts/epoch27"))
sys.path.insert(0, str(ROOT / "hfhss/spikes"))
from lpn_mask_estimate import KS, P, dual_floor, miss_ok
from plan import BONSAI


def exact_linear_limit():
    """A scalar PRF linear in a 2-word key has a public 3-query relation."""
    p = 5
    rows = ((1, 2), (3, 4), (2, 1))

    def apply(row, key):
        return sum(a * b for a, b in zip(row, key, strict=True)) % p

    def vector(key):
        return tuple(apply(row, key) for row in rows)

    outputs = {vector(key) for key in product(range(p), repeat=2)}
    v = next(
        w
        for w in product(range(p), repeat=3)
        if any(w) and all(apply(w, col) == 0 for col in zip(*rows))
    )
    assert len(outputs) == p**2
    assert all(apply(v, out) == 0 for out in outputs)
    assert sum(apply(v, out) == 0 for out in product(range(p), repeat=3)) == p**2
    print("linear key: public relation accepts 25/25 generated, 25/125 uniform")


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True)) % P


def multiply(x, w):
    return [dot(x, col) for col in zip(*w, strict=True)]


def add(x, y, scale=1):
    return [(a + scale * b) % P for a, b in zip(x, y, strict=True)]


def sparse_product(pairs, rows):
    out = [0] * len(rows[0])
    for i, a in pairs:
        out = add(out, rows[i], a)
    return out


def algebra():
    """Toy dimensions. Check all corrections, plus controls on what gets hidden."""
    rng = Random(20261216)
    k, n, d, t = 24, 33, 6, 8

    def uniform(length):
        return [rng.randrange(P) for _ in range(length)]

    w = [[rng.randint(-127, 127) for _ in range(n)] for _ in range(k)]
    a = [uniform(k) for _ in range(d)]
    hint = [multiply(row, w) for row in a]  # untrusted provider
    probes = [uniform(n) for _ in range(4)]
    tags = [[dot(row, p) for row in w] for p in probes]

    def valid(x, y):
        return (
            len(x) == k
            and len(y) == n
            and all(0 <= v < P for v in x + y)
            and all(dot(x, u) == dot(y, p) for u, p in zip(tags, probes))
        )

    assert all(valid(x, y) for x, y in zip(a, hint))
    delta = [1, -1] + [0] * (n - 2)
    assert not valid(a[0], add(hint[0], delta))
    assert not valid(a[0], hint[1])

    seen = set()

    def packet(slot):
        if slot in seen:
            raise ValueError("used slot")
        seen.add(slot)
        h = uniform(d)
        e = [(i, rng.randrange(1, P)) for i in rng.sample(range(k), t)]
        r = multiply(h, a)
        for i, v in e:
            r[i] = (r[i] + v) % P
        c = add(multiply(h, hint), sparse_product(e, w))
        assert c == multiply(r, w)
        return r, c, e

    x = [rng.randint(-511, 511) for _ in range(k)]
    for slot in range(9):
        r, c, e = packet(slot)
        q = add(x, r)
        z = multiply(q, w)
        assert valid(q, z)
        assert not valid(q, add(z, delta))
        assert not valid(q, [z[0] + P] + z[1:])
        y = add(z, c, -1)
        assert y == multiply(x, w)
        # Wrong local correction survives a perfect masked product check.
        assert add(z, add(c, delta), -1) != y

        # If e's support leaks, the remaining d+1 columns are dependent.
        cols = [j for j in range(k) if j not in dict(e)][: d + 1]
        mat = [[row[j] for j in cols] for row in a]
        for i in range(d):
            # First d columns are invertible for this fixture.
            inv = pow(mat[i][i], -1, P)
            mat[i] = [v * inv % P for v in mat[i]]
            for j in range(d):
                if j != i:
                    mat[j] = add(mat[j], mat[i], -mat[j][i])
        v = [0] * k
        for j, coeff in zip(cols, [-row[-1] for row in mat] + [1]):
            v[j] = coeff
        assert all(dot(row, v) == 0 for row in a)
        assert dot(q, v) == dot(x, v) != 0
        # A later input can depend on the current result.
        nxt = [val % 1023 - 511 for val in y[:k]]
        assert add(add(nxt, r), q, -1) == add(nxt, x, -1)
        x = nxt
    try:
        packet(8)
    except ValueError:
        pass
    else:
        raise AssertionError("slot replay")
    print(
        "toy: 9 adaptive rows, setup/answer faults, replay, wrong local correction,"
        " support leakage and pad reuse checked"
    )


def weight(k, d):
    """Match LpnParams::for_profile_n1. Verify bounds exactly for this inventory."""
    m = dual_floor(k, d)
    total = sum(comb(k, i) * (P - 1) ** (i - 1) for i in range(1, m))
    assert total * 2**40 <= P**d < (total + comb(k, m) * (P - 1) ** (m - 1)) * 2**40
    lo, hi = 0, k - m
    while lo + 1 < hi:
        mid = (hi + lo) // 2
        if miss_ok(k, m, mid):
            hi = mid
        else:
            lo = mid
    assert not miss_ok(k, m, lo) and miss_ok(k, m, hi)
    return hi


def prices():
    x = sum(k for k, n in BONSAI)
    y = sum(n for k, n in BONSAI)
    size = sum(k * n for k, n in BONSAI)
    assert (len(BONSAI), x, y, size) == (256, 2162688, 3899392, 24326963200)
    assert set(KS) == {k for k, _ in BONSAI}
    print(
        "baseline",
        {
            "stock": 9 * (4 * y + 32 * len(BONSAI)),
            "probes": 16 * (x + y),
            "raw": size // 128 * 28,
            "row_packed": size // 128 * 33,
            "scales": 4 * y,
            "stock_mac": 9 * size,
            "max_live": 5 * 4 * max(n for k, n in BONSAI),
            "maverick_8x_bytes": 32 * size,
            "maverick_t160_mac": 9 * 160 * y,
        },
    )
    for d in (256, 512, 1024):
        t = {k: weight(k, d) for k in KS}
        dense_mask = d * x
        dense_image = d * y
        sparse_image = sum(t[k] * n for k, n in BONSAI)
        work = dense_mask + dense_image + sparse_image
        print(
            d,
            t,
            {
                "A_bytes": 4 * d * sum(KS),
                "hint_bytes": 4 * dense_image,
                "worker_setup_mac": d * size,
                "buyer_hint_check_mac": 4 * d * (x + y),
                "request_mac": 9 * work,
                "ratio": round(work / size, 5),
                "request_terms": tuple(
                    9 * i for i in (dense_mask, dense_image, sparse_image)
                ),
                "bytes_5_pass_hint": 5 * 4 * dense_image,
                "shared_setup_request_equivalent": d * size / (9 * (size - work)),
            },
        )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    exact_linear_limit()
    algebra()
    prices()
