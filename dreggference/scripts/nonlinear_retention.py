#!/usr/bin/env python3
"""Deterministic value-only simulator for Bonsai Algebraic3 P2 retention.

Mirror cache_right_a, matmul_cached_right_a and square_a over the CRT ring.
One test process holds every share. No networking, MACs, sacrifice or security.
"""
import argparse
from math import sqrt
from time import perf_counter
from random import Random

Q = 1 << 12
M = ((1 << 61) - 1) * ((1 << 61) - (1 << 54) + 1)
HEADS, D, W = 16, 128, 32  # Bonsai 2B
rng = Random(1802)
masks = Random(7845)


def split(x):
    a = [masks.randrange(M) for _ in x]
    return a, [(v - r) % M for v, r in zip(x, a, strict=True)]


def add(x, y):
    return [(u + v) % M for u, v in zip(x, y, strict=True)]


def masked(x, r):
    return [(a + b - c) % M for a, b, c in zip(*x, r, strict=True)]


def mat(x, y, n):
    # Row-major k-by-n. Reduce after accumulating the dot products.
    assert len(y) == len(x) * n
    return [sum(a * b for a, b in zip(x, y[j::n], strict=True)) % M
            for j in range(n)]


class CachedRight:
    def __init__(self, y, n):
        self.n = n
        self.v = [masks.randrange(M) for _ in y[0]]
        self.parts = split(self.v)
        self.f = masked(y, self.v)  # only evaluators see F. Helper keeps V.

    def apply(self, x):
        u = [masks.randrange(M) for _ in x[0]]
        us = split(u)
        cs = split(mat(u, self.v, self.n))
        e = masked(x, u)
        out = [add(c, add(mat(e, v, self.n), mat(ui, self.f, self.n)))
               for ui, v, c in zip(us, self.parts, cs, strict=True)]
        out[0] = add(out[0], mat(e, self.f, self.n))
        return out


def square(x):
    u = [masks.randrange(M) for _ in x[0]]
    e = masked(x, u)
    us, cs = split(u), split([a*a % M for a in u])
    return [[(c + 2*a*b + i*b*b) % M
             for c, a, b in zip(ci, ui, e, strict=True)]
            for i, (ci, ui) in enumerate(zip(cs, us, strict=True))]


def cache(rows):
    keys, vals = zip(*rows)
    return (CachedRight(split([v for col in zip(*keys) for v in col]), len(rows)),
            CachedRight(split([v for row in vals for v in row]), D))


def read(query, block, decay):
    keys, vals = block
    scores = square(keys.apply(query))
    return vals.apply([[(s*g) % M for s, g in zip(row, decay, strict=True)]
                       for row in scores])


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def dual(x, factor):
    # Store the off-diagonal factor on just one side. No sqrt(2) rounding.
    return [a*b*(1 if i == j else factor)
            for i, a in enumerate(x) for j, b in enumerate(x) if j >= i]


def check(long=False):
    start_time = perf_counter()
    max_abs, max_raw, checked = 0., 0, 0
    for h in range(HEADS):
        gamma = 0.95 + h * 0.003

        def vector(scale):
            return [round(Q * rng.uniform(-scale, scale)) for _ in range(D)]

        # A full block is sealed exactly once. Only the unfinished tail
        # needs repacking. Compare the retained path with every original row.
        positions = [W-1, W, W+1, W+2, 2*W-1, 2*W, 2*W+1]
        if h == 0:
            positions.extend([512, 8192] if long else [512])
        rows = [(vector(1/sqrt(D)), vector(1)) for _ in range(positions[-1])]
        retained = []
        for t in positions:
            begin = perf_counter()
            while (len(retained)+1)*W <= t:
                start = len(retained)*W
                retained.append(cache(rows[start:start+W]))
            q = vector(1/sqrt(D))
            query = split(q)
            weights = [gamma**j for j in reversed(range(t))]
            decay = [round(Q*g) for g in weights]
            blocks = retained.copy()
            if t % W:
                blocks.append(cache(rows[len(retained)*W:t]))
            acc = [[0]*D, [0]*D]
            for i, block in enumerate(blocks):
                part = read(query, block, decay[i*W:(i+1)*W])
                acc = [add(a,b) for a,b in zip(acc, part, strict=True)]
            # First reconstruction, only in the test oracle.
            result = [((x + M//2) % M) - M//2 for x in add(*acc)]
            ds = [dot(q, k)**2 for k, _ in rows[:t]]
            if h == 0 and t <= 2*W+1:
                phi = dual(q, 2)
                assert [dot(phi, dual(k, 1)) for k, _ in rows[:t]] == ds
            for i, raw in enumerate(result):
                products = [s*v[i] for s, (_, v) in zip(ds, rows[:t], strict=True)]
                reference = dot(decay, products)
                assert abs(reference) < M//2 and raw == reference
                max_raw = max(max_raw, abs(raw))
                # Same Q12 inputs. Only public decay quantization differs.
                err = abs(raw / Q**6 - dot(weights, products) / Q**5)
                assert err <= sum(map(abs, products)) / (2 * Q**6) + 1e-14
                max_abs = max(max_abs, err)
                checked += 1
            if t >= 512:
                # Each cache has V, both shares of V and F for each K/V cell.
                raw_cells = 4 * 2 * t * D
                assert sum(len(a.v) for block in retained for a in block)*4 == raw_cells
                print(f"head 0, T={t}, retained ring cells {raw_cells}, "
                      f"cache extension, check and oracle {perf_counter()-begin:.3f}s")
    assert checked == (HEADS * 7 + (2 if long else 1)) * D
    print(f"simulation including oracle {perf_counter()-start_time:.3f}s")
    print(f"{checked} exact outputs, peak {max_raw.bit_length()} bits, "
          f"max abs decay error {max_abs:.9g}")
    s = round(sqrt(2)*Q)
    assert dot([1, 1], [1, -1]) == 0
    print(f"orthogonal pair with symmetric Q12 sqrt(2): {2*Q**2-s*s}/{Q**2}")


def budget():
    d2 = D*(D+1)//2
    dense = HEADS*D*d2
    print(f"dense elements {dense}, equal elements at {d2//2} tokens")
    print("T, factored elements, cache setup B, two matmuls B/query, raw bound bits")
    for t in (W, 512, 2048, d2//2, 8192):
        elements = 2*HEADS*D*t
        # ZmExt2 pair-held, both evaluator sends + helper. Excludes square.
        setup = (32 + 2*16) * elements
        online = 2*(16+32)*HEADS*(D+t)
        bound = t*D**2*Q**6  # |q|, |k|, |v|, |decay| <= Q
        assert bound < M//2
        print(t, elements, setup, online, bound.bit_length())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions for the retention oracle")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--long", action="store_true",
                        help="also retain and check 8192 tokens on one head (memory intensive)")
    check(parser.parse_args().long)
    budget()
