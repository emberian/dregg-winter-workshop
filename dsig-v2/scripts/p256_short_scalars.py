#!/usr/bin/env python3
"""Short scalars for P-256 ECDSA verification, checked on random signatures.

Verification accepts (r, s) on digest e and key Q when R = u1 G + u2 Q has x(R) = r (mod n),
u1 = e/s, u2 = r/s (mod n). Three ways to replace the two 256-bit scalars by short ones:

  idea3d   The proposal: a short (k1, k2, k3) with k1 + k2 u1 + k3 u2 = 0 (mod n), then
           k1 R + k2 G + k3 Q = O. The lattice has determinant n, so ||k||_inf ~ n^(1/3).
  true3d   The relation k1 R + k2 G + k3 Q = O actually needs, for unknown log_G Q, both
           k2 = -k1 u1 and k3 = -k1 u2 (mod n): a lattice of determinant n^2, ~ n^(2/3).
  antipa   Antipa et al., "Accelerated verification of ECDSA signatures" (SAC 2005): a short
           (v, w) with v u2 = w (mod n), then v R - w Q - a0 G - a1 G' = O with
           a0 + 2^128 a1 = v u1 (mod n), G' = 2^128 G a constant. Four scalars of <= 128 bits.

For each signature the script reports the largest scalar bit length and whether the point
equation holds. Exact integer arithmetic throughout.

Usage: p256_short_scalars.py [trials] [seed]
"""

import random
import sys
from fractions import Fraction

P = 2**256 - 2**224 + 2**192 + 2**96 - 1
N = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
A = P - 3
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
G = (0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
     0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5)
O = None


def add(p1, p2):
    if p1 is O:
        return p2
    if p2 is O:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return O
        lam = (3 * x1 * x1 + A) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    return (x3, (lam * (x1 - x3) - y1) % P)


def neg(p1):
    return O if p1 is O else (p1[0], (-p1[1]) % P)


def mul(k, p1):
    if k < 0:
        return mul(-k, neg(p1))
    acc = O
    for bit in bin(k)[2:]:
        acc = add(acc, acc)
        if bit == "1":
            acc = add(acc, p1)
    return acc


def on_curve(p1):
    x, y = p1
    return (y * y - (x * x * x + A * x + B)) % P == 0


def lll(basis, delta=Fraction(3, 4)):
    """Textbook LLL with exact rationals; fine for dimension <= 4."""
    b = [list(v) for v in basis]
    n = len(b)

    def dot(u, v):
        return sum(x * y for x, y in zip(u, v))

    def gso():
        bs, mu = [], [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            v = [Fraction(x) for x in b[i]]
            for j in range(i):
                mu[i][j] = Fraction(dot(b[i], bs[j])) / dot(bs[j], bs[j])
                v = [vi - mu[i][j] * bj for vi, bj in zip(v, bs[j])]
            bs.append(v)
        return bs, mu

    bs, mu = gso()
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            q = round(mu[k][j])
            if q:
                b[k] = [x - q * y for x, y in zip(b[k], b[j])]
                bs, mu = gso()
        if dot(bs[k], bs[k]) >= (delta - mu[k][k - 1] ** 2) * dot(bs[k - 1], bs[k - 1]):
            k += 1
        else:
            b[k], b[k - 1] = b[k - 1], b[k]
            bs, mu = gso()
            k = max(k - 1, 1)
    return b


def inf_min(basis, span=2):
    """Smallest sup-norm nonzero vector among small combinations of a reduced basis."""
    best = None
    dim = len(basis)
    rng = range(-span, span + 1)

    def rec(i, coeffs):
        nonlocal best
        if i == dim:
            if any(coeffs):
                v = [sum(c * basis[j][t] for j, c in enumerate(coeffs)) for t in range(dim)]
                if best is None or max(map(abs, v)) < max(map(abs, best)):
                    best = v
            return
        for c in rng:
            rec(i + 1, coeffs + [c])

    rec(0, [])
    return best


def sign(rnd):
    d = rnd.randrange(1, N)
    q = mul(d, G)
    while True:
        e = rnd.getrandbits(256)
        k = rnd.randrange(1, N)
        rpt = mul(k, G)
        r = rpt[0] % N
        s = pow(k, -1, N) * (e + r * d) % N
        if r and s:
            return q, e, r, s


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    rnd = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    g128 = mul(2**128, G)
    stats = {k: {"bits": 0, "holds": 0} for k in ("idea3d", "true3d", "antipa")}
    for _ in range(trials):
        q, e, r, s = sign(rnd)
        w = pow(s, -1, N)
        u1, u2 = e * w % N, r * w % N
        rpt = add(mul(u1, G), mul(u2, q))
        assert rpt is not O and rpt[0] % N == r and on_curve(rpt)

        k = inf_min(lll([[N, 0, 0], [-u1, 1, 0], [-u2, 0, 1]]))
        assert (k[0] + k[1] * u1 + k[2] * u2) % N == 0
        st = stats["idea3d"]
        st["bits"] = max(st["bits"], max(abs(x).bit_length() for x in k))
        st["holds"] += add(add(mul(k[0], rpt), mul(k[1], G)), mul(k[2], q)) is O

        k = inf_min(lll([[1, -u1, -u2], [0, N, 0], [0, 0, N]]))
        assert (k[1] + k[0] * u1) % N == 0 and (k[2] + k[0] * u2) % N == 0 and k[0] % N
        st = stats["true3d"]
        st["bits"] = max(st["bits"], max(abs(x).bit_length() for x in k))
        st["holds"] += add(add(mul(k[0], rpt), mul(k[1], G)), mul(k[2], q)) is O

        v, wv = inf_min(lll([[1, u2], [0, N]]))
        assert (v * u2 - wv) % N == 0 and v % N
        a = v * u1 % N
        a0, a1 = a % 2**128, a >> 128
        st = stats["antipa"]
        st["bits"] = max(st["bits"], max(abs(x).bit_length() for x in (v, wv, a0, a1)))
        lhs = add(add(mul(v, rpt), neg(mul(wv, q))), neg(add(mul(a0, G), mul(a1, g128))))
        st["holds"] += lhs is O
    for name, st in stats.items():
        print(f"{name}: max scalar bits {st['bits']}, point equation holds {st['holds']}/{trials}")


if __name__ == "__main__":
    main()
