"""Arithmetic experiment for a smaller opening of Plonky3's binary Keccak AIR.

Only the AIR's terminal state equation and the resulting two linear readings.
No Plonky3 transcript, proof of proximity, committed trace or payment authority.
"""
from functools import reduce
from operator import xor
from random import Random

from row_program import RHO, RC
from row_cut_cost import gf64

MASK = (1 << 64) - 1
B = 1 << 192
rng = Random(5302)
LANES = range(25)
BITS = range(64)


def mul(x, y):
    """Same two defining polynomials as Plonky3 Poly64 and Poly192."""
    a, b, c = x & MASK, (x >> 64) & MASK, x >> 128
    d, e, f = y & MASK, (y >> 64) & MASK, y >> 128
    p, q, r = gf64(a, d), gf64(b, e), gf64(c, f)
    s = gf64(b ^ c, e ^ f) ^ q ^ r
    t = gf64(a ^ b, d ^ e) ^ p ^ q
    u = gf64(a ^ c, d ^ f) ^ p ^ r
    return (p ^ s) | ((t ^ s ^ r) << 64) | ((u ^ q ^ r) << 128)


def total(xs):
    return reduce(xor, xs, 0)


def dot(x, y):
    return total(mul(a, b) for a, b in zip(x, y, strict=True))


def powers(top, alpha):
    v = [1]
    for _ in range(top):
        v.append(mul(v[-1], alpha))
    return v


def eq(point):
    v = [1]
    for t in point:
        hi = [mul(t, x) for x in v]
        v = [x ^ y for x, y in zip(v, hi)] + hi
    return v


def corr(t, u):
    """All 64 sums over z of eq(u,z) eq(t,(z+shift) mod 64)."""
    r = t[5] ^ u[5]
    acc = [1 ^ r, r]
    for k in range(4, -1, -1):
        carry = mul(u[k], 1 ^ t[k])
        out = []
        for i, x in enumerate(acc):
            diff = mul(t[k] ^ u[k], x)
            out.extend((x ^ diff, diff ^ mul(carry, x ^ acc[(i + 1) % len(acc)])))
        acc = out
    return acc


def dest(i):
    x, y = i % 5, i // 5
    return y + 5 * ((2*x + 3*y) % 5)


def adjacent(i, j):
    return 5*(i//5) + (i+j) % 5


def forward(a):
    """Theta, rho and pi before chi. Every entry is an extension element."""
    c = [[total(a[i][k] for i in range(x, 25, 5)) for k in BITS] for x in range(5)]
    b = [[0]*64 for _ in LANES]
    for i in LANES:
        for k in BITS:
            b[dest(i)][(k+RHO[i]) % 64] = (
                a[i][k] ^ c[(i-1) % 5][k] ^ c[(i+1) % 5][(k-1) % 64]
            )
    return b


def chi(v):
    return [v[i] ^ mul(1 ^ v[adjacent(i, 1)], v[adjacent(i, 2)]) for i in LANES]


def fold(values, t):
    return [a ^ mul(t, a ^ b) for a, b in zip(values[::2], values[1::2], strict=True)]


def reduce_claim(target, tables, degree, gate):
    """Evaluate round polynomial on nodes 0..degree. Node 1 is implied."""
    challenges = []
    for _ in range(6):
        values = []
        for j in range(degree+1):
            if j < 2:
                rows = [v[j::2] for v in tables]
            else:
                rows = [fold(v, j) for v in tables]
            values.append(total(gate(x) for x in zip(*rows, strict=True)))
        assert values[1] == target ^ values[0]
        t = rng.randrange(B)
        challenges.append(t)
        tables = [fold(v, t) for v in tables]
        # In characteristic two all four degree-3 denominators are 2*3.
        denominator = (6, 6, 6, 6) if degree == 3 else (2, 3, 6)
        check = 0
        for j, v in enumerate(values):
            c = {2: 3, 3: 2, 6: 1}[denominator[j]]
            for k in range(degree+1):
                if k != j:
                    c = mul(c, t ^ k)
            check ^= mul(v, c)
        target = total(gate(x) for x in zip(*tables, strict=True))
        assert mul(target, 6) == check
    return challenges, target, [v[0] for v in tables]


def test():
    sample = lambda: rng.randrange(B)
    a, n = [[[sample() for _ in BITS] for _ in LANES] for _ in range(2)]
    b = forward(a)
    flags, successor = [[sample() for _ in LANES] for _ in range(2)]
    alpha = sample()
    az = powers(64, alpha)
    weights = powers(24, az[64])[::-1]
    nz = [dot(weights, x) for x in zip(*n)]
    rc = [total(f for f, mask in zip(flags, RC) if mask >> z & 1) for z in BITS]
    literal = 0
    for i in LANES:
        for z in BITS:
            value = b[i][z] ^ mul(1 ^ b[adjacent(i, 1)][z], b[adjacent(i, 2)][z]) ^ n[i][z]
            literal = mul(literal, alpha) ^ mul(1 ^ flags[24], value) ^ (rc[z] if i == 0 else 0)

    def cubic(row):
        return mul(row[26], dot(weights, chi(row[:25])) ^ row[25])

    tables = b + [nz, az[:64][::-1]]
    partial = total(cubic(x) for x in zip(*tables))
    assert literal == mul(1 ^ flags[24], partial) ^ mul(weights[0], dot(rc, az[:64][::-1]))
    # partial must also be sent if the gate vanishes. Instead include the
    # gate inside the cubic, with no division by 1 + flags[24].
    gate = lambda row: mul(1 ^ flags[24], cubic(row))
    t, left, terminal = reduce_claim(mul(1 ^ flags[24], partial), tables, 3, gate)
    h = reduce(mul, (x ^ mul(1 ^ x, az[1 << k]) for k, x in enumerate(t)))
    assert left == gate(terminal[:26] + [h])
    scales = powers(25, sample())
    # Pull linear claims back to A and next A by integer lane shifts.
    def pull(r):
        l = [mul(scales[dest(i)], r[RHO[i]]) for i in LANES]
        m = [mul(scales[dest(i)], r[(RHO[i]+1) % 64]) for i in LANES]
        p = [total(l[j::5]) for j in range(5)]
        q = [total(m[j::5]) for j in range(5)]
        return [l[i] ^ p[(i+1) % 5] ^ q[(i-1) % 5] for i in LANES] + [
            mul(mul(scales[25], w), r[0]) for w in weights
        ]

    e = eq(t)
    rows = list(zip(*(pull(e[z:] + e[:z]) for z in BITS)))
    rhs = dot(scales, terminal[:26])
    u, target, opened = reduce_claim(rhs, a + n + rows, 2, lambda v: dot(v[:50], v[50:]))
    r = corr(t, u)
    assert r == [dot(eq(u), e[j:] + e[:j]) for j in BITS]
    assert target == dot(opened[:50], pull(r))
    # A fresh lane point reduces both 25-lane vectors to one pair of
    # readings of a padded, aligned 32-lane commitment at the same point.
    lane_eq = eq([sample() for _ in range(5)])
    bit_eq = eq(u)
    for state, meta, vals in [(a, flags, opened[:25]), (n, successor, opened[25:50])]:
        trace = state + [meta + [0]*39] + [[0]*64]*6
        expected = dot(lane_eq[:26], vals + [dot(meta, bit_eq[:25])])
        assert expected == dot([dot(x, bit_eq) for x in trace], lane_eq)
        vals[0] ^= 1
        assert expected != dot(lane_eq[:26], vals + [dot(meta, bit_eq[:25])])
    old = 1625*2*24
    new = (50+26+50+6*3+6*2)*24
    assert new == 3744
    print(f"terminal checks passed, fixed-width direct={old} B reduced={new} B saved={old-new} B")


if __name__ == "__main__":
    test()
