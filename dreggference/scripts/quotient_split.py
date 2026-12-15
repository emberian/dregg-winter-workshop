"""Quarter quotient controls. Fixed challenges for arithmetic tests only."""
from functools import reduce
from random import Random
from struct import iter_unpack, unpack_from

from native_basis import ZERO, add, domain, evaluate, mul, product, scale, transport
from test_tower_wire import fixture
from tower_fold import MASK

ONE = (1, 0, 0, 0, 0)


def inv(x):
    assert x
    y = x
    for _ in range(62):
        y = mul(mul(y, y), x)
    return mul(y, y)


def quotient(coeff, norms, points):
    # Convert 256 lower coefficients and the extra degree-256 term.
    polys = [[c] for c in coeff[:-1]]
    linear = {1: 1}
    for k in norms:
        merged = []
        for a, b in zip(polys[::2], polys[1::2]):
            c = a + [ZERO] * len(b)
            for i, x in enumerate(b):
                for j, t in linear.items():
                    c[i+j] = add(c[i+j], scale(x, t))
            merged.append(c)
        polys = merged
        square = {2*i: mul(t, t) for i, t in linear.items()}
        linear = {i: mul(k, linear.get(i, 0) ^ square.get(i, 0))
                  for i in linear.keys() | square.keys()}
    poly = polys[0] + [ZERO]
    for i, t in linear.items():
        poly[i] = add(poly[i], scale(coeff[-1], t))
    for u in points:
        for i in range(len(poly)-1, 0, -1):
            poly[i-1] = add(poly[i-1], scale(poly[i], u))
        poly = poly[1:]
    return poly


def check(z, coeff, norms, points, claims, weights, q):
    assert len(q) == len(coeff) - len(points) and len(set(points)) == len(points)
    coords = [z]
    for k in norms:
        x = coords[-1]
        coords.append(scale(add(product(x, x), x), k))
    y = add(evaluate(coeff[:-1], coords[:-1], product), product(coeff[-1], coords[-1]))
    r = ZERO
    for c in reversed(q):
        r = add(product(r, z), c)
    a, v = ZERO, ONE
    for u, claim, w in zip(points, claims, weights, strict=True):
        d = add(z, scale(ONE, u))
        vw = scale(v, w)
        r = add(product(d, r), product(vw, claim))
        a = add(product(d, a), vw)
        v = product(d, v)
    return a == ONE and r == y


def test(small):
    raw = fixture(small)
    coeff = list(iter_unpack('<5Q', raw[:10280]))
    claims = list(iter_unpack('<5Q', raw[-2320:]))
    points = unpack_from('<522Q', raw, 1330*8)[::9]
    norms = [inv(mul(row[1], row[1]) ^ row[1])
             for row in domain((lambda x: x) if small else transport)[6:14]]
    weights = [inv(reduce(mul, (x ^ y for y in points if x != y))) for x in points]
    q = quotient(coeff, norms, points)
    rng = Random(8341)
    for shift in ([0, 32] if small else [None]):
        def part(xs):
            return xs if shift is None else [tuple((x >> shift) & MASK for x in c) for c in xs]
        c, y, h = map(part, (coeff, claims, q))
        for _ in range(2 if small else 1):
            z = tuple(rng.getrandbits(32 if small else 64) for _ in range(5))
            def accepts(ys=y, hint=h, ws=weights):
                return check(z, c, norms, points, ys, ws, hint)
            assert accepts()
            assert not accepts(ys=[add(y[0], ONE)] + y[1:])
            assert not accepts(hint=h[:-1] + [add(h[-1], ONE)])
            assert not accepts(ws=[weights[0] ^ 1] + weights[1:])
    print('split GF160' if small else 'original GF320', len(q), 'coefficients,',
          40*(len(q)+len(points)) + (4 if small else 8)*len(points), 'hint bytes')


if __name__ == '__main__':
    test(True)
    test(False)
