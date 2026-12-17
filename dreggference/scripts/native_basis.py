"""Cross-check the Quarter low MLE and all opened fibers in one tower basis."""
from functools import reduce
from operator import xor
from struct import unpack_from

from tower_fold import EVM, MASK, gf, matrices

FORWARD, _ = matrices()
ZERO = (0,) * 5


def transport(x):
    return reduce(xor, (v for i, v in enumerate(FORWARD) if x >> i & 1), 0)


def mul(x, y):
    a, b = x & MASK, x >> 32
    c, d = y & MASK, y >> 32
    if not d:
        return gf(a, c) | gf(b, c) << 32
    u = gf(a, c)
    return (u ^ gf(gf(b, d), 1 << 25)) | (u ^ gf(a ^ b, c ^ d)) << 32


def add(a, b):
    return tuple(map(xor, a, b))


def scale(a, x):
    return tuple(mul(w, x) for w in a)


def product(a, b):
    c = [0] * 9
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] ^= mul(x, y)
    for i in range(8, 4, -1):
        c[i - 5] ^= c[i]
        c[i - 3] ^= c[i]
    return tuple(c[:5])


def domain(embed):
    # Last column is the affine offset. Normalize, then apply z -> z² + z.
    row = [embed(1 << i) for i in range(24)]
    rows = []
    for _ in range(15):
        inv = row[0]
        for _ in range(62):
            inv = mul(mul(inv, inv), row[0])
        inv = mul(inv, inv)
        row = [mul(x, inv) for x in row]
        assert row[0] == 1
        rows.append(row)
        row = [mul(x, x) ^ x for x in row[1:]]
    return rows


def point(row, pos):
    return reduce(xor, (v for i, v in enumerate(row[:-1]) if pos >> i & 1), row[-1])


def evaluate(poly, coords, multiply):
    for x in coords:
        poly = [add(a, multiply(b, x)) for a, b in zip(poly[::2], poly[1::2])]
    (value,) = poly
    return value


def main():
    fixtures = EVM / 'test/fixtures'
    segment = (fixtures / 'binpcs/jsp2.bin').read_bytes()
    tree = (fixtures / 'jsp2-tree.bin').read_bytes()

    def ext(offset):
        return tuple(map(transport, unpack_from('<5Q', segment, offset)))

    coeffs = [ext(1872 + i * 40) for i in range(257)]
    answers = 12152
    tail = [ext(answers + 95 * 8 + 40 * i) for i in range(8)]
    assert evaluate(coeffs[:-1], tail, product) == ext(answers + 30 * 8)
    folds = [ext(answers + 35 * 8 + 40 * i) for i in range(12)]
    rows = domain(transport)
    count = int.from_bytes(tree[48:80], 'big')
    assert count == 58
    for i in range(count):
        start = 80 + i * 544
        q = int.from_bytes(tree[start:start + 32], 'big')
        fiber = [(transport(x), *ZERO[1:]) for x in unpack_from('<64Q', tree, start + 32)]
        for s in range(6):
            alpha, beta = folds[2*s:2*s+2]
            def fold(j, a, b):
                x = point(rows[s], 2*j)
                y = point(rows[s+1], j)
                weight = add(add(alpha, scale(beta, y)), (x, *ZERO[1:]))
                return add(a, product(weight, add(a, b)))
            pairs = zip(fiber[::2], fiber[1::2])
            fiber = [fold(j, a, b) for j, (a, b) in enumerate(pairs, q * (len(fiber) // 2))]
        coords = [point(rows[6+s], q >> s) for s in range(9)]
        low = evaluate(coeffs[:-1], coords[:8], scale)
        assert fiber == [add(low, scale(coeffs[-1], coords[8]))]
    print(f'Quarter fixture: low MLE and {count} folded leaves match in tower coordinates')

    # Proposed new domain only. Each normalized row must retain binary rank.
    for row in domain(lambda x: x):
        pivots = {}
        for v in row:
            assert 0 < v <= MASK
            while v.bit_length() in pivots:
                v ^= pivots[v.bit_length()]
            assert v
            pivots[v.bit_length()] = v
    print('New GF32 domain: all 15 rows independent including their coset offsets')


if __name__ == '__main__':
    main()
