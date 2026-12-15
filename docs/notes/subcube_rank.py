"""Check the rank law in subcube-rank.md, using exact counts throughout."""
from collections import Counter
from fractions import Fraction
from math import comb, log2


def failure(p, k):
    """Failure after k free address bits (k >= 3), excluding selector."""
    assert k >= 3
    b = Fraction(1, p**4)
    a = Fraction(1, p**2) - b
    h = 1 - b
    growth = (1, h, h**2, h * a**2)
    return sum(comb(k, j) * b**(k-j) * weight for j, weight in enumerate(growth))


def nine(p):
    b = Fraction(1, p**4)
    a = Fraction(1, p**2) - b
    h = 1 - b
    low = b**3 + 3*h*b**2 + 3*h*a*b
    zero_corner_four = 3*h*(h-a) / p**5
    full = 1 - failure(p, 3)
    four = failure(p, 3) - low - zero_corner_four
    return low + zero_corner_four + four / p + full / p**5


def mul(x, y):
    """GF(32) = GF(2)[X] / (X^5 + X^2 + 1)."""
    v = 0
    while y:
        if y & 1:
            v ^= x
        x = (x << 1) ^ (0x25 if x & 16 else 0)
        y >>= 1
    return v


def check():
    field = range(32)
    for x in range(1, 32):
        assert len({mul(x, y) for y in field}) == 32

    # Every U in GF(32), including the full space.
    spaces = {frozenset([0])}
    for d, expected in enumerate((
        {1: 2, 2: 30}, {2: 2, 3: 6, 4: 24},
        {3: 2, 4: 6, 5: 24}, {4: 2, 5: 30}, {5: 32},
    ), start=1):
        spaces = {u | {x ^ y for y in u} for u in spaces for x in field if x not in u}
        assert len(spaces) == (31, 155, 155, 31, 1)[d-1]
        for u in spaces:
            counts = Counter()
            for r in field:
                span = {x ^ mul(r, y) for x in u for y in u}
                counts[len(span).bit_length() - 1] += 1
            assert counts == expected

    # Direct MLE weights for the contiguous 8+1 mask layout.
    # Merge indistinguishable (span, corner) states to count all 32^4 inputs.
    states = Counter({(frozenset([0, 1]), 1): 1})
    for _ in range(3):
        nxt = Counter()
        for (u, corner), n in states.items():
            for r in field:
                span = frozenset(mul(1 ^ r, x) ^ mul(r, y) for x in u for y in u)
                nxt[span, mul(1 ^ r, corner)] += n
        states = nxt
    assert sum(states.values()) == 32**3
    assert Fraction(sum(n for (u, _), n in states.items() if len(u) < 32), 32**3) == failure(2, 3)
    misses = 0
    for (u, corner), n in states.items():
        for r in field:
            base = {mul(1 ^ r, x) for x in u}
            extra = mul(r, corner)
            if len(base | {x ^ extra for x in base}) < 32:
                misses += n
    assert Fraction(misses, 32**4) == nine(2)


if __name__ == '__main__':
    check()
    print("GF(32): all 373 nonzero subspaces and all 32^4 nine-slot inputs passed")
    p = 2**61 - 2**54 + 1
    m = 18
    print("slots     -log2(failure)     including selector for m=18")
    for slots, k, prob in [(8, 3, failure(p, 3)), (9, 4, nine(p)),
                           (16, 4, failure(p, 4)), (32, 5, failure(p, 5))]:
        total = 1 - (1 - prob) * (1 - Fraction(1, p**5))**(m-k)
        print(f"{slots:5d} { -log2(prob):18.3f} { -log2(total):31.3f}")
