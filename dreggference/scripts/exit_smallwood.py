"""Partial arithmetic cost for an illustrative SmallWood+ LCS, paper 2026/2880.

No opening, gas estimate or proof of security. Count GF(2^16) multiplications
for dense and Toeplitz challenge matrices. The latter is a proposed change.
"""
from functools import cache
from itertools import product
from math import ceil, comb, log2
from random import Random

N = 2048
BITS = 128
# 19 permutations and four groups. Only CICO inputs and checkpoint states.
WORDS = 19 * (1344 + 3 * 1600) // 16


def geometry(s):
    # Equations (5), LCS query error and section 4 size formulas.
    for q in range(1, 200):
        dp, dq = s+q-1, 2*s+q-1
        if (comb(dq, q) << BITS) <= comb(N, q):
            break
    else:
        raise ValueError("no admissible query count in this screen")
    h = ceil((BITS+log2(comb(N, dp+2)))/16)
    assert (comb(N, dp+2) << BITS) <= (1 << (16*h))
    cols = ceil(WORDS/s) + 8*ceil((dq+1)/(dp+1))
    return h, cols, q


def mul(x, y):
    # Polynomial basis modulo X^16+X^12+X^3+X+1.
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x = (x << 1) ^ (0x1100B if x >> 15 else 0)
    return z


@cache
def cost(h, n):
    if not h or not n:
        return 0
    if h == 1 or n == 1:
        return h*n
    if h//2 != n//2:
        d = min(h, n)
        return cost(d, d) + cost(h-d, n) + cost(h, n-d)
    # Split the largest even square, peel any remaining column and row.
    return 3*cost(h//2, n//2) + (h%2)*n + (n%2)*(h-h%2)


def apply(seed, vector, h, structured):
    """Hankel form of a Toeplitz matrix, reversing the input column order."""
    n = len(vector)
    assert len(seed) == h+n-1
    if not structured or h == 1 or n == 1:
        out = [0]*h
        for i in range(h):
            for j in range(n):
                out[i] ^= mul(seed[i+j], vector[j])
        return out, h*n
    # A Hankel split has equal off-diagonal blocks only for square blocks.
    a, b = h//2, n//2
    l = a+b-1
    def sub(offset):
        return seed[offset:offset+l]

    def plus(x, y):
        return [i ^ j for i, j in zip(x, y, strict=True)]

    lo, hi = vector[:b], vector[b:2*b]
    # The three-product identity works if the two off-diagonals agree.
    # Split the wider or taller dimension into squares first.
    if a != b:
        d = min(h, n)
        if n > h:
            x, cx = apply(seed[:2*d-1], vector[:d], h, True)
            y, cy = apply(seed[d:], vector[d:], h, True)
            return plus(x, y), cx+cy
        x, cx = apply(seed[:2*d-1], vector, d, True)
        y, cy = apply(seed[d:], vector, h-d, True)
        return x+y, cx+cy

    mid, cm = apply(sub(a), plus(lo, hi), a, True)
    x, cx = apply(plus(sub(0), sub(a)), lo, a, True)
    y, cy = apply(plus(sub(a+b), sub(a)), hi, a, True)
    out = plus(mid, x) + plus(mid, y)
    count = cm+cx+cy
    if n%2:
        for i in range(2*a):
            out[i] ^= mul(seed[i+2*b], vector[-1])
            count += 1
    if h%2:
        tail, extra = apply(seed[2*a:], vector, 1, False)
        out += tail
        count += extra
    return out, count


def test():
    # Each nonzero binary input gives all possible outputs equally often.
    for h, n in product(range(1, 5), repeat=2):
        for vector in product(range(2), repeat=n):
            if not any(vector):
                continue
            freq = {}
            for seed in product(range(2), repeat=h+n-1):
                out, _ = apply(seed, vector, h, False)
                key = tuple(out)
                freq[key] = freq.get(key, 0)+1
            assert len(freq) == 2**h and set(freq.values()) == {2**(n-1)}
    rng = Random(20262880)
    for s in [32, 36, 64, 89, 128]:
        h, n, q = geometry(s)
        seed = [rng.randrange(65536) for _ in range(h+n-1)]
        for _ in range(q):
            col = [rng.randrange(65536) for _ in range(n)]
            actual, used = apply(seed, col, h, True)
            assert actual == apply(seed, col, h, False)[0] and used == cost(h, n)
        print(f"width={s} rows={h} cols={n} queries={q} "
              f"dense={q*h*n} structured={q*used} challenge_words={h+n-1}")
    for f in (1, 2, 4, 8):
        cells = 19*(1344+(f-1)*1600)//16
        print(f"flatten={f} checkpoint_and_input_cells={cells}")
    for size in [37900, 41300, 45000, 49475]:
        print(f"bytes={size} floor={21000+40*size} "
              f"verification_allowance={2000000-21000-16*size-87384}")


if __name__ == "__main__":
    test()
