#!/usr/bin/env python3
"""Two exact return codecs. Synthetic checks and pinned shape counts only."""
from math import log, sqrt
from random import Random
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from plan import BONSAI

P = 2**31 - 1
F = 65537


def nearest(c, lo, b, p=P):
    """Nearest canonical z with these low bits in the circle modulo p."""
    m = 1 << b
    hmax = (p - 1 - lo) // m
    h = (c - lo) // m
    options = [lo + i*m for i in (0, hmax, h, h+1) if 0 <= i <= hmax]
    return min(options, key=lambda z: min(abs(z-c), p-abs(z-c)))


def moments(h):
    return sum(h) % F, sum(i*v for i, v in enumerate(h)) % F


def pack(z, b):
    return [i % (1 << b) for i in z], moments([i >> b for i in z])


def recover(c, wire, b):
    """One wrong high digit per block. None requests local recovery."""
    low, (a, d) = wire
    z = [nearest(v, u, b) for v, u in zip(c, low, strict=True)]
    r, s = moments([v >> b for v in z])
    e = (a - r) % F
    if e:
        i = (d - s) * pow(e, -1, F) % F
        if i >= len(z):
            return None
        z[i] = low[i] + ((((z[i] >> b) + e) % F) << b)
        if z[i] >= P:
            return None
    return z if pack(z, b) == wire else None


def butterfly(x, pair):
    x = list(x)
    step = 1
    while step < len(x):
        for i in range(len(x)):
            if not i & step:
                x[i], x[i + step] = pair(x[i], x[i + step])
        step *= 2
    return x


def hadamard(x):
    return butterfly(x, lambda a, b: (a+b, a-b))


def triangular(x):
    return butterfly(x, lambda a, b: (a, a-b))


def encode(z, signs, bits):
    sums = butterfly([a*s for a, s in zip(z, signs, strict=True)], lambda a, b: (a+b, b))
    return [a % (1 << (bits-i.bit_count())) for i, a in enumerate(sums)]


def decode(wire, c, signs, bits):
    m = 1 << bits
    own = encode(c, signs, bits)
    diff = [(a-b) << i.bit_count() for i, (a, b) in enumerate(zip(wire, own, strict=True))]
    h = [(v + m//2) % m - m//2 for v in triangular(diff)]
    raw = hadamard(h)
    assert all(v % len(c) == 0 for v in raw)
    return [s*v//len(c) for s, v in zip(signs, raw)]


def checks():
    rng = Random(1216)
    for width in range(3, 8):
        p = 2**width - 1
        for b in range(1, width):
            for c in range(p):
                for y in range(-(2**(b-1)-1), 2**(b-1)):
                    z = (c+y) % p
                    assert nearest(c, z % (1 << b), b, p) == z
    b = 21
    for i in range(32):
        c = [rng.randrange(P) for _ in range(32)]
        y = [rng.randrange(-(1 << 20)+1, 1 << 20) for _ in c]
        y[i] = (-1)**i * 697866057
        z = [(a+b) % P for a, b in zip(c, y)]
        assert recover(c, pack(z, b), b) == z
    # Two high-digit errors can be misrepaired as one.
    c = [0] * 3
    z = [1 << b, 0, 1 << b]
    wrong = recover(c, pack(z, b), b)
    assert wrong == [0, 2 << b, 0]
    assert pack(wrong, b) == pack(z, b)
    assert sum(a*b for a,b in zip((1,2,4), wrong)) != sum(a*b for a,b in zip((1,2,4), z))
    # Random toy clear products and pads, perfect recovery when in range.
    n, bits = 1024, 29
    m = 1 << bits
    for _ in range(8):
        x = [rng.randint(-511, 511) for _ in range(32)]
        r = [rng.randrange(m) for _ in x]
        w = [[rng.randint(-127,127) for _ in x] for _ in range(n)]
        def mul(v):
            return [sum(a*b for a,b in zip(v,col)) for col in w]
        c, y = mul(r), mul(x)
        z = mul([(a+b) % m for a,b in zip(x,r)])
        signs = [rng.choice((-1,1)) for _ in y]
        h = hadamard([s*v for s,v in zip(signs,y)])
        assert max(map(abs,h)) < m//2
        wire = encode(z, signs, bits)
        assert decode(wire, c, signs, bits) == y
        wire[0] ^= 1
        assert decode(wire, c, signs, bits) != y
    # A collision exactly at the boundary.
    a = [m//(2*n)] * n
    assert encode(a, [1]*n, bits) == encode([-v for v in a], [1]*n, bits)
    print("Mersenne seams, sparse repairs, misrepair, masked products, bit flip and boundary checked")


def prices():
    assert all(n % 1024 == 0 for _, n in BONSAI)
    count = 9 * sum(n for _, n in BONSAI)
    inputs = 9 * sum(k for k, _ in BONSAI)
    print("rows", 9*len(BONSAI), "outputs", count, "inputs", inputs)
    print("u32", 4*inputs, 4*count)
    bounded = sum(9*n*(30 if k <= 6144 else 31) for k,n in BONSAI)//8
    assert all(511*127*k < (1<<29) for k,n in BONSAI if k <= 6144)
    print("bounded M31 down", bounded, "saved", 4*count-bounded)
    pad_bits = sum((-34*rows*(n//1024)) % 8 for k,n in BONSAI for rows in (5,1,1,1,1))
    print("per-message sparse packing extra bytes", pad_bits//8)
    for b in (16, 20, 22, 24, 26):
        sparse = (count*b + (count//1024)*34) // 8
        bits = b + 5
        assert sum(bits-i.bit_count() for i in range(1024)) == 1024*b
        rms = (1 << (b-1)) / sqrt(2*log(2*count*2**128))
        print(b, "M31 up/down", inputs*31//8, sparse,
              "Hadamard up/down", bits*inputs//8, b*count//8, "sufficient RMS", int(rms))
    print("31-bit scalar bound", (2*697866057+1).bit_length())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    checks()
    prices()
