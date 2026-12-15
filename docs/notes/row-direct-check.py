"""Independent wire-basis row contraction on exported browser fixtures.

Usage: python3 -B docs/notes/row-direct-check.py /tmp/dww-row-{transfer,withdraw,standard}
Uses Foundry cast for Keccak only. No prover build or EVM gas estimate.
"""
from functools import reduce
from operator import xor
from pathlib import Path
import subprocess
import sys

MASK = (1 << 64) - 1
LANES = sum(1 << (64*i) for i in range(5))


def mul_x(a):
    return ((a & (LANES * (MASK >> 1))) << 1) ^ (((a >> 63) & LANES) * 0x1b)


def mul_y(a):
    carry = a >> 256
    return ((a << 64) & ((1 << 320) - 1)) ^ carry ^ (carry << 128)


def mul(a, b):
    # Carryless schoolbook using X and Y from the wire polynomials.
    out = 0
    while b:
        limb, x = b & MASK, a
        while limb:
            if limb & 1:
                out ^= x
            x = mul_x(x)
            limb >>= 1
        b >>= 64
        a = mul_y(a)
    return out


def dot(a, b):
    return reduce(xor, (mul(x, y) for x, y in zip(a, b, strict=True)), 0)


def eq(point):
    row = [1]
    for r in point:
        hi = [mul(x, r) for x in row]
        row = [x ^ y for x, y in zip(row, hi)] + hi
    return row


def pair(frame):
    def hash_one(tag):
        wire = bytes([tag]) + frame[1:]
        h = subprocess.check_output(['cast', 'keccak'], input='0x'+wire.hex(), text=True)
        return bytes.fromhex(h.strip()[2:])
    return hash_one(4) + hash_one(5)


def read(b):
    return int.from_bytes(b, 'little')


def elements(b):
    assert len(b) % 40 == 0
    return [read(b[i:i+40]) for i in range(0, len(b), 40)]


def basis(alpha, rows, weights):
    # Direct definition T(e_k), independent of the carry recurrence.
    powers = [1]
    for _ in range(319):
        powers.append(mul(powers[-1], alpha))
    lut = []
    for i in range(0, 320, 8):
        block = [0]
        for p in powers[i:i+8]:
            block += [v ^ p for v in block]
        lut.append(block)

    def phi(a):
        return reduce(xor, (t[v] for t,v in zip(lut, a.to_bytes(40,'little'))))

    out = [0]*320
    for i, w in enumerate(weights):
        seed = rows[i ^ ((i & 3) << 3)]
        for l in range(5):
            x = seed
            for b in range(64):
                out[64*l+b] ^= mul(w, phi(x))
                x = mul_x(x)
            seed = mul_y(seed)
    return out


def balanced(n, max_width):
    # Exact optimum among partitions into these contiguous chunks, for
    # one scatter per column followed by this binary reduction schedule.
    best = [(0, [])]
    for bits in range(1, 321):
        best.append(min((best[bits-k][0] + n + 2*((1<<k)-k-1), best[bits-k][1] + [k])
                        for k in range(1, min(bits, max_width)+1)))
    return best[-1]


def transpose(cols, values, widths):
    # One scatter per column per chunk. At each level the upper half
    # contributes to the current bit, then folds into the lower half.
    out = [0]*320
    work = 0
    k = 0
    for width in widths:
        size = 1 << width
        bins = [0]*size
        for c, y in zip(cols, values, strict=True):
            bins[(c >> k) & (size-1)] ^= y
            work += 1
        while size > 1:
            size //= 2
            out[k + size.bit_length()-1] = reduce(xor, bins[size:2*size])
            work += size-1
            # Bucket zero has no remaining set bits.
            for j in range(1, size):
                bins[j] ^= bins[size+j]
                work += 1
        k += width
    assert k == 320
    return out, work


def check(root):
    def load(name):
        return (root / ('row-'+name+'.bin')).read_bytes()
    pending, fs = load('bind'), load('fs')
    assert len(pending) == 142312 and len(fs) == 480
    first = pair(pending)
    second = pair(pending[:2] + bytes([8]) + pending[3:8] + first)
    assert second == fs[8:72]
    eta, alpha = elements(first + second[:16])
    sigma, *rest = elements(load('scalar'))
    challenges, h = rest[:5], rest[5:]
    frame = fs[:72]
    for i, r in enumerate(challenges):
        msg = fs[72+i*80:152+i*80]
        state = pair(frame + msg)
        assert read(state[:40]) == r
        frame = frame[:2] + bytes([5]) + frame[3:8] + state
        a,b = elements(msg)
        sigma = a ^ mul(r, sigma ^ b ^ mul(r,b))
    weights = eq(challenges)
    assert weights == elements(load('weights'))
    y = elements(load('y'))
    assert len(y) == 456 and sigma == dot(y, h[:72]+h[128:])
    expanded = y[:72]+[0]*56+y[72:]
    z = elements(pending[144:944])[6:]
    cols = eq(z[:9])
    active = [cols[(j >> 1) | ((j & 1) << 8)] for j in range(512) if not 72 <= j < 128]
    counts = []
    for width in range(4, 9):
        cost, widths = balanced(len(y),width)
        sums, work = transpose(active,y,widths)
        assert cost == work
        if width == 4:
            expected = [reduce(xor,(v for c,v in zip(active,y) if (c >> i) & 1),0)
                        for i in range(320)]
        assert sums == expected
        counts.append((work, width))
    main = dot(sums, basis(alpha, eq(z[9:]), weights))

    # Independent bank check: interpret every transmitted term literally.
    # No assumptions about address order, slot runs or page boundaries.
    bank = 0
    for pos in range(1032, len(pending)-2560, 48):
        address, w = read(pending[pos:pos+8]), read(pending[pos+8:pos+48])
        row, col = divmod(address,512)
        row ^= (row & 3) << 3
        col = ((col & 255) << 1) | (col >> 8)
        bank ^= mul(mul(w, weights[row]), expanded[col])
    assert sigma == main ^ mul(eta, bank)
    print(root.name, 'selected', sum(c.bit_count() for c in active),
          'bucket (XORs,max-width)', sorted(counts),
          'optimum', {k:widths.count(k) for k in sorted(set(widths))}, 'scalar OK')


if __name__ == '__main__':
    if len(sys.argv) < 2:
        raise SystemExit(__doc__)
    for directory in sys.argv[1:]:
        check(Path(directory))
