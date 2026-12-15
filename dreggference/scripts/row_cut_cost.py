"""Cost and arithmetic controls for the Ethereum settlement critique.

Run from the workshop root with python3 -B dreggference/scripts/row_cut_cost.py.
The MULFIELD control emulates the draft on the host. It never submits a
transaction. The emitted gas figure counts only hypothetical opcodes.
"""
from collections import Counter
from random import Random
import struct

from row_accumulate import Map
from row_word import mul
import row_program as ir

MASK = (1 << 64) - 1


def gf64(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a = ((a << 1) & MASK) ^ (27 if a >> 63 else 0)
    return result


def draft(a, b):
    # K[X]/(X² + YX + 1), Y = 2 in polynomial basis.
    a0, a1 = a & MASK, (a >> 64) & MASK
    b0, b1 = b & MASK, (b >> 64) & MASK
    p = gf64(a1, b1)
    lo = gf64(a0, b0) ^ p
    hi = gf64(a0, b1) ^ gf64(a1, b0) ^ gf64(2, p)
    return lo | (hi << 64)


def packed_product(a, b):
    # One scalar times two independent K coefficients. Split the degree
    # four operands into blocks of length 2, 2, 1. Reconstruct with
    # Karatsuba cross terms in the polynomial ring, then reduce.
    def pair(x, i):
        return (x >> (128*i)) & ((1 << 128) - 1)

    def block(x, y, short=False):
        value = draft(x & MASK, y)
        if not short:
            value ^= draft(x >> 64, y) << 64
        return value

    left = [pair(a, i) for i in range(3)]
    right = [pair(b, i) for i in range(3)]
    diag = [block(left[i], right[i], i == 2) for i in range(3)]
    result = diag[0] ^ (diag[1] << 256) ^ (diag[2] << 512)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        cross = block(left[i] ^ left[j], right[i] ^ right[j]) ^ diag[i] ^ diag[j]
        result ^= cross << (128*(i+j))
    for j in reversed(range(5, 9)):
        v = (result >> (64*j)) & MASK
        result ^= (v << (64*j)) ^ (v << (64*(j-5))) ^ (v << (64*(j-3)))
    return result


def check_products():
    assert draft(1 << 64, 1 << 64) == 1 ^ (2 << 64)
    assert draft(0x00000000000000000000000000000000_0123456789abcdef1122334455667788,
                 0xfedcba98765432108877665544332211) == 0x6bfe016ed9bc44d6f9b43e74ddd05cd0
    # All 102,400 binary basis pairs establish equality of the two
    # bilinear schedules on generators. Also exercise dense inputs.
    for i in range(320):
        for j in range(320):
            a, b = 1 << i, 1 << j
            assert packed_product(a,b) == mul(a,b)
    rng = Random(20261215)
    for _ in range(128):
        a, b = rng.getrandbits(320), rng.getrandbits(320)
        assert packed_product(a,b) == mul(a,b)
    print('Draft MULFIELD emulation: 102400 basis pairs and 128 dense products matched')


def cost():
    model = Map.payment()
    direct = model.slice(model.outputs)
    products = sum(k for _, k, _, _ in direct)
    print('Direct live products, XORs, draft opcodes, opcode-only gas:',
          products, len(direct)-products, 11*products, 110*products)
    degrees = [0]*6 + [1]*(len(model.inputs)-6)
    for op,a,b in model.ops:
        degrees.append(degrees[a]+degrees[b] if op else max(degrees[a], degrees[b]))
    for label,cut in [('word',model.maps[:5]), ('keccak',model.maps[5:18]),
                      ('pointer',model.maps[18:20]), ('layout',model.maps[20:]),
                      ('public',model.maps), ('entire bank before sends',model.outputs)]:
        m = Map(model.inputs, model.ops, cut, model.outputs, max(degrees[i] for i in cut))
        outputs = m.compile_pair()
        count = Counter(k for k, _, _ in ir.ops)
        try:
            pages = list(ir.pages(outputs))
            sizes = [len(p)+32+40*struct.unpack_from('>H',p)[0] for p in pages]
            footprint = (len(sizes), sum(sizes))
        except AssertionError:
            footprint = 'exceeds allocator'
        print(label, 'degree',m.degree, 'advice',40*(2*len(cut)+m.degree-1),
              'products',count[1], 'pages and bytes incl input',footprint)


if __name__ == '__main__':
    cost()
    check_products()
