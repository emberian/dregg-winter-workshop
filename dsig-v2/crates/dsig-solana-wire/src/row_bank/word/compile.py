"""Compile the JSP2 public WordAnd matrices into a fixed sparse contraction.

Run with --write to regenerate the binary or without it to check the file.
Each record is dst ^= (xor of lhs registers) * (xor of rhs registers).
Only the fixed program uses indices. No prover input can select registers.
"""

import gzip
import struct
import sys
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
ARTIFACT = ROOT / "dreggference/crates/dreggference-wire/artifacts/pool5_joinsplit_evm_d16_q.jsp.gz"


def decode():
    raw = gzip.decompress(ARTIFACT.read_bytes())
    assert raw[:4] == b"JSP2"
    # 42 five-state and 6 three-state ports, 25 LE32 words per state.
    b = raw[4 + (42 * 5 + 6 * 3) * 100:]
    assert struct.unpack_from("<4s7I", b) == (b"SLBC", 1, 6176, 44, 2195, 0, 0, 0)
    assert struct.unpack_from("<44I", b, 32) == tuple(range(44))
    at = 208
    constants, matrix = defaultdict(set), defaultdict(set)
    for row in range(2195):
        for side in range(3):
            c, n = struct.unpack_from("<QI", b, at)
            at += 12
            if c:
                constants[side, c].add(row)
            for _ in range(n):
                word, tag, amount = struct.unpack_from("<IBB", b, at)
                assert word < 6176
                at += 6
                matrix[side, tag, amount] ^= {(row, word)}
    assert at == len(b)
    return constants, matrix


plan = []
nreg = 456


def new():
    global nreg
    nreg += 1
    return nreg - 1


def mul(lhs, rhs, dst=None):
    dst = new() if dst is None else dst
    plan.append((dst, lhs if isinstance(lhs, int) else tuple(lhs),
                 rhs if isinstance(rhs, int) else tuple(rhs)))
    return dst


def shifts(ops):
    out = {}
    # Byte moves share the equality over the three low destination bits.
    low = new()
    for j in range(8):
        mul(424 + j, 432 + j, low)
    for op in sorted(ops):
        tag, n = op
        if tag == 3 and n == 63:
            out[op] = 72 + 63
            continue
        hi = new()
        if (tag, n) == (1, 1):
            for j in range(1, 64):
                mul(8 + j, 72 + j - 1, hi)
            out[op] = hi
            continue
        if (tag, n) == (2, 63):
            out[op] = mul(8, 72 + 63)
            continue
        assert tag in (0, 1, 2, 5) and n % 8 == 0
        for j in range(8):
            k = j + (-n if tag == 1 else n) // 8
            if tag == 5:
                k %= 8
            if 0 <= k < 8:
                mul(440 + j, 448 + k, hi)
        out[op] = mul(low, hi)
    return out


def compile_plan():
    constants, matrix = decode()
    ops = shifts({(tag, n) for side, tag, n in matrix})
    # Constant contributions share a bit sum and a high row weight.
    cside = [new() for _ in range(3)]
    for (side, c), rows in sorted(constants.items()):
        by_high = defaultdict(list)
        for i in sorted(rows):
            by_high[i >> 6].append(136 + (i & 63))
        scale = new()
        for h, lows in by_high.items():
            mul(200 + h, lows, scale)
        mul(scale, [8 + j for j in range(64) if c >> j & 1], cside[side])

    # Split both indices at bits 3 and 6. The 5376 odd-multiplicity
    # (side, shift, row, word) terms have just 1026 distinct pairs of
    # upper prefixes. The middle and high products admit further sharing.
    def pairs(x, y):
        return [mul(x + i, y + j) for i in range(8) for j in range(8)]

    low = pairs(392, 400)
    mid = pairs(408, 416)
    high, upper = {}, {}
    wside = [new() for _ in range(3)]
    for (side, tag, amount), entries in sorted(matrix.items()):
        grouped = defaultdict(list)
        for i, w in sorted(entries):
            h, m = (i >> 6, w >> 6), (i & 56) + (w >> 3 & 7)
            if h not in high:
                high[h] = mul(200 + h[0], 264 + h[1])
            if (h, m) not in upper:
                upper[h, m] = mul(high[h], mid[m])
            grouped[(i & 7) * 8 + (w & 7)].append(upper[h, m])
        # Combine low coordinates that select identical upper contributions.
        equal = defaultdict(list)
        for lo, group in grouped.items():
            equal[tuple(sorted(group))].append(low[lo])
        total = new()
        for group, lows in equal.items():
            mul(group, lows, total)
        mul(total, ops[tag, amount], wside[side])

    for dst, (a, b, c) in enumerate([cside, wside], 1):
        tmp = mul(c, 6)
        tmp2 = mul([b, tmp], 6)
        mul([a, tmp2], 7, dst)
    assert len(upper) == 1026
    assert nreg < 3000


def serialize(limit=784):
    # Allocate the physical register file offline. A dead argument can be
    # overwritten by the result of that product. The first write to a
    # register always assigns it, later writes XOR into the same slot.
    def args(x):
        return [x] if isinstance(x, int) else x

    last = {}
    for pc, (dst, x, y) in enumerate(plan):
        for i in [dst, *args(x), *args(y)]:
            last[i] = pc
    regs = {i: i for i in range(456)}
    free = []
    size = len(regs)
    buf = bytearray()
    for pc, (dst, x, y) in enumerate(plan):
        payload = bytearray()
        for arg in (x, y):
            indices = args(arg)
            assert indices
            for j, i in enumerate(indices):
                payload.extend(struct.pack("<H", regs[i] | (0x8000 if j + 1 == len(indices) else 0)))
        for i in sorted(set(args(x)) | set(args(y))):
            if last[i] == pc and i >= 8 and i != dst:
                free.append(regs.pop(i))
        first = dst not in regs or dst in (1, 2)
        if dst not in regs:
            if not free:
                free.append(size)
                size += 1
            regs[dst] = free.pop()
        buf.extend(struct.pack("<H", regs[dst] | (0x8000 if first else 0)))
        buf.extend(payload)
    assert size <= limit
    print(f"Live registers: {size}")
    return bytes(buf)


def rank_pairs(edges):
    """Sparse F2 matrix as a sum of outer products, one per pivot.

    Subtracting the outer product of a pivot column and row clears both
    simultaneously. A small rectangle usually creates less fill.
    """
    rows, cols = defaultdict(set), defaultdict(set)
    for i, j in edges:
        rows[i].add(j)
        cols[j].add(i)
    while rows:
        x, y = min(((x, y) for x in rows for y in rows[x]),
                   key=lambda p: (len(rows[p[0]]) * len(cols[p[1]]), p))
        a, b = rows[x], cols[y]
        yield tuple(sorted(b)), tuple(sorted(a))
        for i in b:
            rows[i] = rows[i] ^ a
            if not rows[i]:
                del rows[i]
        for j in a:
            cols[j] = cols[j] ^ b
            if not cols[j]:
                del cols[j]


def dot(edges):
    dst = new()
    for lhs, rhs in rank_pairs(edges):
        mul(lhs, rhs, dst)
    return dst


def sbf_shifts(ops):
    # Shift by one bit either stays inside a byte, or crosses one
    # byte boundary. Only the 3-bit selectors for each half are needed.
    # Three equality factors instead of dotting all eight selectors.
    # XORing the half-table with bit i set recovers coordinate i.
    def equal(x, y):
        factors = [[7] + [base + j for base in (x, y) for j in range(8) if j & mask]
                   for mask in (1, 2, 4)]
        return mul(mul(*factors[:2]), factors[2])

    low = equal(424, 432)
    carry = dot([(440 + j, 448 + j - 1) for j in range(1, 8)])
    same = equal(440, 448)
    inc = dot([(424 + j, 432 + j - 1) for j in range(1, 8)])
    shifted = mul(inc, same)
    mul(mul(424, 439), carry, shifted)
    last = mul(439, 455)
    top = mul(8, last)
    out = {(3, 63): last, (2, 63): top, (1, 1): shifted,
           (1, 8): mul(low, carry), (0, 0): mul(low, same)}
    for tag, n in sorted(ops - out.keys()):
        if tag == 5 and (2, n) in out and (1, 64 - n) in out:
            out[tag, n] = (out[2, n], out[1, 64 - n])
            continue
        assert tag in (1, 2, 5) and n % 8 == 0
        hi = new()
        for j in range(8):
            k = j + (-n if tag == 1 else n) // 8
            if tag == 5:
                k %= 8
            if 0 <= k < 8:
                mul(440 + j, 448 + k, hi)
        out[tag, n] = mul(low, hi)
    return out


def reduce_axis(terms):
    """For fixed x factor the active pairs (y, destination).
    Group the resulting y sums before the next pass, exchanging the axes.
    """
    grouped = defaultdict(list)
    for (x, y), active in terms.items():
        grouped[x].extend((y, dst) for dst in active)
    out = {}
    for x, edges in sorted(grouped.items()):
        for ys, active in rank_pairs(edges):
            mask = set()
            for y in ys:
                mask.symmetric_difference_update(y)
            key = tuple(sorted(mask)), x
            assert mask and key not in out
            out[key] = active
    return out


def compile_sbf():
    constants, matrix = decode()
    ops = sbf_shifts({(tag, n) for side, tag, n in matrix})
    cside = [new() for _ in range(3)]
    for (side, value), rows in sorted(constants.items()):
        v = dot([(200 + (i >> 6), 136 + (i & 63)) for i in rows])
        mul(v, [8 + j for j in range(64) if value >> j & 1], cside[side])

    # For each high row/word pair H, factor its incidence matrix over
    # middle pairs M and destinations (op, low pair). A second pass
    # combines H's that now use identical sums of M's. Finally, each
    # operation needs just the rank of the residual low-by-product map.
    # The paired selectors are themselves six-bit equality tables.
    low = range(72, 136)
    mid = range(328, 392)
    terms = defaultdict(list)
    for item, entries in sorted(matrix.items()):
        for i, w in sorted(entries):
            assert w < 4096  # the 13th word coordinate always selects zero
            h = (i >> 6, w >> 6)
            m = mid[(i & 56) + (w >> 3 & 7)]
            terms[(h,), (m,)].append((item, low[(i & 7) * 8 + (w & 7)]))

    terms = reduce_axis(reduce_axis(terms))
    high = {}
    tail = defaultdict(list)
    for (hs, ms), keys in sorted(terms.items()):
        for i, w in hs:
            if (i, w) not in high:
                high[i, w] = mul(200 + i, 264 + w)
        v = mul([high[h] for h in hs], ms)
        for item, l in keys:
            tail[item].append((l, v))

    wside = [new() for _ in range(3)]
    for (side, tag, n), edges in sorted(tail.items()):
        mul(dot(edges), ops[tag, n], wside[side])

    for dst, (a, b, c) in enumerate([cside, wside], 1):
        bc = mul(c, 6)
        abc = mul([b, bc], 6)
        mul([a, abc], 7, dst)


if __name__ == "__main__":
    for compiler, filename, limit in [(compile_plan, "jsp2.bin", 784),
                                       (compile_sbf, "jsp2_sbf.bin", 991)]:
        plan.clear()
        nreg = 456
        compiler()
        data = serialize(limit)
        print(f"{filename}: {nreg} registers, {len(plan)} products, {len(data)} bytes")
        path = HERE / filename
        if sys.argv[1:] == ["--write"]:
            path.write_bytes(data)
        else:
            assert path.read_bytes() == data, f"stale JSP2 contraction: {filename}"
