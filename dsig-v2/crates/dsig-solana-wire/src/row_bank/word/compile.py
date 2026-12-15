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


def serialize():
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
    print(f"Live registers: {size}")
    return bytes(buf)


if __name__ == "__main__":
    compile_plan()
    data = serialize()
    print(f"{nreg} registers, {len(plan)} products, {len(data)} bytes")
    path = HERE / "jsp2.bin"
    if sys.argv[1:] == ["--write"]:
        path.write_bytes(data)
    else:
        assert path.read_bytes() == data, "stale JSP2 contraction"
