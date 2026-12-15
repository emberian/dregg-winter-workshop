"""Exact JSP2 WordAnd re-association in the shared arithmetic IR.

The public matrix is decoded from the same JSP2 circuit as the SBF plan.
Splitting the row at bit 7 and the word at bit 6 reduces the number of
occupied upper pairs. Each middle selector then has four row and three
word bits. Reuse repeated XORs across the resulting rank factors.
No relay inputs or transcript changes are needed.
"""

from collections import Counter, defaultdict
from itertools import combinations
from functools import lru_cache
from pathlib import Path
import runpy
import sys
from unittest.mock import patch

import row_program as ir


@lru_cache(maxsize=1)
def descriptor():
    plan = runpy.run_path(str(ir.PLAN.with_name("compile.py")))
    return (plan, *plan["decode"]())


def table(xs, seed):
    # All circuit words below 4096 share the leading zero selector.
    out = [seed]
    for x in xs:
        hi = [v * x for v in out]
        out = [v ^ w for v, w in zip(out, hi)] + hi
    return out


def wiring(r, s):
    # Contract only 44 nonzero entries of the multilinear extension.
    x = ir.wire
    gate = ir.match(ir.tau[:6], r[:6]) * ir.prefix(ir.tau[6:], r[6:], 2195)
    wire = (
        ir.match(x[:6], s[:6])
        * ir.prefix(x[6:], s[6:12], 44)
        * ir.prod(ir.one ^ t for t in s[12:])
    )
    v = ir.public
    for t in x[6:]:
        if len(v) % 2:
            v = v + [ir.zero]
        v = [a ^ t * (a ^ b) for a, b in zip(v[::2], v[1::2])]
    return gate, wire, v[0]


def const_map(const, r, row, high, width, gamma):
    ranks = descriptor()[0]["rank_pairs"]
    low = ir.eq(row[:width])
    bit = ir.eq(r)
    out = [ir.zero] * 3
    for (i, c), active in sorted(const.items()):
        edges = [(v >> width, v % len(low)) for v in active]
        z = ir.total(
            ir.total(high[a] for a in A) * ir.total(low[b] for b in B)
            for A, B in ranks(edges)
        )
        bits = (
            ir.one
            if c == 2**64 - 1
            else ir.total(t for j, t in enumerate(bit) if c >> j & 1)
        )
        out[i] ^= z * bits
    return out[0] ^ gamma * (out[1] ^ gamma * out[2])


def shifts(matrix, r, s):
    lo = ir.match(r[:3], s[:3])
    a, b = ir.eq(r[3:]), ir.eq(s[3:])
    last = ir.prod(s)
    values = {
        (0, 0): ir.match(r, s),
        (1, 1): ir.decrement(r, s)[0],
        (3, 63): last,
        (2, 63): ir.prod(ir.one ^ x for x in r) * last,
    }
    for tag, n in sorted({(tag, n) for _, tag, n in matrix.keys()} - values.keys()):
        if tag == 5 and (2, n) in values and (1, 64 - n) in values:
            values[tag, n] = values[2, n] ^ values[1, 64 - n]
        else:
            assert tag in (1, 2, 5) and n % 8 == 0
            pairs = [(x, x + (-n if tag == 1 else n) // 8) for x in range(8)]
            values[tag, n] = lo * ir.total(
                a[x] * b[y % 8] for x, y in pairs if tag == 5 or 0 <= y < 8
            )
    return values


def linear_forms(values, requests):
    # rank_pairs produces sets of distinct indices. Lift the most
    # frequent XOR into one shared value and repeat. First occurrence
    # breaks ties to keep the generated program hash reproducible.
    forms = [set(xs) for xs in requests]
    vals = list(values)
    while True:
        counts = Counter(pair for f in forms for pair in combinations(sorted(f), 2))
        if not counts:
            break
        (a, b), n = counts.most_common(1)[0]
        if n < 2:
            break
        for f in forms:
            if a in f and b in f:
                f.remove(a)
                f.remove(b)
                f.add(len(vals))
        vals.append(vals[a] ^ vals[b])
    return [ir.total(vals[i] for i in sorted(f)) for f in forms]


@lru_cache(maxsize=1)
def factor():
    plan, _, matrix = descriptor()
    terms = defaultdict(list)
    for key, entries in sorted(matrix.items()):
        for i, w in sorted(entries):
            assert w < 4096
            h = (i >> 7, w >> 6)
            m = (i & 120) + ((w >> 3) & 7)
            lo_index = (i & 7) * 8 + (w & 7)
            terms[(h,), (m,)].append((key, lo_index))
    terms = plan["reduce_axis"](plan["reduce_axis"](terms))
    factors = defaultdict(list)
    pairs = sorted(terms)
    for j, pair in enumerate(pairs):
        for key, lo_index in terms[pair]:
            factors[key].append((lo_index, j))
    ranked = [
        (key, ls, us)
        for key, edges in sorted(factors.items())
        for ls, us in plan["rank_pairs"](edges)
    ]
    return pairs, ranked


def word():
    _, const, matrix = descriptor()
    r, s = ir.ch[12:30], ir.ch[31:50]
    gamma = ir.ch[30]
    gate, weight, target = wiring(r, ir.ch[59:78])
    row, addr = r[6:], s[6:]
    high_r = ir.eq(row[7:])
    constant = const_map(const, r[:6], row, high_r, 7, gamma)
    high_s = table(addr[6:12], ir.one ^ addr[12])
    low = ir.eq(addr[:3] + row[:3])
    mid = ir.eq(addr[3:6] + row[3:7])
    shifts_map = shifts(matrix, r[:6], s[:6])
    pairs, ranked = factor()
    upper = [
        ir.total(high_r[i] * high_s[j] for i, j in hs) * ir.total(mid[k] for k in ms)
        for hs, ms in pairs
    ]
    out = [ir.zero] * 3
    ss = linear_forms(low, [ls for _, ls, _ in ranked])
    tt = linear_forms(upper, [us for _, _, us in ranked])
    z = defaultdict(lambda: ir.zero)
    for (key, _, _), x, y in zip(ranked, ss, tt):
        z[key] ^= x * y
    for (i, tag, n), v in z.items():
        out[i] ^= v * shifts_map[tag, n]
    inner = out[0] ^ gamma * (out[1] ^ gamma * out[2])
    return gate, constant, inner, weight, target


def check_support():
    # Run the same shared XOR synthesis on bitsets. Expand every retained
    # rectangle back to its original (row,word) coordinates in F2.
    _, _, matrix = descriptor()
    pairs, ranked = factor()
    left = linear_forms([1 << i for i in range(64)], [ls for _, ls, _ in ranked])
    right = linear_forms(
        [1 << i for i in range(len(pairs))], [us for _, _, us in ranked]
    )

    def bits(mask):
        while mask:
            bit = mask.bit_length() - 1
            yield bit
            mask ^= 1 << bit

    expanded = defaultdict(set)
    for (key, _, _), a, b in zip(ranked, left, right, strict=True):
        for u in bits(b):
            hs, ms = pairs[u]
            for i, w in hs:
                for m in ms:
                    for lo_index in bits(a):
                        expanded[key] ^= {
                            (
                                (i << 7) | (m & 120) | (lo_index >> 3),
                                (w << 6) | ((m & 7) << 3) | (lo_index & 7),
                            )
                        }
    assert expanded == matrix
    print("matrix entries", sum(map(len, matrix.values())))


def check_shifts():
    # All 4096 Boolean input pairs in parallel. The operations are
    # multilinear on these 12 variables.
    class Mask(int):
        def __mul__(self, b):
            return Mask(self & b)

        def __xor__(self, b):
            return Mask(int(self) ^ int(b))

    _, _, matrix = descriptor()
    axes = [Mask(sum(((j >> i) & 1) << j for j in range(4096))) for i in range(12)]
    with (
        patch.object(ir, "one", Mask((1 << 4096) - 1)),
        patch.object(ir, "zero", Mask(0)),
    ):
        data = shifts(matrix, axes[:6], axes[6:])
    for (op, n), got in data.items():
        want = 0
        for i in range(64):
            j = {0: i, 1: i - n, 2: i + n, 3: 63, 5: (i + n) % 64}[op]
            if 0 <= j < 64:
                want ^= 1 << (64 * j + i)
        assert got == want, (op, n)
    print("shift selectors", len(data) * 4096)


def main():
    from row_accumulate import Map

    with patch.object(ir, "word", word):
        model = Map.payment()
    check_support()
    check_shifts()
    code = model.slice(model.maps[:5])
    print("word products", sum(op for _, op, _, _ in code), "ops", len(code))
    for fixture in sys.argv[1:]:
        ir.check(Path(fixture), model.outputs)


if __name__ == "__main__":
    main()
