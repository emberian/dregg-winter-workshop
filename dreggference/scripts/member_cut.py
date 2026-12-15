"""Exact JSP2 path-row elimination and structured public maps, local controls.

No new proof system, verification key or deployment authority.
The default is a quick map check. For native witness parity run with
--require-witness --wire-rlib PATH. Add --coverage PATH for JSON results.
"""

import argparse
import gzip
import json
import runpy
import struct
from collections import defaultdict
from functools import reduce
from itertools import product
from operator import xor
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from unittest.mock import patch

import row_program as ir
from row_accumulate import Map
from row_binary import allocate, compile_pages, local_osaka, measure
from row_word import mul

PLAN = runpy.run_path(str(ir.PLAN.with_name("compile.py")))
ARTIFACT = PLAN["ARTIFACT"]
MASK = (1 << 64) - 1
DOMAIN = int.from_bytes(b"DRGQN5K", "little")
PATH = (150, 1120)
INDEX = (71, 423)
EMPTY = (0, ())
ZERO = (EMPTY,) * 3
PORT_ORDER = [*range(2, 18), *range(20, 36), 0, 1, 18, 19, *range(36, 48)]
IDENTITY = (0, 0)


def rate(k):
    return 27 if k == 16 else (k // 4) * 32 + 28 + k % 4


def port(p):
    return 128 * (p ^ 48)


def word_id(p, s, j):
    # The six 12-round TurboSHAKE calls occupy segments 2 and 3.
    if s == 0:
        if j < 17:
            return port(p) + rate(j)
        if 32 <= p < 42 and p & 1:
            return port(p - 1) + 96 + j
        return None  # implicit zero capacity
    return port(p) + 32 * (s - 1 + 2 * (p >= 42)) + j


def read():
    raw = gzip.decompress(ARTIFACT.read_bytes())
    assert raw[:4] == b"JSP2"
    cursor = 4
    ports = []
    for p in range(48):
        blocks = []
        for _ in range(5 if p < 42 else 3):
            blocks.append(struct.unpack_from("<25I", raw, cursor))
            cursor += 100
        ports.append(blocks)
    assert struct.unpack_from("<4s7I", raw, cursor) == (
        b"SLBC",
        1,
        6176,
        44,
        2195,
        0,
        0,
        0,
    )
    assert struct.unpack_from("<44I", raw, cursor + 32) == tuple(range(44))
    cursor += 208
    rows = []
    for _ in range(2195):
        sides = []
        for _ in range(3):
            k, n = struct.unpack_from("<QI", raw, cursor)
            cursor += 12
            terms = []
            for _ in range(n):
                t = struct.unpack_from("<IBB", raw, cursor)
                cursor += 6
                if t in terms:
                    terms.remove(t)
                else:
                    terms.append(t)
            sides.append((k, tuple(terms)))
        rows.append(tuple(sides))
    assert cursor == len(raw)
    return ports, rows


def transformed(ports, rows):
    remap = {}
    for p, old in enumerate(PORT_ORDER):
        for s, block in enumerate(ports[old]):
            for j, w in enumerate(block):
                dest = word_id(p, s, j)
                if dest is None:
                    assert w == 859
                else:
                    assert remap.setdefault(w, dest) == dest
    # Keep the public statement in the first 44 slots. Align selector
    # words on a 128-word boundary and the two absolute indices as a pair.
    remap.update({i: i for i in range(44)})
    remap.update({i: 1152 + k for k, i in enumerate(INDEX)})
    for p in range(32):
        start = 80 + 352 * (p // 16) + 20 * (p % 16)
        for j in range(4):
            remap[start + j] = 1024 + 4 * p + j
        for j in range(16):
            remap[start + 4 + j] = None
    other = 64
    for i in range(859):
        if i not in remap:
            remap[i] = other
            other += 1
    assert other <= 1024 and len(remap) == 6175
    live = [v for v in remap.values() if v is not None]
    assert len(set(live)) == len(live) and max(live) < 8192

    def rewrite(row):
        new = []
        for constant, terms in row:
            buf = []
            for w, op, arg in terms:
                if w == 859:
                    continue
                z = remap[w]
                if z is None:
                    assert (op, arg) == IDENTITY
                    p, j = removed[w]
                    buf.extend(
                        [(port(p) + rate(j), 2, 56), (port(p) + rate(j + 1), 1, 8)]
                    )
                else:
                    buf.append((z, op, arg))
            new.append((constant, tuple(buf)))
        return tuple(new)

    removed = {}
    skip = set()
    out = [ZERO] * 1024
    for p in range(32):
        k = PATH[p // 16] + 51 * (p % 16)
        start = 80 + 352 * (p // 16) + 20 * (p % 16)
        skip.update(range(k, k + 51))
        # Check every eliminated byte-packing row against the actual book.
        for j in range(17):
            terms = [(ports[PORT_ORDER[p]][0][j], 0, 0)]
            if j > 0:
                terms.append((start + 3 + j, 2, 8))
            if j < 16:
                terms.append((start + 4 + j, 1, 56))
                removed[start + 4 + j] = (p, j)
            c = DOMAIN if j == 0 else 0x81 << 56 if j == 16 else 0
            assert rows[k + 26 + j] == (EMPTY, EMPTY, (c, tuple(terms)))
        assert all(
            row[:2] == (EMPTY, EMPTY) and row[2] == (0, ((859, 0, 0),))
            for row in rows[k + 43 : k + 51]
        )
        body = [rewrite(r) for r in rows[k : k + 26]]
        body.append((EMPTY, EMPTY, (DOMAIN << 8, ((port(p) + rate(0), 1, 8),))))
        body.append((EMPTY, EMPTY, (0x81, ((port(p) + rate(16), 2, 56),))))
        out[p * 32 : p * 32 + 28] = body
    for i, r in enumerate(rows):
        if i in skip:
            continue
        assert not any(w in removed for _, terms in r for w, *_ in terms)
        new = rewrite(r)
        if new != ZERO:
            out.append(new)
    assert len(out) < 2048
    return out, remap


def pointer():
    pnt = ir.ch[222:241]
    lane, row, addr = pnt[6:11], pnt[11:13], pnt[13:]
    high = addr[:4] + [ir.one ^ a for a in addr[4:]]
    blocks = ir.eq(row)
    beta = ir.ch[221]
    acc = ir.zero
    for is_input in (True, False):
        z = ir.ch[210:221] + ir.ch[190:196] if is_input else ir.top[:17]
        q, p = z[6:11], z[11:]
        prefix10 = ir.prefix(p[:5], high[:5], 10)
        prefix16 = ir.prefix(p[:5], high[:5], 16)
        common = (ir.one ^ high[5]) * ir.match(p[:5], high[:5])
        full = common ^ p[5] * prefix10
        mixed = common ^ p[5] * prefix16
        short = p[5] * high[5] * (prefix10 ^ prefix16)
        active = ir.prefix(q, lane, 25)
        if is_input:
            first = (ir.one ^ q[4]) * ir.match(q[:2], lane[:2]) * ir.match(q[2:4], row)
            last = (
                ir.prod(ir.one ^ x for x in q[:4])
                * q[4]
                * blocks[0]
                * lane[0]
                * lane[1]
            )
            rate_sum = lane[3] * lane[4] * (first * lane[2] ^ last * (ir.one ^ lane[2]))
            previous = (
                p[5]
                * high[5]
                * p[0]
                * (ir.one ^ high[0])
                * ir.prefix(p[1:5], high[1:5], 5)
            )
            capacity = (active ^ ir.prefix(q, lane, 17)) * blocks[3] * previous
            terms = [
                full * rate_sum ^ capacity,
                full * blocks[0] * active,
                (mixed ^ short) * blocks[1] * active ^ short * rate_sum,
                mixed * blocks[2] * active,
            ]
        else:
            terms = [
                (full if j < 2 else mixed) * active * block
                for j, block in enumerate(blocks)
            ]
        bit = ir.match(z[:6], pnt[:6])
        for term in terms:
            acc = acc * beta ^ bit * term
    return acc, ir.zero


def select(x, i):
    return ir.prod(t if (i >> k) & 1 else ir.one ^ t for k, t in enumerate(x))


def shifts(rows, r, s):
    """Shift matrices evaluated over the source/destination-bit axes."""
    low = ir.match(r[:3], s[:3])
    a, b = ir.eq(r[3:]), ir.eq(s[3:])
    table = {}
    for op, n in sorted({(op, n) for row in rows for _, l in row for _, op, n in l}):
        if op == 0:
            v = ir.match(r, s)
        elif (op, n) == (3, 63):
            v = select(s, 63)
        elif (op, n) == (2, 63):
            v = select(s, 63) * select(r, 0)
        elif (op, n) == (1, 1):
            v = ir.total(
                select(r[: i + 1], 1 << i)
                * select(s[: i + 1], (1 << i) - 1)
                * ir.match(r[i + 1 :], s[i + 1 :])
                for i in range(6)
            )
        else:
            assert op in (1, 2, 5) and n % 8 == 0
            pairs = [(x, x + (-n if op == 1 else n) // 8) for x in range(8)]
            v = low * ir.total(
                a[x] * b[y % 8] for x, y in pairs if op == 5 or 0 <= y < 8
            )
        table[op, n] = v
    return table


def rank_factor(entries, x, y):
    """Evaluate an irregular residual row-word map as rank-one pairs."""
    # Matrix axes are the low and high part of each address pair. Keep
    # sparse supports and share products via the actual DAG compiler.
    reduce_axis = PLAN["reduce_axis"]
    rank_pairs = PLAN["rank_pairs"]
    tot = ir.total
    l, m = 3, 6
    rhi = ir.eq(x[m:])
    whi = ir.eq(y[m:])
    lo = ir.eq(y[:l] + x[:l])
    mid = ir.eq(y[l:m] + x[l:m])
    terms = defaultdict(list)
    for key, edges in entries.items():
        for i, w in sorted(edges):
            h = (i >> m, w >> m)
            mm = (i & 56) + (w >> 3 & 7)
            terms[(h,), (mm,)].append((key, (i & 7) * 8 + (w & 7)))
    factors = defaultdict(list)
    upper = []
    for (h, mm), pairs in reduce_axis(reduce_axis(terms)).items():
        v = tot(rhi[a] * whi[b] for a, b in h) * tot(mid[k] for k in mm)
        for item, k in pairs:
            factors[item].append((k, len(upper)))
        upper.append(v)
    return {
        key: tot(
            tot(lo[i] for i in a) * tot(upper[j] for j in b)
            for a, b in rank_pairs(edges)
        )
        for key, edges in factors.items()
    }


def matrix(rows, r0, s0, gamma):
    r, x = r0[:6], r0[6:]
    s, y = s0[:6], s0[6:]
    op = shifts(rows, r, s)
    u, p = x[:5], x[5:10]
    active = select(x[10:], 0)
    # Input index controls the two selector bits at rows 8,9 of a step.
    # Position t is compared against bit 2*t+j of the index and masks.
    const = [ir.zero] * 3
    const[0] = (
        active
        * ir.match(p[:4], r[1:5])
        * (ir.one ^ r[5])
        * (select(u, 8) * (ir.one ^ r[0]) ^ select(u, 9) * r[0])
    )
    bit = ir.eq(r)
    value = lambda k: ir.total(v for i, v in enumerate(bit) if k >> i & 1)
    const[2] = active * (
        select(u, 4) ^ select(u, 26) * value(DOMAIN << 8) ^ select(u, 27) * value(0x81)
    )
    # Separate the four address kinds of each repeated path step. Its
    # input, output and previous digest indices use different axes.
    a = y[7:11] + [ir.one ^ y[11], ir.one ^ y[12]]
    same = ir.match(p, a[:5]) * (ir.one ^ a[5])
    prev0 = (
        select(p[:4], 0)
        * select([a[0], a[2], a[3], a[4], a[5]], 17)
        * ir.match([p[4]], [a[1]])
    )
    prev = (
        prev0
        ^ (ir.one ^ a[5]) * ir.match(p[4:], a[4:5]) * ir.decrement(p[:4], a[:4])[0]
    )
    mask_high = select(y[7:], 8) * ir.match(p, y[2:7])
    index_high = select(y[1:], 576) * ir.match(p[4:], y[:1])

    def pattern(w):
        if 1024 <= w < 1028:
            return mask_high * select(y[:2], w - 1024)
        if w == 1152:
            return index_high
        if port(0) <= w < port(0) + 128:
            return same * select(y[:7], w - port(0))
        assert port(33) + 96 <= w < port(33) + 100, w
        return prev * select(y[:7], w - port(33))

    common = defaultdict(list)
    for i, row in enumerate(rows[:28]):
        for side, (_, terms) in enumerate(row):
            for w, tag, n in terms:
                common[side, tag, n].append(select(u, i) * pattern(w))
    irregular = defaultdict(set)
    constants = defaultdict(list)
    for i, row in enumerate(rows[1024:]):
        for side, (c, terms) in enumerate(row):
            if c:
                constants[side, c].append(i)
            for w, tag, n in terms:
                irregular[side, tag, n].add((i, w))
    rest = rank_factor(irregular, x[:9], y)
    domain = select(x[9:], 2)
    # x[9]=0, x[10]=1, x[11]=0 when using the original 12-bit schedule.
    lower, upper = ir.eq(x[:5]), ir.eq(x[5:9])
    for (side, c), indices in constants.items():
        groups = defaultdict(list)
        for i in indices:
            groups[i >> 5].append(lower[i & 31])
        const[side] ^= (
            domain
            * value(c)
            * ir.total(upper[k] * ir.total(t) for k, t in groups.items())
        )
    weight = [ir.zero] * 3
    for k in sorted(set(common) | set(rest)):
        weight[k[0]] ^= op[k[1:]] * (
            active * ir.total(common[k]) ^ domain * rest.get(k, ir.zero)
        )

    def finish(v):
        return v[0] ^ gamma * (v[1] ^ gamma * v[2])

    return finish(const), finish(weight)


def variant(rows):
    def word():
        r, rho = ir.ch[12:30], ir.ch[31:50]
        gate = ir.match(ir.tau[:6], r[:6]) * ir.prefix(ir.tau[6:], r[6:], len(rows))
        c, w = matrix(rows, r, rho, ir.ch[30])
        z = ir.ch[59:78]
        wiring = (
            ir.match(ir.wire[:6], z[:6])
            * ir.prefix(ir.wire[6:], z[6:12], 44)
            * ir.prod(ir.one ^ x for x in z[12:])
        )
        target = ir.total(v * w for v, w in zip(ir.public, ir.eq(ir.wire[6:])))
        return gate, c, w, wiring, target

    with patch.object(ir, "pointer", pointer), patch.object(ir, "word", word):
        return Map.payment()


def plus(xs):
    return reduce(xor, xs, 0)


def table(point):
    a = [1]
    for x in point:
        hi = [mul(v, x) for v in a]
        a = [u ^ v for u, v in zip(a, hi)] + hi
    return a


def literal_matrices(rows, ch):
    r, s = ch[12:30], ch[31:50]
    rb, wb = table(r[:6]), table(s[:6])
    rt, wt = table(r[6:]), table(s[6:])
    const, weight = [0] * 3, [0] * 3
    shifts = {}
    for i, row in enumerate(rows):
        for side, (c, terms) in enumerate(row):
            if c:
                const[side] ^= mul(
                    rt[i], plus(rb[j] for j in range(64) if (c >> j) & 1)
                )
            for w, k, t in terms:
                if (k, t) not in shifts:

                    def src(x, t=t, k=k):
                        return {
                            0: x,
                            1: x - t,
                            2: x + t,
                            3: min(63, x + t),
                            5: (x + t) % 64,
                        }[k]

                    shifts[k, t] = plus(
                        mul(rb[j], wb[src(j)]) for j in range(64) if 0 <= src(j) < 64
                    )
                weight[side] ^= mul(shifts[k, t], mul(rt[i], wt[w]))

    def finish(v):
        return v[0] ^ mul(ch[30], v[1] ^ mul(ch[30], v[2]))

    return finish(const), finish(weight)


def literal_link(ch, top):
    x = ch[222:241]
    r, h = table(x[:6]), table(x[6:])
    acc = 0
    for direction, z in enumerate((ch[210:221] + ch[190:196], top[:17])):
        bits = plus(mul(u, v) for u, v in zip(r, table(z[:6])))
        weights = table(z[6:])
        for s in range(4):
            val = 0
            for p, j in product(range(64), range(25)):
                index = p if p < (42 if s < 2 else 48) else p - 32
                k = word_id(index, s + direction - 2 * (index >= 42), j)
                if k is not None:
                    val ^= mul(weights[32 * p + j], h[k])
            acc = mul(acc, ch[221]) ^ mul(bits, val)
    return acc


def evaluate(model, values, outputs, overrides=None):
    regs = dict(enumerate(values))
    if overrides:
        regs.update(overrides)
    for d, k, a, b in model.slice(outputs, overrides or ()):
        regs[d] = mul(regs[a], regs[b]) if k else regs[a] ^ regs[b]
    return [regs[x] for x in outputs]


def check_point(rows, direct, model, values):
    # The fused descriptor changes five public maps. Compare all others
    # directly. Re-evaluate the original bank tail with those five substituted.
    assert direct.inputs == model.inputs and len(values) == len(model.inputs)
    assert len(direct.maps) == len(model.maps) == 23
    assert len(direct.outputs) == len(model.outputs) == 579
    ch, tau = values[6:270], values[270:288]
    r = ch[12:30]
    bits = plus(mul(a, b) for a, b in zip(table(tau[:6]), table(r[:6])))
    rt, tt = table(r[6:]), table(tau[6:])
    gate = mul(bits, plus(mul(rt[i], tt[i]) for i in range(len(rows))))
    link = literal_link(ch, values[288:307])
    expected = evaluate(direct, values, direct.maps)
    expected[:3] = [gate, *literal_matrices(rows, ch)]
    expected[18:20] = [link, 0]
    wanted = evaluate(direct, values, direct.outputs, dict(zip(direct.maps, expected, strict=True)))
    got = evaluate(model, values, model.maps + model.outputs)
    for i, (a, b) in enumerate(zip(got, expected + wanted, strict=True)):
        if a != b:
            raise AssertionError(f"fused map {i}" if i < 23 else f"bank output {i-23}")


def check_path(rows):
    rng = Random(17834)

    def satisfies(i):
        def side(cell):
            k, terms = cell
            for word, op, n in terms:
                a = tr[word]
                if op == 0:
                    v = a
                elif op == 1:
                    v = (a << n) & MASK
                elif op == 2:
                    v = a >> n
                else:
                    assert op == 3 and n == 63
                    v = MASK if a >> 63 else 0
                k ^= v
            return k

        a, b, c = map(side, rows[i])
        return a & b == c

    for position in range(4):
        for p in range(32):
            t = p % 16
            tr = [0] * 8192
            idx = rng.getrandbits(32) & ~(3 << (2 * t)) | position << (2 * t)
            tr[1152 + p // 16] = idx
            for j in range(4):
                tr[1024 + p * 4 + j] = MASK if position == j else 0
            children = rng.randbytes(128)
            pre = b"DRGQN5K" + children + bytes([0x81])
            for j, v in enumerate(struct.unpack("<17Q", pre)):
                tr[port(p) + rate(j)] = v
            prev = p - 1 if t else 33 + 2 * (p // 16)
            for j, v in enumerate(struct.unpack_from("<4Q", children, position * 32)):
                tr[port(prev) + 96 + j] = v
            valid = lambda p=p: all(satisfies(i) for i in range(p * 32, p * 32 + 32))
            assert valid()
            for w, b in [
                (port(p) + rate(0), 0),
                (port(p) + rate(16), 63),
                (port(prev) + 96, 0),
                (1152 + p // 16, 2 * t),
                (1024 + p * 4 + position, 1),
            ]:
                tr[w] ^= 1 << b
                assert not valid()
                tr[w] ^= 1 << b


def check_witness(lib, rows, mapping):
    """Full-word and nonlinear parity against three Rust-generated spends."""
    import subprocess

    from row_uniform import dense_round
    from row_layer_check import dependency_dir

    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "witness"
        subprocess.run(
            [
                "rustc",
                "--edition=2024",
                "-C",
                "codegen-units=1",
                "-L",
                f"dependency={dependency_dir(lib)}",
                "--extern",
                f"dreggference_wire={lib}",
                Path(__file__).with_name("member_witness.rs"),
                "-o",
                exe,
            ],
            check=True,
        )
        data = subprocess.check_output([exe])

    def check(raw, terms):
        def side(cell):
            v, ops = cell
            for i, tag, n in ops:
                x = raw[i]
                if tag == 0:
                    term = x
                elif tag == 1:
                    term = (x << n) & MASK
                elif tag == 2:
                    term = x >> n
                elif tag == 3:
                    term = MASK if x >> 63 else 0
                else:
                    assert tag == 5
                    term = (x >> n) | ((x << (64 - n)) & MASK)
                v ^= term
            return v

        for j, (a, b, c) in enumerate(terms):
            assert side(a) & side(b) == side(c), j

    ports, ordinary = read()
    assert len(data) == 3 * 6176 * 8
    for words in struct.iter_unpack("<6176Q", data):
        check(words, ordinary)
        source = [0] * 8192
        for i, w in mapping.items():
            if w is not None:
                source[w] = words[i]
        assert source[:44] == list(words[:44])
        check(source, rows)
        for p in range(64):
            for seg in range(4):
                physical = p if p < (42 if seg < 2 else 48) else p - 32

                def read_state(s, physical=physical, source=source):
                    return [
                        0 if (i := word_id(physical, s, j)) is None else source[i]
                        for j in range(25)
                    ]

                state = seg - 2 * (physical >= 42)
                a = read_state(state)
                assert a == [words[i] for i in ports[PORT_ORDER[physical]][state]]
                for rc in ir.RC[6 * seg : 6 * seg + 6]:
                    a = dense_round(a, rc)
                assert a == read_state(state + 1)
        # Reconstruct all eliminated witnesses from the candidate rate.
        for p in range(32):
            start = 80 + 352 * (p // 16) + 20 * (p % 16)
            for j in range(16):
                low = source[port(p) + rate(j)] >> 56
                high = (source[port(p) + rate(j + 1)] << 8) & MASK
                assert words[start + 4 + j] == low ^ high
    print(
        "Rust native 3 spends: 6585 original rows, 4377 transformed rows, 768 Keccak boundaries matched",
        flush=True,
    )


def layer_check(model, prover, children):
    """Test composition on the candidate map only, never call a vault."""
    from dataclasses import replace

    from row_layers import DOMAIN, Layers, digest

    layers = replace(Layers.new(), model=model)
    outputs = layers.compile()
    code = Map(ir.inputs, ir.ops, [], outputs, 0)
    live = code.slice(outputs)
    print(
        "composed products",
        sum(k for _, k, _, _ in live),
        "operations",
        len(live),
        flush=True,
    )
    if prover is None:
        return

    def run(m, values):
        values = list(values)
        for k, a, b in m.ops:
            values.append(mul(values[a], values[b]) if k else values[a] ^ values[b])
        return [values[i] for i in m.outputs]

    chain, _ = ir.program_blocks(outputs)
    for child in children:
        inputs = ir.source_values(child, model.inputs)
        prefix = (child / "row-statement.bin").read_bytes()[89:441] + (
            child / "row-proof.bin"
        ).read_bytes()[:23392]
        _, adv, _, _ = layers.on_point(prover, chain, prefix, inputs)
        seed = digest(DOMAIN + chain + digest(prefix) + adv[:440])
        beta = digest(bytes(1) + seed) + bytes(8)
        t = digest(bytes([1]) + seed + adv[440:]) + bytes(8)
        extra = [
            int.from_bytes(raw, "little")
            for (raw,) in struct.iter_unpack("40s", adv + beta + t)
        ]
        assert run(code, inputs + layers.constants + extra) == [0] + run(model, inputs)
        print("composed GF320: all 579 outputs matched", child, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--osaka", action="store_true")
    parser.add_argument("--layer-prover", type=Path)
    parser.add_argument("--wire-rlib", type=Path)
    parser.add_argument("--require-witness", action="store_true")
    parser.add_argument("--coverage", type=Path)
    parser.add_argument("fixtures", nargs="*", type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("enable assertions")
    if args.require_witness and not args.wire_rlib:
        parser.error("--require-witness requires --wire-rlib")
    ports, source = read()
    rows, mapping = transformed(ports, source)
    check_path(rows)
    if args.wire_rlib:
        check_witness(args.wire_rlib.resolve(), rows, mapping)
    else:
        print("Quick check only. Native witness reconstruction and Keccak boundaries skipped.")
    print(
        "rows, active, live words:",
        len(rows),
        sum(r != ZERO for r in rows),
        sum(v is not None for v in mapping.values()),
    )
    print("128 positions and 640 altered steps checked")
    direct, model = Map.payment(), variant(rows)
    for tag, m in [("native", direct), ("fused", model)]:
        for name, outputs in [
            ("word", m.maps[:5]),
            ("pointer", m.maps[18:20]),
            ("all", m.outputs),
        ]:
            v = m.slice(outputs)
            print(
                tag, name, "products", sum(k for _, k, _, _ in v), "operations", len(v)
            )
    for child in args.fixtures or [None]:
        if child:
            values = ir.source_values(child, model.inputs)
        else:
            rng = Random(241215)
            values = [0, *ir.CONSTANTS] + [rng.getrandbits(320) for _ in model.inputs[6:]]
        check_point(rows, direct, model, values)
        print(
            "GF320 checked 23 maps, 579 bank outputs and 12800 lane terms",
            child or "synthetic",
            flush=True,
        )
    layer_check(model, args.layer_prover, args.fixtures)
    if args.osaka:
        with TemporaryDirectory() as tmp:
            layout = allocate(model, 192)
            micro, code = compile_pages(Path(tmp), *layout[:2], bits=192)
            with local_osaka() as rpc:
                measure(rpc, model, layout, micro, code, 192)

    if args.coverage:
        report = dict(maps=23, bank_outputs=579, native_spends=3 if args.wire_rlib else 0,
                      keccak_boundaries=768 if args.wire_rlib else 0,
                      fixtures=[str(p) for p in args.fixtures], synthetic=not args.fixtures,
                      layer_checks=len(args.fixtures) if args.layer_prover else 0,
                      osaka=args.osaka)
        args.coverage.write_text(json.dumps(report, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
