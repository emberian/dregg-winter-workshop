"""Single real input plus an S03 dummy, in the Exit2-sized Boolean grid.

Synthetic differential only. No proof generation, deployment or secret inputs.
Run python3 -B dreggference/scripts/pool5_exit_gap.py from repository root.
"""

from dataclasses import dataclass, replace
from functools import cache, reduce
from operator import xor as bitxor
from random import Random
from struct import pack, unpack

from p3_exit_ordinary import factor_wiring as static_wiring
from p3_fold import mul
from p3_native_ordinary import REG_BASE
from p3_native_trace import MASK, RC, START, Plan, dense_round, linear
from p3_payment_shape import evaluate

ZERO = bytes(32)
PK = b"DRGPOOL5/PK/v1"
OWNER = b"DRGOWN/v1"
NF = b"DRGNF5\x01"
NOTE = b"DRGPN5K"
NODE = b"DRGQN5K"
ORDINARY = 480 * 32
MASK_AT = 15872


def words(data):
    return list(unpack(f"<{len(data) // 8}Q", data))


def raw(xs):
    return pack(f"<{len(xs)}Q", *xs)


def blocks(data, domain):
    buf = bytearray(data)
    buf.append(domain)
    buf.extend(bytes(-len(buf) % 136))
    buf[-1] ^= 128
    for i in range(0, len(buf), 136):
        yield words(buf[i : i + 136]) + [0] * 8


def digest(data, short=False, bank=None):
    state = [0] * 25
    for block in blocks(data, 31 if short else 1):
        state = [x ^ y for x, y in zip(state, block)]
        trace = [state]
        for r in RC[12 if short else 0 :]:
            state = dense_round(state, r)
            trace.append(state)
        if bank is not None:
            bank.append(trace)
    return raw(state[:4])


def owner(key, guard, bank=None):
    return digest(OWNER + digest(PK + key, True, bank) + guard, True, bank)


def note(value, who, salt):
    return NOTE + ZERO + value.to_bytes(16, "big") + who + ZERO + salt


def halves(x):
    return [x >> 64, x & MASK]


def swap(x):
    def rot(n):
        return (x >> n | x << (64 - n)) & MASK

    return [
        (rot(n) ^ rot(8)) & (0xFF000000FF << (8 * i))
        for i, n in enumerate((56, 40, 24))
    ] + [int.from_bytes(raw([x]), "big")]


def nonzero(x):
    return [(-x | x) & MASK, MASK if x else 0]


@dataclass
class Sample:
    scope: bytes
    root: bytes
    burns: list
    value: int
    key: bytes
    guard: bytes
    salt: bytes
    index: int
    path: list
    dummy_cm: bytes
    public: list


def baseline(plan, index, value):
    """Independent S03 witness in Rust allocation order. Check against the
    actual Lean-emitted port equations via Plan.gates before specializing."""
    full, short, aux, burns = [], [], [], []
    scope = digest(
        b"DRGPOOL5/EVM/SCOPE/v1"
        + (31337).to_bytes(8, "big")
        + bytes([77]) * 20
        + bytes([11]) * 32
    )
    hi, lo = halves(value)
    key, guard, salt = bytes([1]) * 32, bytes([2]) * 32, bytes([17]) * 24
    path = []
    for dummy in (False, True):
        # A zero-amount dummy requires no private randomness or membership.
        sk, policy, s, idx, amount = (
            (ZERO, ZERO, burns[0][:24], 0, 0)
            if dummy
            else (key, guard, salt, index, value)
        )
        h, l = halves(amount)
        aux.extend(
            [MASK if dummy else 0, 0 if dummy else MASK]
            + words(sk + policy + ZERO)
            + [h, l]
            + words(ZERO + s)
            + [idx]
        )
        who = owner(sk, policy, short)
        aux.extend(swap(h) + swap(l))
        cm = digest(note(amount, who, s), bank=full)
        burns.append(digest(NF + sk + cm + raw([idx]) + scope, True, short))
        cur = cm
        for depth in range(16):
            pos = (idx >> (depth * 2)) & 3
            children = [digest(raw([depth, j])) for j in range(4)]
            children[pos] = cur
            if not dummy:
                path.append(children)
            aux.extend(
                [MASK if j == pos else 0 for j in range(4)] + words(b"".join(children))
            )
            cur = digest(NODE + b"".join(children), bank=full)
        if not dummy:
            root = cur
        else:
            dummy_cm = cm
    diffs = [x ^ y for x, y in zip(*map(words, burns))]
    aux.extend(diffs)
    for d in diffs:
        aux.extend(nonzero(d))
    aux.extend([0 if x or y else MASK for x, y in zip(diffs[::2], diffs[1::2])])
    outputs = []
    for _ in range(3):
        aux.extend([0] * 21)
        outputs.append(digest(note(0, ZERO, bytes(24)), bank=full))
    aux.extend(
        [hi, lo]
        + swap(hi)
        + swap(lo)
        + [0, lo, 0, hi]
        + [0] * 8
        + [0, lo, 0, hi]
        + [hi & lo, hi | lo]
        + nonzero(hi | lo)
    )
    public = words(
        scope
        + root
        + b"".join(burns + outputs)
        + ZERO
        + value.to_bytes(32, "big")
        + bytes(12)
        + bytes([0xDD]) * 20
        + digest(b"")
    )
    assert len(public) == 44 and len(aux) == 811 and len(full) == 42 and len(short) == 6
    trace = [0] * (1 << 17)
    trace[START : START + 48] = public + [0] * 4
    for i, x in enumerate(aux, 48):
        trace[plan.address[i]] = x
    for i, states in enumerate(full + short):
        at = 1024 * i + (0 if i < 42 else 384)
        for state in states:
            trace[at : at + 25] = state
            at += 32
    gates = plan.gates(trace, public)
    bad = [i for i, (a, b, c) in enumerate(gates) if a & b != c]
    assert not bad, bad[:12]
    return Sample(
        scope, root, burns, value, key, guard, salt, index, path, dummy_cm, public
    )


def addr(port, r):
    """Four full columns next to the 16-wide path. Columns 2 and 3
    each hold two separate TurboSHAKE calls (both start with RC[12])."""
    if port < 16:
        return 32 * (16 * r + port if r < 24 else 480 + port)
    if r == (24 if port < 18 else 12):
        return 32 * ({16: 508, 17: 509, 18: 506, 19: 507, 20: 510, 21: 511}[port])
    return 32 * (
        384 + 4 * (r + 12 * (port >= 20)) + (port - 16 if port < 18 else 2 + (port % 2))
    )


def fixed(x):
    return x, ()


def ref(i, tag=0, arg=0):
    return 0, ((i, tag, arg),)


def xor(a, b):
    return a[0] ^ b[0], a[1] + b[1]


def frame(data, fields, domain):
    """Lay private word strings over zero holes. All shifts are byte-aligned."""
    out = [fixed(x) for block in blocks(data, domain) for x in block[:17]]
    for offset, terms in fields:
        assert data[offset : offset + 8 * len(terms)] == bytes(8 * len(terms))
        base, shift = offset // 8, 8 * (offset % 8)
        for j, (k, row) in enumerate(terms, base):
            assert not k and all(tag == 0 for _, tag, _ in row)
            left = (0, tuple((i, 1, shift) for i, _, _ in row))
            right = (0, tuple((i, 2, 64 - shift) for i, _, _ in row))
            out[j] = xor(out[j], left)
            out[j + 1] = xor(out[j + 1], right)
    return out


class Exit:
    """Materialize word constraints, independently replay every regular
    transition and ordinary equation, and expose affine wiring to the compiler."""

    def __init__(self):
        self.w = [0] * 16384
        self.rows = []
        self.transitions = []
        self.used = set()

    def put(self, i, x):
        assert (
            0 <= i < 16384 and i not in self.used and not MASK_AT <= i < MASK_AT + 260
        )
        self.w[i] = x
        self.used.add(i)
        return ref(i)

    def row(self, a, b, c):
        self.rows.append((a, b, c))

    def eq(self, a, b):
        self.row(fixed(MASK), a, b)

    def permute(self, p, lanes):
        assert len(lanes) == 25
        start = addr(p, 0)
        for j, side in enumerate(lanes):
            if side == ref(start + j):
                assert start + j in self.used
            else:
                self.eq(self.put(start + j, evaluate(self.w, side)), side)
        for r, rc in enumerate(RC[12 if p >= 18 else 0 :]):
            i, j = addr(p, r), addr(p, r + 1)
            self.transitions.append((i, j, rc))
            for k, v in enumerate(dense_round(self.w[i : i + 25], rc)):
                self.put(j + k, v)
        return [ref(j + k) for k in range(25)]

    def build(self, s):
        def private(i, data):
            return [self.put(i + j, x) for j, x in enumerate(words(data))]

        def block(p, data, fields):
            return self.permute(p, frame(data, fields, 31) + [fixed(0)] * 8)[:4]

        key = private(16160, s.key)
        guard = private(16164, s.guard)
        salt = private(16168, s.salt)
        pk = block(18, PK + ZERO, [(14, key)])
        who = block(19, OWNER + ZERO * 2, [(9, pk), (41, guard)])
        msg = frame(note(s.value, ZERO, bytes(24)), [(55, who), (119, salt)], 1)
        first = self.permute(16, msg[:17] + [fixed(0)] * 8)
        cm = self.permute(
            17,
            [xor(x, y) for x, y in zip(first, msg[17:] + [fixed(0)] * 8, strict=True)],
        )[:4]
        cur, index = cm, fixed(0)
        head = self.rows
        self.rows = []
        for level, children in enumerate(s.path):
            base = addr(level, 0)
            # Two six-word banks in otherwise unused Keccak stride holes.
            cells = iter([base + q + j for q in (0, 512) for j in range(25, 31)])

            def mul(a, b, cells=cells):
                result = self.put(
                    next(cells), evaluate(self.w, a) & evaluate(self.w, b)
                )
                self.row(a, b, result)
                return result

            masks = []
            for i in (2 * level, 2 * level + 1):
                pos = next(cells)
                m = self.put(pos, MASK if s.index >> i & 1 else 0)
                self.eq(m, ref(pos, 3, 63))
                masks.append(m)
                index = xor(index, mul(m, fixed(1 << i)))
            body = NODE + b"".join(children)
            lanes = private(base, body + b"\x81")
            # Both shared edge words have unconstrained child bytes.
            self.row(
                lanes[0], fixed((1 << 56) - 1), fixed(int.from_bytes(NODE, "little"))
            )
            self.row(lanes[16], fixed(255 << 56), fixed(129 << 56))

            def child(j, base=base):
                return xor(ref(base + j, 2, 56), ref(base + j + 1, 1, 8))

            for k in range(4):

                def pair(j, masks=masks):
                    x, y = child(j), child(j + 4)
                    return xor(x, mul(masks[0], xor(x, y)))

                left, right = pair(k), pair(k + 8)
                self.row(masks[1], xor(left, right), xor(left, cur[k]))
            cur = self.permute(level, lanes + [fixed(0)] * 8)[:4]
            assert len(self.rows) == level * 32 + 26
            self.rows.extend([(fixed(0),) * 3] * 6)
        self.rows.extend(head)
        nf = block(
            20, NF + ZERO * 2 + bytes(8) + s.scope, [(7, key), (39, cm), (71, [index])]
        )
        # The public receiver computes this CM itself, never takes it on faith.
        dummy = digest(note(0, owner(ZERO, ZERO), s.burns[0][:24]))
        assert dummy == s.dummy_cm
        pad = block(21, NF + ZERO + dummy + bytes(8) + s.scope, [])
        for x, y in zip(cur + nf + pad, words(s.root + b"".join(s.burns)), strict=True):
            self.eq(x, fixed(y))
        assert len(self.rows) == 674
        assert ORDINARY + len(self.rows) <= 16384
        assert sorted(i for i, _, _ in self.transitions) == list(range(0, ORDINARY, 32))
        assert all(
            i in self.used for row in self.rows for _, terms in row for i, _, _ in terms
        )
        return self

    def check(self):
        for start, end, rc in self.transitions:
            b = linear(self.w[start : start + 25])
            for j in range(25):
                x = b[(j // 5) * 5 + (j + 1) % 5]
                y = b[(j // 5) * 5 + (j + 2) % 5]
                z = self.w[end + j] ^ b[j] ^ (0 if j else rc)
                if (~x) & y != z:
                    return False
        return all(
            evaluate(self.w, a) & evaluate(self.w, b) == evaluate(self.w, c)
            for a, b, c in self.rows
        )


def public_words(s):
    """Projected constants, recomputed by the verifier from the public packet.
    Number and layout are independent of private openings and public amounts."""
    cm = digest(note(0, owner(ZERO, ZERO), s.burns[0][:24]))
    cm0 = next(blocks(note(s.value, ZERO, bytes(24)), 1))
    nf0 = next(blocks(NF + ZERO * 2 + bytes(8) + s.scope, 31))
    nf1 = next(blocks(NF + ZERO + cm + bytes(8) + s.scope, 31))
    return cm0[4:7] + nf0[9:14] + nf1[4:10] + words(s.root + b"".join(s.burns))


def descriptor(e, s):
    from collections import defaultdict

    from p3_exit_ordinary import PUBLIC_MARKER

    constants, matrix = defaultdict(list), defaultdict(list)
    # Path block, pk and owner, cm0, cm1, nf0, nf1, digest equalities.
    variable = {
        **{562 + j: j - 4 for j in range(4, 7)},
        **{612 + j: 3 + j - 9 for j in range(9, 14)},
        **{637 + j: 8 + j - 4 for j in range(4, 10)},
        **{637 + j: 3 + j - 9 for j in range(10, 14)},
        **{662 + j: 14 + j for j in range(12)},
    }
    public = public_words(s)
    for i, row in enumerate(e.rows):
        for side, (k, terms) in enumerate(row):
            if side == 2 and i in variable:
                assert public[variable[i]] == k
                k = PUBLIC_MARKER + variable[i]
            if k:
                constants[side, k].append(i)
            for w, tag, n in terms:
                matrix[side, tag, n].append((i, w))
    return constants, matrix


def wiring(u, v, gamma, public, constants, matrix, a, b):
    """Use Exit2 constant contraction and S03 byte-shift maps."""
    from collections import defaultdict

    import row_program as ir
    from p3_native_ordinary import factor, linear_forms
    from row_word_opt import shifts

    c, _ = static_wiring(u, v, gamma, public, constants, {}, a, b)
    r, s = u[6:16], v[6:]
    high_r = ir.eq(r[a:])
    low_s, high_s = ir.eq(s[b:9]), ir.eq(s[9:])

    def high(i, j):
        cap = 1 << (9 - b)
        return high_r[i] * (high_s[j // cap] * low_s[j % cap])

    pairs, ranked = factor(matrix, a, b)
    low = ir.eq(s[:3] + r[:3])
    mid = ir.eq(s[3:b] + r[3:a])
    upper = [
        ir.total(high(i, j) for i, j in hs) * ir.total(mid[m] for m in ms)
        for hs, ms in pairs
    ]
    x = linear_forms(low, [x for _, x, _ in ranked])
    y = linear_forms(upper, [y for _, _, y in ranked])
    groups = defaultdict(lambda: ir.zero)
    for (key, _, _), l, h in zip(ranked, x, y, strict=True):
        groups[key] ^= l * h
    maps = shifts(matrix, u[:6], v[:6])
    out = [ir.zero] * 3
    for (side, tag, n), value in groups.items():
        out[side] ^= maps[tag, n] * value
    return c, ir.prod(u[16:20]) * (out[0] ^ gamma * (out[1] ^ gamma * out[2]))


def compile_ordinary(descr, a=5, b=6):
    from unittest.mock import patch

    import p3_exit_ordinary as ex

    with patch.multiple(ex, PUBLIC_WORDS=26, factor_wiring=wiring):
        tape, fields, ops = ex.program(*descr, a, b)
    assert ((len(tape) + 31) // 32) * 37 + 64 <= 24576
    assert (ex.REG_BASE + fields[2]) * 32 <= 0x30000
    assert (ex.REG_BASE + max(fields[3:5]) + 32) * 32 <= 0x5000
    return tape, fields, ops


def total(xs):
    return reduce(bitxor, xs, 0)


def product(xs):
    return reduce(mul, xs, 1)


def check_projection(sample, circuit, tape, fields, seed):
    """Compare replayed tape at a Poly192 point with raw gate incidences.
    Independently contract the regular transition and RC address selectors."""
    rng = Random(seed)
    vals = [rng.getrandbits(192) for _ in range(41)]
    u, v, gamma = vals[:20], vals[20:40], vals[40]

    @cache
    def weight(point, i):
        if not point:
            assert i == 0
            return 1
        return mul(point[0] ^ (1 - (i & 1)), weight(point[1:], i >> 1))

    def eq(x, y):
        return product(1 ^ a ^ b for a, b in zip(x, y, strict=True))

    # Check the two-source regular formula, including both early splits at 11.
    uw = lambda i: weight(tuple(u[11:]), i)
    vw = lambda i: weight(tuple(v[11:]), i)
    ur = lambda r: weight(tuple(u[13:18]), r)
    vr = lambda r: weight(tuple(v[13:18]), r)
    wx = lambda r: weight(tuple(u[15:]), r)
    wy = lambda r: weight(tuple(v[15:]), r)
    paired = eq(u[11:15], v[11:15])
    tail = product([u[18], u[19], v[18], v[19], eq(u[11:13], v[11:13])])
    target = lambda i: 30 if i == 23 else i + 1
    same = mul(paired, total(mul(wx(r), wy(r)) for r in range(24)))
    same ^= mul(tail, total(mul(ur(r), vr(r)) for r in range(24)))
    nxt = mul(paired, total(mul(wx(r), wy(target(r))) for r in range(24)))
    nxt ^= mul(tail, total(mul(ur(r), vr(31 if r == 23 else r + 1)) for r in range(24)))
    nxt ^= product(
        [
            u[18],
            u[19],
            v[18],
            v[19],
            u[12],
            v[12],
            1 ^ u[11] ^ v[11],
            ur(11),
            vr(12) ^ vr(30),
        ]
    )
    assert same == total(
        mul(uw(i // 32), vw(i // 32)) for i, _, _ in circuit.transitions
    )
    assert nxt == total(
        mul(uw(i // 32), vw(j // 32)) for i, j, _ in circuit.transitions
    )
    uu = [weight(tuple(u[:6]), i) for i in range(64)]
    vv = [weight(tuple(v[:6]), i) for i in range(64)]

    @cache
    def projection(k):
        return total(x for i, x in enumerate(uu) if k >> i & 1)

    rc = total(
        mul(wx(r) ^ product([u[18], u[19], ur(r)]), projection(RC[r]))
        for r in range(24)
    )
    rc ^= total(
        product([u[18], u[19], u[12], ur(r), projection(RC[r] ^ RC[r + 12])])
        for r in range(12)
    )
    assert rc == total(
        mul(uw(i // 32), projection(x)) for i, _, x in circuit.transitions
    )

    # Replay the encoded prefix and run headers, including public projections.
    n, cut, slots, _, _, c, m = fields
    regs = [0, 1, *vals, *map(projection, public_words(sample))]
    assert len(regs) == n

    def emit(offset, op, base):
        l, r = unpack(">HH", tape[offset : offset + 4])
        assert base == 0 or (l >= base and r >= base)
        x, y = regs[(l & 32767) - base], regs[r - base]
        regs.append(mul(x, y) if op else x ^ y)

    for i in range(0, cut, 4):
        emit(i, tape[i] >> 7, 0)
    op = 0
    while cut < len(tape):
        length = int.from_bytes(tape[cut : cut + 2], "big")
        cut += 2
        for i in range(cut, cut + length, 4):
            emit(i, op, REG_BASE)
        op ^= 1
        cut += length
    assert len(regs) == slots and cut == len(tape)

    @cache
    def shape(tag, n):
        def source(i):
            return (i, i - n, i + n, 63)[tag]

        return total(
            mul(x, vv[source(i)]) for i, x in enumerate(uu) if 0 <= source(i) < 64
        )

    @cache
    def term(j, tag, n):
        return mul(weight(tuple(v[6:]), j), shape(tag, n))

    const, mat = 0, 0
    for i, row in enumerate(circuit.rows, ORDINARY):
        factor = weight(tuple(u[6:]), i)
        for k, terms in row:
            const ^= mul(factor, projection(k))
            mat ^= mul(factor, total(term(*t) for t in terms))
            factor = mul(factor, gamma)
    assert (regs[c], regs[m]) == (const, mat)


def compact_event(s, e):
    """Compare proposed vault bytes with NativePayment.cashOut's projection.
    This checks canonical envelope construction, not transcript binding."""
    statement = raw(s.public)
    empty = digest(note(0, ZERO, bytes(24)))
    assert statement[128:224] == empty * 3
    assert statement[320:] == digest(b"")
    assert not any(statement[224:272] + statement[288:300])
    assert any(statement[272:288]) and any(statement[300:320])
    candidate_hashes = b"".join(
        raw(e.w[addr(p, r) : addr(p, r) + 4]) for p, r in [(15, 24), (20, 12), (21, 12)]
    )
    root, real, pad = (candidate_hashes[i : i + 32] for i in (0, 32, 64))
    assert root == s.root and real != pad and real != ZERO and pad != ZERO
    out = (
        s.scope
        + candidate_hashes
        + ZERO * 4
        + s.value.to_bytes(32, "big")
        + bytes(12)
        + bytes([0xDD]) * 20
        + digest(b"")
    )
    assert out == statement[:128] + ZERO * 3 + statement[224:]
    return digest(b"DRGPOOL5/EVM/SPEND/v1" + out[:256] + out[272:288] + out[300:])


def receipts():
    import json
    from pathlib import Path

    notes = Path(__file__).resolve().parents[2] / "docs/notes"
    browser = json.loads((notes / "pool5-next.json").read_text())
    ordinary = browser["alternateBranches"]["three"]["thirdPayeeExit"]["gas"]
    runs = json.loads((notes / "p3-exit.json").read_text())["differenceFold"]
    exits = [r for r in runs if r["profile"] == "Exit2"]
    print(
        "ETH full withdrawal samples, ordinary",
        ordinary,
        "separate Exit2",
        [r["gas"] for r in exits],
    )
    print("headroom from separate Exit2 to 8M", [8_000_000 - r["gas"] for r in exits])


def main():
    if not __debug__:
        raise RuntimeError("run without -O to check all equations")
    plan = Plan()
    template = None
    events = set()
    cases = [
        (17, 700_000_000_000_000_000_000),
        (0, 1),
        (2**32 - 1, 2**128 - 1),
        (0x1B1B1B1B, 739),
        (0xE4E4E4E4, 739),
    ]
    assert (
        digest(b"").hex()
        == "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
    )
    for i, (index, value) in enumerate(cases):
        s = baseline(plan, index, value)
        e = Exit().build(s)
        assert e.check()
        events.add(compact_event(s, e))
        if template is None:
            template = descriptor(e, s)

            def score(split, template=template):
                _, _, trial = compile_ordinary(template, *split)
                return sum(op for op, _, _ in trial), len(trial)

            split = min(((a, b) for a in range(3, 8) for b in range(3, 9)), key=score)
            print("least products among 30 ordinary split pairs", split)
            tape, fields, ops = compile_ordinary(template, *split)
            print(
                "ordinary tape bytes, instructions, products",
                len(tape),
                len(ops),
                sum(op for op, _, _ in ops),
            )
        assert descriptor(e, s) == template
        if i < 2:
            check_projection(s, e, tape, fields, i)
        for tweak in (
            {"root": ZERO},
            {"guard": ZERO},
            {"salt": bytes(24)},
            {"key": ZERO},
            {"value": value ^ 1},
            {"index": index ^ 1},
            {"scope": ZERO},
            {"burns": [s.burns[0], ZERO]},
        ):
            assert not Exit().build(replace(s, **tweak)).check()
    assert len(events) == len(cases)
    receipts()
    print(
        len(cases),
        "matching original and specialized traces; two Poly192 projection checks",
    )
    print(
        len(e.transitions),
        "regular transitions,",
        len(e.rows),
        "ordinary slots,",
        len(e.used),
        "occupied words",
    )


if __name__ == "__main__":
    main()
