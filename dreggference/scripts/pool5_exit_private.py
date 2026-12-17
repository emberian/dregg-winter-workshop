"""Private dummy specialization of the ordinary ETH full exit.

Local differential against the S03 word plan. No proofs, secrets, transactions
or gas estimates. Run with python3 -B dreggference/scripts/pool5_exit_private.py.
"""

import argparse
import json
from collections import defaultdict
from dataclasses import replace
from functools import cache
from pathlib import Path
from random import Random
from unittest.mock import patch

import p3_exit_ordinary as ex
import pool5_exit_gap as gap
from pool5_exit_gap import (
    MASK,
    NF,
    RC,
    ZERO,
    Plan,
    addr,
    dense_round,
    digest,
    evaluate,
    fixed,
    frame,
    linear,
    mul,
    nonzero,
    note,
    owner,
    product,
    raw,
    ref,
    total,
    words,
    xor,
)
from row_program import RHO


class Reference(Plan):
    """Capture a synthetic S03 witness and replace only the second input."""

    def gates(self, trace, public):
        self.trace = trace
        return super().gates(trace, public)

    def wallet(self, original, salt):
        t = self.trace.copy()
        # Two fixed-size inputs in evmJsInputW order. The original wallet
        # provides both with the same spending key and guardian policy.
        base = 48 + 32 + 16 * 20
        assert t[self.address[base]] == MASK
        for i, w in enumerate(words(original.key + original.guard), base + 2):
            t[self.address[i]] = w
        for i, w in enumerate(words(salt), base + 20):
            t[self.address[i]] = w

        full, short = [], []
        who = owner(original.key, original.guard, short)
        cm = digest(note(0, who, salt), bank=full)
        nf = digest(NF + original.key + cm + bytes(8) + original.scope, True, short)
        cur = cm
        for depth in range(16):
            children = [cur] + [digest(raw([depth, j])) for j in range(1, 4)]
            for i, w in enumerate(words(cur), base + 32 + 20 * depth + 4):
                t[self.address[i]] = w
            cur = digest(gap.NODE + b"".join(children), bank=full)
        for p, states in enumerate(full + short):
            at = (18 + p) * 1024 if p < 18 else (45 + p - 18) * 1024 + 384
            for state in states:
                t[at : at + 25] = state
                at += 32
        diff = [x ^ y for x, y in zip(words(original.burns[0]), words(nf))]
        aux = (
            diff
            + [m for x in diff for m in nonzero(x)]
            + [0 if x or y else MASK for x, y in zip(diff[::2], diff[1::2])]
        )
        for i, w in enumerate(aux, base + 352):
            t[self.address[i]] = w
        public = original.public.copy()
        public[12:16] = words(nf)
        t[gap.START : gap.START + 44] = public
        gates = super().gates(t, public)
        assert len(gates) == 65536 and all(x & y == z for x, y, z in gates)
        return replace(
            original, public=public, burns=[original.burns[0], nf], dummy_cm=cm
        )


def sparse(p, r, j):
    # Use columns 25..29 of otherwise occupied 32-word states. Share
    # the short rectangle's round-coordinate selector and terminal row.
    y, x = divmod(j, 5)
    return (
        32 * (128 * (1 + y // 2) + 4 * (31 if r == 24 else r) + 2 * (y % 2) + p)
        + 25
        + x
    )


def sparse_state(w, p, r):
    return [w[sparse(p, r, j)] for j in range(25)]


class Private(gap.Exit):
    def build_private(self, original, s, salt):
        # Keep the template's entire ordinary relation, except for the
        # second nullifier preimage and the four public words it produces.
        self.build(original)
        self.extra = []

        def absorb(p, inputs):
            for j, term in enumerate(inputs):
                self.eq(self.put(sparse(p, 0, j), evaluate(self.w, term)), term)
            for r, rc in enumerate(RC):
                state = dense_round(sparse_state(self.w, p, r), rc)
                for j, w in enumerate(state):
                    self.put(sparse(p, r + 1, j), w)
                    self.extra.append((sparse(p, r, j), sparse(p, r + 1, j)))
            return [ref(sparse(p, 24, j)) for j in range(25)]

        key = [ref(16160 + j) for j in range(4)]
        who = [ref(addr(19, 12) + j) for j in range(4)]
        rnd = [self.put(16171 + j, w) for j, w in enumerate(words(salt))]
        msg = frame(note(0, ZERO, bytes(24)), [(55, who), (119, rnd)], 1)
        capacity = [fixed(0)] * 8
        first = absorb(0, msg[:17] + capacity)
        cm = absorb(
            1, [xor(x, y) for x, y in zip(first, msg[17:] + capacity, strict=True)]
        )[:4]
        # All 25 lanes of the former public dummy's initial state are
        # redefined. Reuse the twelve round transitions already present.
        nf = frame(NF + ZERO * 2 + bytes(8) + s.scope, [(7, key), (39, cm)], 31)
        for j, term in enumerate(nf + capacity):
            at = addr(21, 0) + j
            self.w[at] = evaluate(self.w, term)
            self.rows[637 + j] = (fixed(MASK), ref(at), term)
        for r, rc in enumerate(RC[12:]):
            src, dst = addr(21, r), addr(21, r + 1)
            self.w[dst : dst + 25] = dense_round(self.w[src : src + 25], rc)
        for j, w in enumerate(words(s.burns[1])):
            self.rows[670 + j] = (fixed(MASK), ref(addr(21, 12) + j), fixed(w))

        # Witness addresses and gate addresses are separate spaces.
        gates = {i + j for i, _, _ in self.transitions for j in range(25)}
        gates.update(range(gap.ORDINARY, gap.ORDINARY + len(self.rows)))
        gates.update(i for i, _ in self.extra)
        assert len(gates) == 528 * 25 + 724 and max(gates) < 16384
        assert len(self.used) == 12753 + 1250 + 3
        assert all(
            i in self.used for row in self.rows for _, terms in row for i, _, _ in terms
        )
        return self

    def check(self):
        if not super().check():
            return False
        for p in range(2):
            for r, rc in enumerate(RC):
                v = linear(sparse_state(self.w, p, r))
                for k, out in enumerate(sparse_state(self.w, p, r + 1)):
                    y, x = divmod(k, 5)
                    if (~v[5 * y + (x + 1) % 5] & v[5 * y + (x + 2) % 5]) != (
                        out ^ v[k] ^ (rc if k == 0 else 0)
                    ):
                        return False
        return True


def public_words(s):
    cm0 = next(gap.blocks(note(s.value, ZERO, bytes(24)), 1))
    nf0 = next(gap.blocks(NF + ZERO * 2 + bytes(8) + s.scope, 31))
    return cm0[4:7] + nf0[9:14] + words(s.root + b"".join(s.burns))


def ordinary_rows(e, s):
    # Payout projection, shared scope projection, root and both burns.
    variable = {
        **{562 + j: j - 4 for j in range(4, 7)},
        **{start + j: 3 + j - 9 for start in (612, 637) for j in range(9, 14)},
        **{662 + j: 8 + j for j in range(12)},
    }
    public = public_words(s)
    assert len(public) == 20
    for i, row in enumerate(e.rows):
        out = []
        for side, (k, terms) in enumerate(row):
            if side == 2 and i in variable:
                assert k == public[variable[i]]
                k = ex.PUBLIC_MARKER + variable[i]
            out.append((k, terms))
        yield out


def descriptor(e, s):
    constants, matrix = defaultdict(list), defaultdict(list)
    for i, row in enumerate(ordinary_rows(e, s)):
        for side, (k, terms) in enumerate(row):
            if k:
                constants[side, k].append(i)
            for w, tag, n in terms:
                matrix[side, tag, n].append((i, w))
    return constants, matrix


def compile_ordinary(descr):
    with patch.multiple(ex, PUBLIC_WORDS=20, factor_wiring=gap.wiring):
        tape, fields, ops = ex.program(*descr, 5, 6)
    assert ((len(tape) + 31) // 32) * 37 + 64 <= 24576
    assert (ex.REG_BASE + fields[2]) * 32 <= 0x30000
    assert (ex.REG_BASE + max(fields[3:5]) + 32) * 32 <= 0x5000
    return tape, fields, ops


def extra_kernel():
    """Incremental IR, taking common P3ExitRegular subexpressions as inputs.

    Reuse lane weights 25..29, the 64 shift correlations, the *unscaled*
    tail's round contractions, and its two full-round offset contractions.
    """
    import row_program as ir

    n = 2 + 41 + 10 + 64 + 4
    with patch.multiple(
        ir, create=True, inputs=list(range(n)), ops=[], memo={}, zero=None, one=None
    ):
        z = list(map(ir.Node, ir.inputs))
        ir.zero, ir.one = z[:2]
        u, v, g = z[2:22], z[22:42], z[42]
        ux, vx, rot = z[43:48], z[48:53], z[53:117]
        same, nxt, active, iota = z[117:]
        uy, vy = (ir.eq([w[12], w[18], w[19]])[2:7] for w in (u, v))
        port = ir.one ^ u[11] ^ v[11]
        dot = lambda a, b: ir.total(x * y for x, y in zip(a, b, strict=True))
        # The lane weight is an outer product. Project the three chi
        # inputs once for each x and reuse across all five rows.
        coeff = [ux[y - 1] ^ g * (ux[y - 2] ^ g * ux[y]) for y in range(5)]
        cols = [x * ir.total(vy) for x in vx]
        mixed = ir.zero
        for i, s in enumerate(RHO):
            y, x = divmod(i, 5)
            projection = coeff[y] * uy[(2 * x + 3 * y) % 5]
            mixed ^= projection * (
                (vx[x] * vy[y] ^ cols[x - 1]) * rot[s]
                ^ cols[(x + 1) % 5] * rot[(s + 1) % 64]
            )
        offset = ir.total(ux) * ir.total(uy) * active ^ g * g * ux[0] * uy[0] * iota
        linear = port * (
            same * mixed ^ nxt * g * g * rot[0] * dot(ux, vx) * dot(uy, vy)
        )
        return ir.ops, offset, linear


def sparse_projection(e, seed):
    """Replay IR and compare to a direct sum over all 1,200 chi rows.

    Recover each rotation by evaluating the reference linear layer on
    single-bit basis vectors. This avoids trusting a second copy of pi.
    """
    rng = Random(seed)
    values = [rng.getrandbits(192) for _ in range(41)]
    u, v, g = values[:20], values[20:40], values[40]
    g2 = mul(g, g)

    @cache
    def weight(t, i):
        if not t:
            assert i == 0
            return 1
        return mul(t[0] ^ (1 - (i & 1)), weight(t[1:], i >> 1))

    ub, vb = ([weight(tuple(q[:6]), i) for i in range(64)] for q in (u, v))
    rot = [total(mul(ub[(i + s) % 64], vb[i]) for i in range(64)) for s in range(64)]
    ur, vr = ([weight(tuple(q[13:18]), i) for i in range(32)] for q in (u, v))
    bits = [total(x for i, x in enumerate(ub) if rc >> i & 1) for rc in RC]
    common = [
        total(mul(ur[r], vr[r]) for r in range(24)),
        total(mul(ur[r], vr[r + 1 if r < 23 else 31]) for r in range(24)),
        total(ur[:24]),
        total(mul(ur[r], bits[r]) for r in range(24)),
    ]
    lanes = [weight(tuple(q[6:11]), i) for q in (u, v) for i in range(25, 30)]
    ops, c, m = extra_kernel()
    regs = [0, 1, *values, *lanes, *rot, *common]
    for op, i, j in ops:
        regs.append(mul(regs[i], regs[j]) if op else regs[i] ^ regs[j])

    terms = [[] for _ in range(25)]
    for src in range(25):
        for dst, mask in enumerate(linear([int(j == src) for j in range(25)])):
            terms[dst].extend((src, b) for b in range(64) if mask >> b & 1)
    const = variable = 0
    for pos in range(0, len(e.extra), 25):
        steps = e.extra[pos : pos + 25]
        prev = [weight(tuple(v[6:]), i) for i, _ in steps]
        bp = [total(mul(prev[j], rot[s]) for j, s in row) for row in terms]
        for j, (i, k) in enumerate(steps):
            y, x = divmod(j, 5)
            a = bp[5 * y + (x + 1) % 5]
            b = bp[5 * y + (x + 2) % 5]
            z = bp[j] ^ mul(weight(tuple(v[6:]), k), rot[0])
            gate = weight(tuple(u[6:]), i)
            variable ^= mul(gate, a ^ mul(g, b) ^ mul(g2, z))
            const ^= gate
            if not j:
                const ^= product([gate, g2, bits[(pos // 25) % 24]])
    assert (const, variable) == (regs[c], regs[m])


def encode(e, s, tape, fields):
    """Static plan only. No private values, sample statements or masks."""
    rounds = [
        ([i + k for k in range(25)], [j + k for k in range(25)], rc)
        for i, j, rc in e.transitions
    ]
    for i in range(0, len(e.extra), 25):
        src, dst = zip(*e.extra[i : i + 25], strict=True)
        rounds.append((src, dst, RC[(i // 25) % 24]))
    ops, c, m = extra_kernel()
    plan = {
        "format": "Pool5/S03/private-dummy/528/experiment1",
        "words": 16384,
        "maskAt": gap.MASK_AT,
        "maskWords": 260,
        "ordinaryAt": gap.ORDINARY,
        "publicMarker": ex.PUBLIC_MARKER,
        "ordinary": list(ordinary_rows(e, s)),
        "rho": RHO,
        "rounds": rounds,
        "ordinaryTape": tape.hex(),
        "ordinaryFields": fields,
        "extraKernel": {"ops": ops, "offset": c, "linear": m},
    }
    return json.dumps(plan, separators=(",", ":"))


def replay(encoded, e, s, rng):
    """Reconstruct the gate table from the static descriptor and two XOR shares."""
    plan = json.loads(encoded)
    n = plan["words"]
    buf = [x if i in e.used else rng.getrandbits(64) for i, x in enumerate(e.w)]
    share = [rng.getrandbits(64) for _ in range(n)]
    witness = raw([x ^ y for x, y in zip(buf, share, strict=True)] + share)
    assert len(witness) * 8 == 2**21
    both = words(witness)
    w = [x ^ y for x, y in zip(both[:n], both[n:], strict=True)]
    live = set()
    gates = [None] * n
    for src, dst, rc in plan["rounds"]:
        live.update(src + dst)
        b = linear([w[i] for i in src])
        for j, (i, k) in enumerate(zip(src, dst, strict=True)):
            y, x = divmod(j, 5)
            assert gates[i] is None
            gates[i] = (
                MASK ^ b[5 * y + (x + 1) % 5],
                b[5 * y + (x + 2) % 5],
                w[k] ^ b[j] ^ (rc if j == 0 else 0),
            )
    pub = public_words(s)
    for i, row in enumerate(plan["ordinary"], plan["ordinaryAt"]):
        assert gates[i] is None
        gates[i] = []
        for k, terms in row:
            live.update(w for w, _, _ in terms)
            index = k - plan["publicMarker"]
            if 0 <= index < len(pub):
                k = pub[index]
            gates[i].append(evaluate(w, (k, terms)))
    assert live == e.used
    assert live.isdisjoint(range(plan["maskAt"], plan["maskAt"] + plan["maskWords"]))
    assert all(a & b == c for a, b, c in (gate or (0, 0, 0) for gate in gates))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", type=Path, help="write a new static public gate plan")
    args = parser.parse_args()
    plan = Reference()
    rng = Random(1216)
    cases = [
        (17, 739),
        (0, 1),
        (2**32 - 1, 2**128 - 1),
        (0x1B1B1B1B, 739),
        (0xE4E4E4E4, 739),
    ]
    template = None
    for i, (idx, amount) in enumerate(cases):
        orig = gap.baseline(plan, idx, amount)
        burns, events = set(), set()
        for j in range(2):
            salt = rng.randbytes(24)
            sample = plan.wallet(orig, salt)
            e = Private().build_private(orig, sample, salt)
            assert e.check()
            assert sample.burns[0] == orig.burns[0]
            assert (
                sample.public[:12] + sample.public[16:]
                == orig.public[:12] + orig.public[16:]
            )
            burns.add(sample.burns[1])
            events.add(gap.compact_event(sample, e))
            if template is None:
                template = descriptor(e, sample)
                tape, fields, ops = compile_ordinary(template)
                print(
                    "ordinary tape bytes, instructions and products",
                    len(tape),
                    len(ops),
                    sum(op for op, _, _ in ops),
                )
                encoded = encode(e, sample, tape, fields)
                extra, _, _ = extra_kernel()
                print(
                    "additional regular IR ops, products",
                    len(extra),
                    sum(x[0] for x in extra),
                )
            assert descriptor(e, sample) == template
            assert encode(e, sample, tape, fields) == encoded
            replay(encoded, e, sample, rng)
            if not i:
                with patch.object(gap, "public_words", public_words):
                    gap.check_projection(sample, e, tape, fields, j)
                sparse_projection(e, j)
            for at in [
                16160,
                16164,
                16168,
                16171,
                16172,
                16173,
                addr(19, 12),
                addr(21, 0),
                sparse(0, 0, 0),
                sparse(0, 24, 24),
                sparse(1, 12, 11),
                sparse(1, 24, 0),
            ]:
                e.w[at] ^= 1
                assert not e.check()
                e.w[at] ^= 1
            # Recompute every hash with another salt, keeping the original
            # public request fixed. The old nullifier must no longer pass.
            assert not Private().build_private(orig, sample, rng.randbytes(24)).check()
        assert len(burns) == len(events) == 2
    if args.emit:
        with args.emit.open("x") as target:
            target.write(encoded)
    print("public descriptor bytes", len(encoded))
    print(2 * len(cases), "S03 and specialized traces matched; two Poly192 points")
    print(
        "rounds, ordinary rows, active witness words",
        len(e.transitions) + len(e.extra) // 25,
        len(e.rows),
        len(e.used),
    )


if __name__ == "__main__":
    main()
