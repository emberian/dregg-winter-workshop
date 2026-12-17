"""Public verification of a hidden reranker on two 64-decision Bonsai traces.

Run with no arguments for the public numerical subset, or supply two
independent pairs of provider and replay --features files (v1 then v2).
Variable-time research prototype. Reproducible fixture signs are public.
"""
import argparse
import json
from fractions import Fraction
from itertools import product
import struct
import sys
from hashlib import sha256
from pathlib import Path
from secrets import randbelow, token_bytes
from statistics import median
from time import perf_counter

import observable_budget as obs
from adapter_check import signs

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import hidden_linear as g

DOMAIN = b"syndropil/prefix-or/1/colmaxnorm7/chunk8/128/15/floor/gap>2R"
MODEL = bytes.fromhex("e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431")
PROMPT = struct.pack("<7I", 72240, 279, 21388, 314, 7478, 10482, 13)
G = g.generator(DOMAIN + b"/bit")
N = 128


def digest(*parts):
    return g._digest(DOMAIN, *parts)[:32]


def sample():
    return randbelow(g.Q)


def challenge(context, points, announcements):
    return g.challenge(DOMAIN, context, g.scalar(len(points)), *points, *announcements)


def disjoin(context, points, which, witness):
    """Prove knowledge of a discrete log to H for one of the given points."""
    if g.mul(witness, g.H) != points[which]:
        raise ValueError("incorrect witness")
    cs, zs, announcements = [], [], []
    k = sample()
    for i, point in enumerate(points):
        c, z = sample(), sample()
        a = g.sub(g.mul(z, g.H), g.mul(c, point))
        if i == which:
            c, a = 0, g.mul(k, g.H)
        cs.append(c)
        zs.append(z)
        announcements.append(a)
    cs[which] = (challenge(context, points, announcements) - sum(cs)) % g.Q
    zs[which] = (k + cs[which] * witness) % g.Q
    return b"".join(map(g.scalar, cs + zs))


def check(context, points, proof):
    n = len(points)
    if not n or type(proof) is not bytes or len(proof) != 64 * n:
        return False
    words = [int.from_bytes(proof[i:i+32], "little") for i in range(0, len(proof), 32)]
    if max(words) >= g.Q:
        return False
    cs, zs = words[:n], words[n:]
    a = [g.sub(g.mul(z, g.H), g.mul(c, p)) for p, c, z in zip(points, cs, zs, strict=True)]
    return sum(cs) % g.Q == challenge(context, points, a)


def enroll(bits):
    if len(bits) != N or max(bits) > 1:
        raise ValueError("expected 128 bits")
    blinds = tuple(sample() for _ in bits)
    points = [g.add(g.mul(r, g.H), g.mul(b, G)) for b, r in zip(bits, blinds, strict=True)]
    pin = digest(b"release", *points)
    proofs = [disjoin(digest(b"bit", pin, bytes([i])), [p, g.sub(p, G)], bits[i], blinds[i])
              for i, p in enumerate(points)]
    return pin, b"".join(points + proofs), blinds


def register(pin, packet):
    if len(packet) != N * 160:
        return None
    points = tuple(packet[32*i:32*(i+1)] for i in range(N))
    if digest(b"release", *points) != pin or not all(map(g.valid, points)):
        return None
    for i, p in enumerate(points):
        off = 32*N + 128*i
        if not check(digest(b"bit", pin, bytes([i])), [p, g.sub(p, G)], packet[off:off+128]):
            return None
    return points


def features(raw, prompt=None):
    """Buyer supplies independent replay of the answer, never provider input."""
    if len(raw) != 64 * 644:
        raise ValueError("feature file length")
    rows = []
    for row in struct.iter_unpack("<128b129I", raw):
        ids = row[128:256]
        if len(set(ids)) != 128 or row[-1] not in ids:
            raise ValueError("candidate list")
        rows.append([row[-1], ids.index(row[-1]), *row[:128]])
    if prompt is None:
        return digest(b"full", raw), rows
    if not (1 <= len(prompt) <= 64 and all(type(t) is int and 0 <= t < 248320 for t in prompt)):
        raise ValueError("invalid public prompt")
    return digest(b"full", raw), rows, struct.pack(f"<{len(prompt)}I", *prompt)


def covers(row, prefix, refine):
    if row.finite_accepts(prefix):
        return True
    if not refine:
        return False
    # A sign whose value or next value is always zero cannot influence
    # an iterate or its residual. Exhaust up to four remaining live signs.
    free = [i for i in range(len(prefix), N) if row.cap[i] and row.cap[(i+1) % N]]
    if len(free) > 4:
        return False
    for tail in product((-1, 1), repeat=len(free)):
        word = list(prefix) + [-1] * (N - len(prefix))
        for i, v in zip(free, tail, strict=True):
            word[i] = v
        winner, gap, radius = row.literal(word)
        if winner != row.rank or gap <= 2 * radius:
            return False
    return True


def extensions(rows, prefix, depth, refine):
    """Subdivide after a continuous certificate until the finite test passes.

    Each successful child is a sufficient condition for all 64 decisions.
    Rejoin two complete siblings. The proof then needs neither next sign.
    """
    unresolved = [r for r in rows if not covers(r, prefix, refine)]
    if not unresolved:
        return [prefix]
    if not depth or len(prefix) >= 32:
        return []
    left = extensions(unresolved, prefix+(-1,), depth-1, refine)
    right = extensions(unresolved, prefix+(1,), depth-1, refine)
    if left == [prefix+(-1,)] and right == [prefix+(1,)]:
        return [prefix]
    return left + right


def statement(points, job, public, refine=False, depth=0, cap=0):
    if depth not in (0, 1, 2):
        raise ValueError("public subdivision budget")
    tag, table, prompt = (*public, PROMPT) if len(public) == 2 else public
    if len(job) != 32 or len(tag) != 32 or len(table) != 64:
        raise ValueError("block dimensions")
    rows = [obs.Decision(i, r, tuple(u)) for i, r, *u in table]
    # Fixed, public search budgets. Failure to find a cover proves nothing.
    # The endpoint search is only a proposal generator. Recheck each
    # retained prefix on ALL rows with the literal finite solver bounds.
    stack = [((), rows)]
    cases = []
    for _ in range(256):
        if not stack:
            break
        p, pending = stack.pop()
        remaining = []
        for row in pending:
            verdict = row.check(p)
            if verdict < 0:
                break
            if verdict == 0:
                remaining.append(row)
        else:
            if not remaining:
                cases.extend(extensions(rows, p, depth, refine))
            elif len(p) < 32:
                stack.extend((p+(s,), remaining) for s in (-1, 1))
    if not cases:
        return None
    if cap:
        if cap not in (1, 2):
            raise ValueError("public case cap")
        # Prefix sets are disjoint. A length-k prefix covers 2^(128-k)
        # assignments. Select using only public length and traversal order.
        cases = sorted(cases, key=len)[:cap]
    public_rows = b"".join(struct.pack("<IB128b", *row) for row in table)
    policy = bytes([refine, depth]) if depth else bytes([refine])
    if cap:
        policy = bytes([refine, depth, cap])
    ctx = digest(b"claim", policy, MODEL, prompt, digest(b"release", *points), job, tag, public_rows,
                 *(bytes(int(v > 0) for v in p) for p in cases))
    # Multiplicities are powers of two, not random projections. For any
    # enrolled bit vector the first k digits encode an integer < 2^k < Q.
    sums = [g.ZERO]
    for i in range(max(map(len, cases))):
        sums.append(g.add(sums[-1], g.mul(1 << i, points[i])))
    ys = [g.sub(sums[len(p)], g.mul(sum((v > 0) << i for i, v in enumerate(p)), G))
          for p in cases]
    return ctx, cases, ys


def prove(points, job, public, bits, blinds, refine=False, depth=0, cap=0):
    st = statement(points, job, public, refine, depth, cap)
    if st is None:
        return None
    ctx, cases, ys = st
    word = tuple(2*b - 1 for b in bits)
    matches = [word[:len(p)] == p for p in cases]
    if sum(matches) != 1:
        return None
    i = matches.index(True)
    blind = sum((1 << j) * blinds[j] for j in range(len(cases[i]))) % g.Q
    return disjoin(ctx, ys, i, blind)


def verify(registered, job, public, proof, refine=False, depth=0, cap=0):
    st = statement(registered, job, public, refine, depth, cap)
    return st is not None and check(st[0], st[2], proof)


def run(seed, files):
    subset = json.loads(obs.FIXTURE.read_text())[f"v{seed}_id_rank_features"]
    if files:
        a, b = files
        if a.samefile(b):
            raise ValueError("supply producer and independent verifier files")
        left, right = a.read_bytes(), b.read_bytes()
        assert sha256(right).hexdigest() == obs.PINS[seed-1]
        producer, buyer = features(left), features(right)
        assert producer == buyer and buyer[1] == subset
    else:
        producer = buyer = (digest(b"archive", bytes.fromhex(obs.PINS[seed-1])), subset)
    bits = signs(seed)
    t = perf_counter()
    pin, packet, blinds = enroll(bits)
    t1 = perf_counter()
    points = register(pin, packet)
    t2 = perf_counter()
    assert points is not None
    print("v", seed, "enroll bytes and issue/check ms", len(packet),
          round((t1-t)*1000, 2), round((t2-t1)*1000, 2))
    assert register(bytes(32), packet) is None
    assert register(pin, packet[:-1] + bytes([packet[-1] ^ 1])) is None
    job = token_bytes(32)
    _, cases, _ = statement(points, job, buyer)
    print("public prefix lengths", list(map(len, cases)))
    assert sorted(map(len, cases)) == ([8, 9] if seed == 1 else [13, 14])
    samples = []
    for _ in range(10):
        job = token_bytes(32)
        t = perf_counter()
        proof = prove(points, job, producer, bits, blinds)
        t1 = perf_counter()
        assert verify(points, job, buyer, proof)
        t2 = perf_counter()
        samples.append((1000*(t1-t), 1000*(t2-t1)))
    print("receipt bytes, median issue/check ms", len(proof),
          [round(median(col), 3) for col in zip(*samples[1:], strict=True)])
    assert not verify(points, bytes(32), buyer, proof)
    assert not verify(points, job, (bytes(32), subset), proof)
    assert not verify(points, job, (buyer[0], subset[::-1]), proof)
    changed = [row.copy() for row in subset]
    changed[-1][0] ^= 1
    assert not verify(points, job, (buyer[0], changed), proof)
    for bad in (proof[:-1], proof + b"0", g.Q.to_bytes(32, "little") + proof[32:],
                proof[:1] + bytes([proof[1] ^ 1]) + proof[2:]):
        assert not verify(points, job, buyer, bad)
    # Another enrolled release for the other certified branch gives a
    # proof with the same public shape but a different pin.
    other = next(p for p in cases if tuple(2*b-1 for b in bits[:len(p)]) != p)
    alt = bytes(int(v > 0) for v in other) + bits[len(other):]
    p2, packet2, r2 = enroll(alt)
    pts2 = register(p2, packet2)
    assert pts2 and not verify(pts2, job, buyer, proof)
    proof2 = prove(pts2, job, producer, alt, r2)
    assert len(proof2) == len(proof) and verify(pts2, job, buyer, proof2)
    for row in subset:
        obs.Decision(row[0], row[1], tuple(row[2:])).solver(tuple(2*b-1 for b in alt))
    # A valid release outside every certified branch cannot issue here.
    invalid = bytes([1-bits[0]]) + bits[1:]
    p3, packet3, r3 = enroll(invalid)
    pts3 = register(p3, packet3)
    assert pts3 and prove(pts3, job, producer, invalid, r3) is None
    # Exhibit a valid but uncertifiable hidden model for the two-branch
    # method, and admit it by a *public* fixed-budget refinement.
    _, extra, _ = statement(points, job, buyer, True)
    missing, = set(extra)-set(cases)
    outside = bytes(int(v > 0) for v in missing) + bits[len(missing):]
    for row in subset:
        obs.Decision(row[0], row[1], tuple(row[2:])).solver(tuple(2*b-1 for b in outside))
    p4, packet4, r4 = enroll(outside)
    pts4 = register(p4, packet4)
    assert pts4 and prove(pts4, job, producer, outside, r4) is None
    wider = prove(pts4, job, producer, outside, r4, True)
    assert len(wider) == 192 and verify(pts4, job, buyer, wider, True)
    assert not verify(pts4, job, buyer, wider)
    assert not verify(points, job, buyer, proof, True)
    # Denominators from the exact finite predicates in observable_budget.
    denominator = (Fraction(13,2048), Fraction(1843557,8589934592))[seed-1]
    for cover in [cases, extra]:
        ratio = sum(Fraction(1, 1 << len(p)) for p in cover) / denominator
        print("accepted fraction of finite solutions", ratio, float(ratio))
    print("registration, job, ordering, framing, alternate branches and incompleteness controls passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires enabled assertions")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--features", type=Path, nargs=4, metavar=("V1", "REPLAY1", "V2", "REPLAY2"))
    args = cli.parse_args()
    for version in (1, 2):
        run(version, args.features[2*version-2:2*version] if args.features else None)
