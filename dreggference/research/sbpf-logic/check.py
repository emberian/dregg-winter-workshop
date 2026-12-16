"""Compare the lifted decision, byte stores and caller cuts with their reduced forms."""
import z3 as z

from capture import SLICES, TEXT, fixtures
from lift import State, concrete, octets, run, word


def check(name, claim):
    solver = z.Solver()
    solver.add(z.Not(claim))
    result = solver.check()
    if result != z.unsat:
        raise ValueError(f"{name}: {result} {solver.model() if result == z.sat else ''}")
    print(f"ok  {name}")


def sym(name, n):
    return z.BitVec(name, 8 * n)


def decision(expected, expiry, intent, payer, ts, payee, kind):
    return z.And(intent == expected, payer != 0,
                 z.Or(z.And(kind == 1, z.ULE(ts, expiry), payee != 0),
                      z.And(kind == 2, z.UGT(ts, expiry), payee == 0)))


def record(intent, payer, ts, payee, kind):
    # Internal values for opaque byte strings use byte 0 in the low bits.
    magic = z.BitVecVal(int.from_bytes(b"JSP2REV1", "little"), 64)
    return z.Concat(payee, payer, *octets(ts), kind, intent, magic)


def prove_leaves():
    expected, expiry = sym("expected", 32), sym("expiry", 8)
    fields = [sym(n, k) for n, k in
              [("intent", 32), ("payer", 32), ("ts", 8), ("payee", 20), ("kind", 1)]]
    order, outcome, out = 0x1000, 0x2000, 0x3000
    s = State({1: word(order), 2: word(outcome)})
    s.put(order + 48, expected)
    s.put(order + 80, expiry)
    s.put(outcome, z.Concat(*reversed(fields)))
    paths = list(run("accepts", s.fork(True)))
    predicate = decision(expected, expiry, *fields)
    check(f"accepts, {len(paths)} paths, {min(t.steps for _, t in paths)}.."
          f"{max(t.steps for _, t in paths)} instructions", z.And(
        z.Or([t.path for _, t in paths]),
        *[z.Implies(t.path, z.And(not t.writes, t.reg[0] == z.If(predicate, word(1), word(0))))
          for _, t in paths]))
    s.reg[1] = word(out)
    [(stop, t)] = run("encode", s)
    check(f"encode, {t.steps} instructions, 101 exact bytes",
          z.And(stop is None, t.writes == set(range(out, out + 101)),
                t.get(out, 101) == record(*fields)))


# Guest addresses are concrete disjoint regions. Missing reads raise KeyError.
FP, DATA, ACCOUNTS, PAYER, MARKER, PROGRAM = 0x2000, 0x4000, 0x5000, 0x6000, 0x7000, 0x8000
CLOCK = bytes.fromhex("06a7d51718c774c928566398691d5eb68b5eb8a39b4b6d5c73555b2100000000")


def args(s, *expected):
    for i, x in enumerate(expected, 1):
        if concrete(s.reg[i]) != x:
            raise ValueError(f"unexpected r{i} at call")


def prove_prepare():
    # Entry immediately after hashing terms. Earlier parser checks are premises.
    op, n, high, low = sym("op", 1), sym("length", 8), sym("amount_hi", 8), sym("amount_lo", 8)
    intent, payer, payee = sym("hash", 32), sym("payer", 32), sym("payee", 20)
    expiry, clock, rc = sym("deadline", 8), sym("clock", 40), sym("sys_rc", 8)
    ts = z.Extract(319, 256, clock)
    s = State({9: high, 10: word(FP)})
    for off, value in [(0xe60, intent), (0xc70, low), (0xc78, z.Concat(*octets(expiry))),
                       (0xc98, n), (0xc80, DATA), (0xcc8, z.ZeroExt(56, op)),
                       (0xca8, 0x9000), (0xcc0, ACCOUNTS), (0xc90, ACCOUNTS),
                       (0xcb8, 32), (0xca0, PROGRAM)]:
        s.put(FP - off, value)
    s.put(ACCOUNTS, PAYER)
    s.put(PAYER + 8, payer)
    s.put(DATA + 33 + 376 + 169, payee)

    def call(target, t):
        if target == 0x13c1b505:
            args(t, 0xb88, FP - 0xfd8, 0, 40)
            if fixtures()["clock_id"] != CLOCK:
                raise ValueError("wrong sysvar")
            t.put(FP - 0xfd8, clock)
            t.reg[0] = rc
        elif target == SLICES["accepts"][0]:
            args(t, FP - 0xd58, FP - 0xdd8)
            a, b = concrete(t.reg[1]), concrete(t.reg[2])
            good = decision(t.get(a + 48, 32), t.get(a + 80, 8),
                            t.get(b, 32), t.get(b + 32, 32), t.get(b + 64, 8),
                            t.get(b + 72, 20), t.get(b + 92, 1))
            t.reg[0] = z.If(good, word(1), word(0))
        else:
            raise ValueError(hex(target))

    create = TEXT + 0xd29a0
    leaves = list(run("prepare", s, calls=call,
                      stops=[create, TEXT + 0xd1de0, TEXT + 0xd21c0]))
    ok = []
    obligations = []
    for pc, t in leaves:
        if pc != create:
            continue
        ok.append(t.path)
        # SPECIALIZE the marker index here to 4. The proof of the gate
        # does not depend on that index. Other arities are checked later.
        args(t, FP - 0xcd8, PROGRAM, ACCOUNTS, ACCOUNTS + 32, FP - 0xfd8)
        seeds = FP - 0xfd8
        cond = z.And(t.get(FP, 8) == 2, t.get(FP + 8, 8) == 101, t.get(FP + 16, 8) == 101,
                     t.get(seeds, 8) == 0x1270, fixtures()["marker_seed"] == b"JSP2REV1",
                     t.get(seeds + 8, 8) == 8, t.get(seeds + 24, 8) == 32,
                     t.get(concrete(t.get(seeds + 16, 8)), 32) == intent,
                     t.get(FP - 0xdd8, 93) == z.Concat(
                         z.If(op == 30, z.BitVecVal(1, 8), z.BitVecVal(2, 8)),
                         z.If(op == 30, payee, z.BitVecVal(0, 160)), ts, payer, intent))
        obligations.append(z.Implies(t.path, cond))
    reduced = z.And(high == 0, rc == 0, ts >= 0, payer != 0,
                    z.Or(z.And(op == 30, n == 598, payee != 0, z.ULE(ts, expiry)),
                         z.And(op == 31, n == 409, z.UGT(ts, expiry))))
    check("settle_order to create_pda_funded, Clock, widths, high amount, seeds, native outcome",
          z.And(z.Or(ok) == reduced, *obligations))


def prove_guard():
    # New call frame. Assume the host supplies the result of PDA derivation.
    fp = FP + 4096
    signer, key, owner, length = sym("signer", 1), sym("key", 32), sym("owner", 32), sym("size", 8)
    derived, rc = sym("derived", 32), sym("find_rc", 8)
    s = State({i: word(v) for i, v in enumerate(
        [0, FP - 0xcd8, PROGRAM, ACCOUNTS, ACCOUNTS + 32, FP - 0xfd8])})
    s.reg[10] = word(fp)
    for addr, x in [(FP, 2), (FP + 8, 101), (FP + 16, 101), (ACCOUNTS, PAYER),
                    (ACCOUNTS + 32, MARKER), (PAYER + 1, signer),
                    (MARKER + 8, key), (MARKER + 40, owner), (MARKER + 80, length)]:
        s.put(addr, x)

    def find(target, t):
        if target != 0x48504a38:
            raise ValueError(hex(target))
        args(t, FP - 0xfd8, 2, PROGRAM, fp - 0xfc0, fp - 0xee8)
        t.put(fp - 0xfc0, derived)
        t.put(fp - 0xee8, sym("bump", 1))
        t.reg[0] = rc

    rent = TEXT + 0xcd2b8
    leaves = list(run("marker_guard", s, calls=find,
                      stops=[rent, TEXT + 0xcd2e8, TEXT + 0xcd2f0, TEXT + 0xcd308]))
    good = [t.path for pc, t in leaves if pc == rent]
    check("signer, PDA success, derived key, System owner, empty data before Rent",
          z.Or(good) == z.And(signer != 0, rc == 0, key == derived, owner == 0, length == 0))


def prove_publish():
    # Resume after successful branch-specific work. Marker now refers to its post-CPI image.
    borrow, length, native = sym("borrow", 1), sym("post_len", 8), sym("native", 93)
    s = State({10: word(FP)})
    s.put(FP - 0xc90, ACCOUNTS + 32)
    s.put(ACCOUNTS + 32, MARKER)
    s.put(MARKER, borrow)
    s.put(MARKER + 80, length)
    s.put(FP - 0xdd8, native)

    def encode(target, t):
        if target != SLICES["encode"][0]:
            raise ValueError(hex(target))
        args(t, FP - 0xfd8, FP - 0xdd8)
        frame = State({1: t.reg[1], 2: t.reg[2]}, t.mem)
        [(None_, out)] = run("encode", frame)
        t.writes.update(out.writes)

    copy = TEXT + 0xd2cc0
    paths = list(run("publish", s, calls=encode,
                     stops=[copy, TEXT + 0xd21c0, TEXT + 0xd2ce0]))
    [(pc, t)] = [(pc, t) for pc, t in paths if pc == copy]
    args(t, MARKER + 88, FP - 0xfd8, 101)

    def memcpy(target, state):
        if target != 0x717cc4a3:
            raise ValueError(hex(target))
        args(state, MARKER + 88, FP - 0xfd8, 101)

    [(None_, _)] = run("memcpy", State(t.reg.copy()), calls=memcpy)
    check("borrow and 101-byte marker size gate the exact memcpy", z.And(
        t.path == z.And(borrow == 255, length == 101),
        t.writes == {MARKER} | set(range(FP - 0xfd8, FP - 0xfd8 + 101)),
        t.get(MARKER, 1) == 0))


if __name__ == "__main__":
    prove_leaves()
    prove_prepare()
    prove_guard()
    prove_publish()
