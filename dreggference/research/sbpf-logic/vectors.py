"""Emit one input per feasible path plus unsigned-time boundary cases for both VMs."""
from pathlib import Path
import sys
import z3 as z

from capture import fixtures
from lift import State, run, word


def packed(order, native, steps, result):
    # Separate executable specification of the decoded record and branch.
    expected, expiry = order[48:80], int.from_bytes(order[80:88], "little")
    intent, payer = native[:32], native[32:64]
    ts, payee, kind = int.from_bytes(native[64:72], "little"), native[72:92], native[92]
    good = (intent == expected and any(payer) and
            ((kind == 1 and ts <= expiry and any(payee)) or
             (kind == 2 and ts > expiry and not any(payee))))
    if good != result:
        raise ValueError("decision mismatch")
    record = b"JSP2REV1" + intent + bytes([kind]) + ts.to_bytes(8, "big") + payer + payee
    return order + native + record + bytes([result, steps])


def vectors():
    order, native = z.BitVec("order", 88 * 8), z.BitVec("outcome", 93 * 8)
    s = State({1: word(8), 2: word(96)})
    s.put(8, order)
    s.put(96, native)
    for _, end in run("accepts", s):
        solver = z.Solver()
        solver.add(end.path)
        if solver.check() != z.sat:
            raise ValueError("infeasible path")
        m = solver.model()
        yield packed(m.eval(order).as_long().to_bytes(88, "little"),
                     m.eval(native).as_long().to_bytes(93, "little"),
                     end.steps, m.eval(end.reg[0]).as_long())
    for expiry, time, kind in [
        (11, 11, 1), (11, 12, 1), (11, 11, 2), (11, 12, 2),
        (2**63 - 1, 2**63, 2), (2**64 - 1, 2**64 - 1, 1),
        (0x123456789abcdef, 0x123456789abcdef, 1),
    ]:
        intent = bytes(range(32))
        order = bytes(48) + intent + expiry.to_bytes(8, "little")
        native = (intent + bytes(range(32, 64)) + time.to_bytes(8, "little")
                  + (bytes(range(64, 84)) if kind == 1 else bytes(20)) + bytes([kind]))
        s = State({1: word(8), 2: word(96)})
        s.put(8, z.BitVecVal(int.from_bytes(order, "little"), 8 * len(order)))
        s.put(96, z.BitVecVal(int.from_bytes(native, "little"), 8 * len(native)))
        [(_, end)] = run("accepts", s)
        yield packed(order, native, end.steps, end.reg[0].as_long())


if __name__ == "__main__":
    target = Path(sys.argv[1])
    for name in ("accepts", "encode"):
        (target / name).write_bytes(fixtures()[name])
    (target / "vectors").write_bytes(b"".join(vectors()))
