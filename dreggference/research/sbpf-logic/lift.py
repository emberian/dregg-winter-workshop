"""Symbolic sBPF v3 slices. Concrete pointers, symbolic octets, finite acyclic paths."""
from dataclasses import dataclass, field
import struct

import z3 as z

from capture import SLICES, fixtures


def word(x):
    return z.BitVecVal(x, 64) if isinstance(x, int) else x


def concrete(x):
    return z.simplify(word(x)).as_long()


def octets(x):
    return [z.Extract(i + 7, i, x) for i in range(0, x.size(), 8)]


def little(bs):
    return z.Concat(*reversed(bs)) if len(bs) > 1 else bs[0]


@dataclass
class State:
    reg: dict = field(default_factory=dict)
    mem: dict = field(default_factory=dict)
    writes: set = field(default_factory=set)
    path: z.BoolRef = field(default_factory=lambda: z.BoolVal(True))
    steps: int = 0

    def fork(self, cond):
        return State(self.reg.copy(), self.mem.copy(), self.writes.copy(),
                     z.And(self.path, cond), self.steps)

    def put(self, addr, x):
        self.mem.update(enumerate(octets(word(x)), addr))

    def get(self, addr, n):
        return z.simplify(little([self.mem[i] for i in range(addr, addr + n)]))

    def store(self, addr, x, n):
        self.put(addr, z.Extract(n * 8 - 1, 0, word(x)))
        self.writes.update(range(addr, addr + n))


def run(name, state, *, calls=None, stops=(), code=None):
    """Yield (stop address or None at exit, state). Every external edge needs a label."""
    base, length = SLICES[name]
    if code is None:
        code = fixtures()[name]
    if len(code) != length:
        raise ValueError("wrong slice length")
    todo = [(base, state)]
    while todo:
        pc, s = todo.pop()
        r = s.reg
        while pc not in stops:
            if s.steps >= length // 8 or not base <= pc < base + length:
                raise ValueError(f"unexpected control flow at {pc:#x}")
            op, pair, off, k = struct.unpack_from("<BBhi", code, pc - base)
            d, a = pair & 15, pair >> 4
            s.steps += 1
            pc += 8
            if op in (0x71, 0x61, 0x79):
                n = {0x71: 1, 0x61: 4, 0x79: 8}[op]
                r[d] = z.ZeroExt(64 - 8 * n, s.get(concrete(r[a]) + off, n))
            elif op in (0x73, 0x63, 0x7b, 0x72, 0x62, 0x7a):
                n = {0x72: 1, 0x62: 4, 0x7a: 8}[op & ~1]
                s.store(concrete(r[d]) + off, r[a] if op & 1 else k, n)
            elif op == 0x18:
                pad, high = struct.unpack_from("<II", code, pc - base)
                if pad != 0:
                    raise ValueError("invalid second LDDW slot")
                r[d] = word((k & 0xffffffff) | (high << 32))
                pc += 8
            elif op in (0xb7, 0xbf):
                r[d] = word(k) if op == 0xb7 else r[a]
            elif op in (0x07, 0x0f):
                r[d] = r[d] + (word(k) if op == 0x07 else r[a])
            elif op == 0x57:
                r[d] = r[d] & word(k)
            elif op == 0xdc and k == 64:
                r[d] = z.Concat(*octets(r[d]))
            elif op == 0x05:
                pc += 8 * off
            elif op in (0x15, 0x55, 0x5d, 0xbd, 0x2d, 0xc5):
                x, y = r[d], (r[a] if op & 8 else word(k))
                test = {0x15: x == y, 0x55: x != y, 0x5d: x != y,
                        0xbd: z.ULE(x, y), 0x2d: z.UGT(x, y), 0xc5: x < y}[op]
                cond = z.simplify(test)
                if not z.is_false(cond):
                    todo.append((pc + 8 * off, s.fork(cond)))
                if z.is_true(cond):
                    break
                s.path = z.And(s.path, z.Not(cond))
            elif op == 0x85 and a in (0, 1) and calls:
                target = pc + 8 * k if a else k & 0xffffffff
                calls(target, s)
                for i in range(1, 6):
                    r.pop(i, None)  # no use of caller-saved arguments across a summary
            elif op == 0x95:
                yield None, s
                break
            else:
                raise ValueError(f"unhandled {op:#x} at {pc - 8:#x}")
        else:
            yield pc, s
