"""Partial evaluator for single-frame, native vault calls.

A word is an int, an input name, or a tuple (op, *args). All memory ranges
are concrete. The semantics of a packed byte range are a sequence of slices
(expr, first byte, exclusive end), counted from the most significant byte.
"""

from dataclasses import dataclass, field, replace
from functools import cache

MOD = 1 << 256
BINARY = {0x01: "+", 0x10: "<", 0x11: ">", 0x14: "==", 0x16: "&", 0x1B: "<<", 0x1C: ">>"}
NEGATE = {"<": ">=", ">": "<=", "==": "!=", ">=": "<", "<=": ">", "!=": "=="}


def binary(op, x, y):
    if type(x) is int and type(y) is int:
        match op:
            case "+":
                return (x + y) % MOD
            case "&":
                return x & y
            case "<<":
                return (y << x) % MOD if x < 256 else 0
            case ">>":
                return y >> x if x < 256 else 0
            case "==":
                return int(x == y)
            case "!=":
                return int(x != y)
            case "<":
                return int(x < y)
            case ">":
                return int(x > y)
            case "<=":
                return int(x <= y)
            case ">=":
                return int(x >= y)
            case _:
                raise ValueError(op)
    if op == ">>" and type(x) is int:
        if isinstance(y, tuple) and y[0] == ">>" and type(y[1]) is int:
            x, y = x + y[1], y[2]
        if x >= 256:
            return 0
    if op == "&" and (x == 0 or y == 0):
        return 0
    return op, x, y


def iszero(x):
    if isinstance(x, tuple) and x[0] in NEGATE:
        return NEGATE[x[0]], x[1], x[2]
    return binary("==", x, 0)


def packed(parts, evaluate):
    return b"".join(evaluate(v).to_bytes(32, "big")[a:b] for v, a, b in parts)


def digest(parts, keccak):
    if all(type(v) is int for v, _, _ in parts):
        return keccak(packed(parts, int))
    return "keccak", parts


def concrete(x):
    if type(x) is not int:
        raise ValueError(f"need a static word, got {x}")
    return x


@dataclass
class Leaf:
    pcs: list
    writes: list
    logs: list
    output: tuple
    returned: bool


@dataclass
class Branch:
    pc: int
    cond: tuple
    taken: "Branch | Leaf"
    fallthrough: "Branch | Leaf"


def run(tree, inputs, keccak):
    """Evaluate the residual tree. Retain attempted writes even on REVERT."""

    @cache
    def ev(e):
        if isinstance(e, str):
            n = inputs[e]
            if not 0 <= n < MOD:
                raise ValueError("expected EVM word")
            return n
        if isinstance(e, int):
            return e
        if e[0] == "keccak":
            return keccak(packed(e[1], ev))
        return binary(e[0], ev(e[1]), ev(e[2]))

    while isinstance(tree, Branch):
        tree = tree.taken if ev(tree.cond) else tree.fallthrough
    writes = [(ev(k), ev(v)) for k, v in tree.writes]
    emitted = [([ev(t) for t in topics], packed(data, ev)) for topics, data in tree.logs]
    return tree, writes, emitted if tree.returned else [], packed(tree.output, ev)


@dataclass
class State:
    pc: int = 0
    pcs: list = field(default_factory=list)
    stack: list = field(default_factory=list)
    memory: dict = field(default_factory=dict)
    transient: dict = field(default_factory=dict)
    upper: dict = field(default_factory=dict)
    writes: list = field(default_factory=list)
    logs: list = field(default_factory=list)

    def fork(self):
        return replace(
            self,
            pcs=self.pcs.copy(),
            stack=self.stack.copy(),
            memory=self.memory.copy(),
            upper=self.upper.copy(),
            transient=self.transient.copy(),
            writes=self.writes.copy(),
            logs=self.logs.copy(),
        )

    def region(self, start, size):
        if concrete(start) + concrete(size) > 65536:
            raise ValueError("oversize memory region")
        parts = []
        for i in range(start, start + size):
            v, at = self.memory.get(i, (0, i % 32))
            if parts and parts[-1][0] == v and parts[-1][2] == at:
                parts[-1] = v, parts[-1][1], at + 1
            else:
                parts.append((v, at, at + 1))
        return tuple(parts)


def lift(code, calldata, args, store, keccak):
    """Extract both outcomes of each unresolved JUMPI, with fresh transient state."""
    destinations = set()
    pc = 0
    while pc < len(code):
        op = code[pc]
        if op == 0x5B:
            destinations.add(pc)
        pc += 1 + (op - 0x5F if 0x60 <= op <= 0x7F else 0)
    if pc != len(code):
        raise ValueError("truncated PUSH")
    if any(not 0 <= a <= len(calldata) - 32 for a in args):
        raise ValueError("argument outside calldata")

    budget = 50000

    def walk(s):
        nonlocal budget
        push, pop = s.stack.append, s.stack.pop
        while budget > 0:
            budget -= 1
            if len(s.stack) > 1024:
                raise ValueError("stack overflow")
            pc = s.pc
            s.pcs.append(pc)
            op = code[pc]
            s.pc += 1
            if 0x5F <= op <= 0x7F:
                s.pc += op - 0x5F
                push(int.from_bytes(code[pc + 1 : s.pc], "big"))
            elif op in BINARY:
                result = binary(BINARY[op], pop(), pop())
                # On a path where i < 2^n, i >> n vanishes. This is what
                # terminates a symbolic base-four carry after at most 16 rows.
                if (
                    isinstance(result, tuple)
                    and result[0] == ">>"
                    and type(result[1]) is int
                    and s.upper.get(result[2], MOD) <= 1 << result[1]
                ):
                    result = 0
                push(result)
            elif op == 0x15:
                push(iszero(pop()))
            elif op == 0x20:
                push(digest(s.region(pop(), pop()), keccak))
            elif op == 0x34:
                push("paid")
            elif op == 0x35:
                off = concrete(pop())
                overlap = [a for a in args if abs(off - a) < 32]
                if not overlap:
                    push(int.from_bytes(calldata[off : off + 32].ljust(32, b"\0"), "big"))
                elif overlap == [off]:
                    push(args[off])
                else:
                    raise ValueError("partial calldata argument")
            elif op == 0x36:
                push(len(calldata))
            elif op == 0x42:
                push("now")
            elif op == 0x51:
                parts = s.region(pop(), 32)
                if len(parts) != 1:
                    raise ValueError("composite MLOAD")
                push(parts[0][0])
            elif op == 0x52:
                off, v = concrete(pop()), pop()
                if off + 32 > 65536:
                    raise ValueError("oversize MSTORE")
                for i in range(32):
                    s.memory[off + i] = v, i
            elif op == 0x54:
                k = concrete(pop())
                staged = dict(s.writes)
                if any(type(key) is not int for key in staged):
                    raise ValueError("unresolved read-after-write alias")
                if k in staged:
                    push(staged[k])
                else:
                    push(store[k])
            elif op == 0x55:
                s.writes.append((pop(), pop()))
            elif op in (0x56, 0x57):
                dst = concrete(pop())
                cond = 1 if op == 0x56 else pop()
                if cond != 0:
                    if dst not in destinations:
                        raise ValueError("bad jump destination")
                    if type(cond) is not int:
                        jump = s.fork()
                        jump.pc = dst
                        if isinstance(cond, tuple) and cond[0] in ("<", ">=") and type(cond[2]) is int:
                            side = jump if cond[0] == "<" else s
                            side.upper[cond[1]] = cond[2]
                        return Branch(pc, cond, walk(jump), walk(s))
                    s.pc = dst
            elif op == 0x5B:
                pass
            elif op == 0x5C:
                push(s.transient.get(concrete(pop()), 0))
            elif op == 0x5D:
                k = concrete(pop())
                s.transient[k] = pop()
            elif 0xA0 <= op <= 0xA4:
                data = s.region(pop(), pop())
                s.logs.append(([pop() for _ in range(op - 0xA0)], data))
            elif op in (0xF3, 0xFD):
                return Leaf(s.pcs, s.writes, s.logs, s.region(pop(), pop()), op == 0xF3)
            else:
                raise ValueError(f"unsupported {op:#x} at {pc}")
        raise ValueError("lift exceeded instruction budget")

    return walk(State())
