"""Compile the receiver's fixed Exit2 ordinary wiring into a Lean tape."""

import json
import struct
from collections import defaultdict
from functools import reduce
from operator import xor
from pathlib import Path
from unittest.mock import patch

import row_program as ir
from p3_native_air import hash256
from p3_native_ordinary import REG_BASE, factor, scheduled
from row_word_opt import const_map, linear_forms

ORDINARY_START = 15_360
PUBLIC_MARKER = 0xEEEE_0000_0000_0000
PUBLIC_WORDS = 21
FULL_WORD = (1 << 64) - 1


def descriptor(plan_path):
    rows = json.loads(Path(plan_path).read_bytes())
    if not 0 < len(rows) <= (1 << 14) - ORDINARY_START:
        raise ValueError("ordinary Exit2 rows exceed the address space")
    constants, matrix = defaultdict(list), defaultdict(list)
    # All ordinary gate addresses have prefix 1111. Index the remaining
    # ten coordinates locally, then multiply both results by that prefix.
    assert ORDINARY_START == 15 << 10
    for i, row in enumerate(rows):
        if len(row) != 3:
            raise ValueError("expected three affine sides")
        for side, (constant, terms) in enumerate(row):
            if not 0 <= constant <= FULL_WORD:
                raise ValueError("constant outside packed word")
            if constant:
                constants[side, constant].append(i)
            remaining = set()
            for word, tag, arg in terms:
                if not 0 <= word < (1 << 14) or (tag, arg) not in ((0, 0), (3, 63)):
                    raise ValueError("unsupported Exit2 address or bit map")
                entry = (word, tag, arg)
                remaining.symmetric_difference_update((entry,))
            for word, tag, arg in sorted(remaining):
                matrix[side, tag, arg].append((i, word))
    return constants, matrix


def circuit(constants, matrix, gate_split, witness_split):
    with patch.multiple(ir, create=True, inputs=[], ops=[], memo={}, zero=None, one=None):
        n = 2 + 41 + PUBLIC_WORDS
        ir.inputs = list(range(n))
        inputs = list(map(ir.Node, ir.inputs))
        ir.zero, ir.one = inputs[:2]
        u, v, gamma, public = inputs[2:22], inputs[22:42], inputs[42], inputs[43:]
        bits = ir.eq(u[:6])
        constant, variable = factor_wiring(
            u, v, gamma, public, constants, matrix, gate_split, witness_split
        )
        return n, ir.ops, bits, constant, variable


def factor_wiring(u, v, gamma, public, constants, matrix, a, b):
    prefix = ir.prod(u[16:20])
    r, s = u[6:16], v[6:]
    hi_r, lo_r = ir.eq(r[a:]), ir.eq(r[:a])
    fixed, dynamic = {}, [ir.zero] * 3
    for (side, k), rows in sorted(constants.items()):
        if PUBLIC_MARKER <= k < PUBLIC_MARKER + PUBLIC_WORDS:
            selector = ir.total(hi_r[i >> a] * lo_r[i & ((1 << a) - 1)] for i in rows)
            dynamic[side] ^= public[k - PUBLIC_MARKER] * selector
        else:
            fixed[side, k] = rows
    c = const_map(fixed, u[:6], r, hi_r, a, gamma)
    c ^= dynamic[0] ^ gamma * (dynamic[1] ^ gamma * dynamic[2])

    pairs, ranked = factor(matrix, a, b)
    hi_s_low = ir.eq(s[b:9])
    hi_s_high = ir.eq(s[9:])
    mask = (1 << (9 - b)) - 1

    def high(i, j):
        return hi_r[i] * (hi_s_high[j >> (9 - b)] * hi_s_low[j & mask])

    low = ir.eq(s[:3] + r[:3])
    middle = ir.eq(s[3:b] + r[3:a])
    upper = [
        ir.total(high(i, j) for i, j in hs) * ir.total(middle[m] for m in ms)
        for hs, ms in pairs
    ]
    x = linear_forms(low, [x for _, x, _ in ranked])
    y = linear_forms(upper, [y for _, _, y in ranked])
    groups = defaultdict(lambda: ir.zero)
    for (key, _, _), left, right in zip(ranked, x, y, strict=True):
        groups[key] ^= left * right
    bit_maps = {
        (0, 0): ir.match(u[:6], v[:6]),
        (3, 63): ir.prod(v[:6]),
    }
    output = [ir.zero] * 3
    for (side, tag, arg), value in groups.items():
        output[side] ^= bit_maps[tag, arg] * value
    return prefix * c, prefix * (output[0] ^ gamma * (output[1] ^ gamma * output[2]))


def program(constants, matrix, a=5, b=6):
    n, source, bits, c, m = circuit(constants, matrix, a, b)
    needed = set(bits + [c, m])
    keep = []
    for dst, (op, x, y) in reversed(list(enumerate(source, n))):
        if dst in needed:
            needed.update((x, y))
            keep.append((dst, op, x, y))
    rename = {i: i for i in range(n)}
    ops = []
    for dst, op, x, y in reversed(keep):
        rename[dst] = len(rename)
        ops.append((op, rename[x], rename[y]))
    bits = [rename[i] for i in bits]
    if len(ops) + n + REG_BASE >= 32768:
        raise ValueError("Exit2 ordinary register overflow")
    if bits != list(range(bits[0], bits[0] + 32)) + list(range(bits[32], bits[32] + 32)):
        raise ValueError("Exit2 bit-weight prefix layout changed")
    code = b"".join(
        struct.pack(">I", (op << 31) | (left << 16) | right)
        for op, left, right in ops
    )
    slots = len(ops) + n
    tape, c, m = scheduled(code, n, bits, rename[c], rename[m])
    return tape, [n, 4 * (max(bits) + 1 - n), slots, bits[0], bits[32], c, m], ops


def schedule(plan_path, book_address):
    tape, fields, _ = program(*descriptor(plan_path))
    # The book returns 32-byte words with one store per word. Allow for
    # 37 runtime bytes per word and space for the exact-length checks.
    if ((len(tape) + 31) // 32) * 37 + 64 > 24576:
        raise ValueError("Exit2 ordinary book exceeds the deployment limit")
    if (REG_BASE + fields[2]) * 32 > 0x30000:
        raise ValueError("Exit2 ordinary registers overlap the tape buffer")
    if (REG_BASE + max(fields[3:5]) + 32) * 32 > 0x5000:
        raise ValueError("Exit2 public projection overwrites live registers")
    digest = int.from_bytes(hash256(tape), "big")
    words = [
        int.from_bytes(tape[i : i + 32].ljust(32, b"\0"), "big")
        for i in range(0, len(tape), 32)
    ]
    params = ", ".join(map(str, [len(tape), digest, *fields]))
    return (
        f"P3NativeOrdinary.book {len(tape)} {words}",
        f"P3ExitOrdinary.prog {book_address} ⟨{params}⟩",
    )
