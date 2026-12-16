"""Public relay for the joint DirectP3Lab wiring calculation.

The statements and prefixes suffice to compute a candidate certificate.
The payment contract independently reconstructs these exact inputs.
"""

import argparse
import json
import struct
import subprocess
import sys
from pathlib import Path
from unittest.mock import patch

import p3_native_regular as regular
import p3_verifier_cost as ops
from p3_batch_axis import relation, word
from p3_fold import pack
from p3_native_air import hash256, key
from p3_profile import PROFILES


def graph():
    # Trace only the input-independent control flow of the reference linear
    # map. XOR and multiplication are field operations, including at the
    # non-Boolean point produced by the child-axis reduction.
    tape, c, m, _ = relation()
    code = bytearray(tape)
    degree = [0, 0] + [1] * 90
    for (op,) in struct.iter_unpack(">I", tape):
        x, y = degree[(op >> 16) & 32767], degree[op & 32767]
        degree.append(x + y if op >> 31 else max(x, y))

    class Node:
        def __init__(self, index):
            self.index = index

        def __xor__(self, other):
            return emit(0, self, other)

        __rxor__ = __xor__

    def emit(product, a, b):
        x, y = (i.index if isinstance(i, Node) else i for i in (a, b))
        assert 0 <= x < 32768 and 0 <= y < 32768
        code.extend(struct.pack(">I", (product << 31) | (x << 16) | y))
        degree.append(degree[x] + degree[y] if product else max(degree[x], degree[y]))
        return Node(len(degree) - 1)

    def product(x, y):
        return emit(1, x, y)

    points = [Node(i) for i in range(2, 48)]
    with patch.object(regular, "mul", product), patch.object(ops, "mul", product):
        a, b = regular.eval(points[:22], points[22:45], points[45])
    C, M = (Node(c) ^ a).index, (Node(m) ^ b).index
    assert max(degree) <= 46
    # The aggregate map and version are bound separately from the solo map.
    digest = hash256(b"DWW/P3/joint/v1" + struct.pack(">II", C, M) + code)
    return bytes(code), C, M, digest


def prove(packets, vk, exe, *, salted=False):
    ir, c, m, digest = graph()
    n = len(packets)
    if n not in (8, 16):
        raise ValueError("eight or sixteen rows required")
    raw = bytearray()
    for stmt_hex, head_hex in packets:
        stmt = bytes.fromhex(stmt_hex)
        head = bytes.fromhex(head_hex)
        if len(stmt) != 352 or len(head) != 2840:
            raise ValueError("wrong public prefix size")
        raw.extend(stmt + head)
    basis = b"".join(word(pack(1 << i)) for i in range(192))
    driver = (
        struct.pack(">IIII", n, c, m, len(ir) // 4) + ir + basis + digest + vk + raw
    )
    cert = subprocess.run(
        [exe, "--joint-s03" if salted else "--joint"],
        input=driver, stdout=subprocess.PIPE, check=True
    ).stdout
    if len(cert) != n * 1520 + (n.bit_length() - 1) * 47 * 32:
        raise ValueError(
            "wrong certificate length, rebuild p3_batch_axis with --axis-deps"
        )
    return cert


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("rate", type=int, choices=(5, 8))
    cli.add_argument("prover", type=Path)
    cli.add_argument("--salted", action="store_true", help="Replay S03 child transcripts")
    args = cli.parse_args()
    vk = key(PROFILES[args.rate], True, salted=args.salted)
    print(prove(json.load(sys.stdin), vk, args.prover.resolve(), salted=args.salted).hex())
