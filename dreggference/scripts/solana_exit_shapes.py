"""Export verified Exit2 decisions and *separate* test oracles for p3-meter.

Input is a native replay from p3_exit.py. These fixtures only measure proof
transport, authenticated openings and folds. They never authorize a payout.
"""
import argparse
from pathlib import Path
from struct import pack

from p3_fold import domain_point, fold
from p3_transcript import strata

# depth, queries, fold bits, selector coordinates
THREE = ((19, 27, 4, 11), (18, 22, 3, 8), (17, 18, 3, 5))
TWO = ((18, 27, 5, 10), (18, 18, 4, 6))


def recording(trace, layout):
    """Read coins and positions from the host's recorded sponge squeezes."""
    draws = bytearray()
    indices = []

    def take(n, skip=0):
        nonlocal trace
        data = bytearray()
        while len(data) < skip + 24 * n:
            end = 4 + int.from_bytes(trace[:4], "little")
            if end + 32 > len(trace):
                raise ValueError("truncated sponge recording")
            data.extend(trace[end:end + 32][::-1])
            trace = trace[end + 32:]
        draws.extend(data[skip:skip + 24 * n])
        return iter(int.from_bytes(data[i:i + 8], "little") for i in range(0, skip, 8))

    take(9)
    take(1)
    take(1)
    for i, (depth, count, bits, _) in enumerate(layout):
        for _ in range(bits):
            take(1)
        more = i + 1 < len(layout)
        if more:
            take(1)
        samples = take(int(more), count * 8)
        indices.append([(j << k) | (next(samples) & ((1 << k) - 1))
                        for group, k in strata(count, depth) for j in range(group)])
    for _ in range(layout[-1][3]):
        take(1)
    if trace:
        raise ValueError("unused recording")
    return draws, indices


def siblings(indices, depth):
    layer = set(indices)
    total = 0
    for _ in range(depth):
        total += sum((i ^ 1) not in layer for i in layer)
        layer = {i >> 1 for i in layer}
    return total


def export(src, out):
    wire = (src / "wire.bin").read_bytes()
    layout = {3696: THREE, 4408: TWO}[len(wire)]
    data = (src / "request").read_bytes() + (src / "body.bin").read_bytes()
    if (src / "calldata.bin").exists() and (src / "calldata.bin").read_bytes() != data:
        raise ValueError("calldata mismatch")
    draws, indices = recording((src / "trace.bin").read_bytes(), layout)
    answers = bytearray()
    counts = []
    row = 168 + 2600 + len(wire) - 536 + 3624
    draw = 11
    for i, (depth, count, bits, variables) in enumerate(layout):
        width = 8 if i == 0 else 24
        coins = [int.from_bytes(draws[j*24:j*24+24], "little") for j in range(draw, draw + bits)]
        draw += bits + 2
        counts.append(siblings(indices[i], depth))
        for idx in indices[i]:
            end = row + (width << bits)
            values = [int.from_bytes(data[j:j+width], "little") for j in range(row, end, width)]
            answers.extend(fold(values, coins).to_bytes(24, "little"))
            for j in reversed(range(variables)):
                answers.extend(pack("<Q", domain_point(idx >> j)))
            row = end
    keys = b"".join(pack(">I", idx) for group in indices for idx in group)
    if row + 16 * len(keys) + 32 * sum(counts) != len(data):
        raise ValueError(f"unexpected decision length {len(data)}, siblings {counts}")
    out.mkdir()
    (out / "decision.bin").write_bytes(data)
    (out / "reference.bin").write_bytes(draws + keys + answers)
    (out / "profile.bin").write_bytes(pack("<BHH", len(layout), counts[0], counts[1] if len(layout)==3 else 0))
    print(len(layout), "trees", len(data), "decision bytes, siblings", counts,
          "intrinsic gas", 21000 + 16*len(data) - 12*data.count(0),
          "Osaka data floor", 21000 + 40*len(data) - 30*data.count(0))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("src", type=Path)
    cli.add_argument("out", type=Path)
    args = cli.parse_args()
    export(args.src, args.out)
