"""Evaluate the one-input Pool5 exit equations on a synthetic quarter trace.

Host relation experiment. The caller pins the public root, scope, nullifier,
asset, payout and destination. An eventual transcript must bind that entire
request. There is no proof, masking scheme or payment authorization here.
"""
import argparse
import struct
from pathlib import Path

from member_cut import read
from p3_native_trace import first
from p3_payment_shape import evaluate
from row_program import RC
from row_proposal import dense_round

# One input's 16 path compressions, both note blocks and three key/owner/NF calls.
PORTS = (*range(18), 42, 43, 44)
ZERO = 859


def plan():
    ports, rows = read()
    # The next input starts at word 400. Keep only the first input's equations.
    rows = rows[:970]
    ordinary = set(range(400)) | {ZERO}
    allowed = ordinary.union(*(state for p in PORTS for state in ports[p]))
    used = {i for row in rows for _, terms in row for i, _, _ in terms}
    if not used <= allowed:
        raise ValueError("exit references a removed column")
    return ports, rows


def check(words, public, ports, rows):
    if len(public) != 21 or not any(public[16:18]) or not any(public[18:]):
        raise ValueError("expected a positive payout and destination")
    # Scope, root and first nullifier are the first twelve public words.
    # The extracted byte-reversal gates map private amount to words 75,79.
    if list(words[:12]) != public[:12] or list(words[44:48]) != public[12:16]:
        raise ValueError("public input mismatch")
    if [words[75], words[79]] != public[16:18]:
        raise ValueError("full balance required")
    if words[48] or words[ZERO]:
        raise ValueError("real input and zero padding required")
    for row in rows:
        a, b, c = (evaluate(words, side) for side in row)
        if a & b != c:
            raise ValueError("input equation")
    for p in PORTS:
        states = ports[p]
        state = [words[i] for i in states[0]]
        for t in range(first(p), 24):
            state = dense_round(state, RC[t])
            if (t + 1) % 6 == 0:
                step = (t + 1 - first(p)) // 6
                if state != [words[i] for i in states[step]]:
                    raise ValueError("permutation equation")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("words", type=Path, help="withdraw/words.bin from p3_native_trace.py")
    cli.add_argument("--deps", type=Path, help="Inspect candidate WHIR schedules with warm native Plonky3 libraries")
    args = cli.parse_args()
    words = list(struct.unpack("<6176Q", args.words.read_bytes()))
    # The vault presents an ABI-padded address. This harness treats it as
    # public transcript data, independent of the private note.
    public = words[:12] + words[28:32] + words[34:36] + words[37:40]
    if words[36] or public[18] & 0xffffffff:
        raise ValueError("noncanonical address")
    ports, rows = plan()
    check(words, public, ports, rows)
    for i in (4, 8, 48, 50, 62, 68, 71, 80, 399, ZERO, *(ports[p][-1][0] for p in PORTS)):
        altered = words.copy()
        altered[i] ^= 1
        try:
            check(altered, public, ports, rows)
        except ValueError:
            continue
        raise AssertionError(f"unconstrained word {i}")
    rounds = sum(24 - first(p) for p in PORTS)
    states = (rounds + len(PORTS)) * 25
    # Ordinary slots, one explicit zero, one state per step including inputs.
    # Preserve aliases as copy equalities rather than free duplicate words.
    aliases = sum(i < 400 or i == ZERO for p in PORTS for state in ports[p] for i in state)
    all_ids = [i for p in PORTS for state in ports[p] for i in state if i >= 860]
    copies = aliases + len(all_ids) - len(set(all_ids))
    checks = rounds * 25 + len(rows) + copies + 18 + 2
    print(f"{rounds} rounds, {states + 401} witness words, {copies} copies, {checks} gate words")
    print(f"padded witness and gate log2 bits: {(states + 400).bit_length()+6}, {(checks-1).bit_length()+6}")
    print("real input accepted, altered public/input/hash controls refused")
    if args.deps:
        from p3_opening_next import Shape, schedule_rows
        if max(checks, states + 401) > 1 << 14:
            raise ValueError("candidate exceeds 20-bit table before sharing")
        for row in schedule_rows(args.deps.resolve(), exit_only=True):
            shape = Shape.parse(row)
            print(shape, "opened base and extension symbols", shape.symbols)


if __name__ == "__main__":
    main()
