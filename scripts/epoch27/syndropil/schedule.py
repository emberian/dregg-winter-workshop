#!/usr/bin/env python3
"""64-draw FIFO capacity model. All input times in ms. No proof timings inferred."""
import argparse
import csv
from fractions import Fraction
from itertools import product
import json
from pathlib import Path

NOTES = Path(__file__).resolve().parents[3] / "docs/notes"
DRAWS = 64
WIDTHS = (1, 8, 64)
MIB = 1 << 20


def load(name):
    return json.loads((NOTES / name).read_text(), parse_float=Fraction)


def fixtures():
    native = load("epoch27-vulkan-replay.json")
    times, = (m["medians"] for m in native["measurements"] if m["draws"] == DRAWS)
    first = times["first_ms"]
    decode = (times["serial_ms"] - first) / (DRAWS - 1)
    frame = (65 * 5120 + 248320) * 4
    prefill = (len(native["prompt"]) - 1) * 64 * 5120 * 4
    for m in load("epoch27-vulkan-receipt.json")["measurements"]:
        assert frame * m["draws"] + prefill == m["layer_bytes"] + m["logit_bytes"]
    portable = load("trajectory-replay.json")
    trial, = (t for t in portable["differential_trials"] if t["draws"] == DRAWS)
    replays = {r["width"]: 1000 * r["elapsed_s"] for r in trial["runs_in_order"]
               if r["packed"] and r["compared"]}
    with (NOTES / "trajectory-precision.csv").open() as src:
        shapes = list(csv.DictReader(src))
    assert len(shapes) == 256
    dot_bytes = sum(2 * int(m["inputs"]) + 4 * int(m["outputs"]) for m in shapes)
    assert trial["rows"] == DRAWS + len(portable["prompt"]) - 1
    return first, decode, replays, dot_bytes, len(portable["prompt"]) - 1, frame, prefill


def schedule(blocks, first_block, period, proof, check, delay, slots, shared=False):
    """Reserve a slot before production. Release only after ordered acceptance.

    A separate nonblocking challenge delay follows sealing. One worker at each
    stage. Shared mode serializes generation and proving, proof first.
    """
    produced = proved = accepted = blocked = peak = 0
    releases = []
    for i in range(blocks):
        ready = proved if shared else produced
        start = max(ready, releases[i - slots] if i >= slots else 0)
        blocked += start - ready
        peak = max(peak, 1 + sum(t > start for t in releases))
        produced = start + (first_block if i == 0 else period)
        proved = max(proved, produced + delay) + proof
        accepted = max(accepted, proved) + check
        releases.append(accepted)
    # Cycle mean for this constant-time FIFO after prefill.
    interval = max(period + proof + delay if shared else max(period, proof),
                   check, (period + delay + proof + check) / slots)
    return releases[0], produced, accepted, blocked, peak, interval


def controls():
    # First block ready at 12, others cost 10. Equal rates need two slots.
    assert schedule(8, 12, 10, 10, 0, 0, 2) == (22, 82, 92, 0, 2, 10)
    assert schedule(8, 12, 10, 10, 0, 0, 1) == (22, 152, 162, 70, 1, 20)
    assert schedule(8, 12, 10, 10, 0, 0, 2, True) == (22, 152, 162, 0, 1, 20)
    # A finite queue moves excess waiting upstream.
    a = schedule(8, 12, 10, 20, 0, 0, 2)
    b = schedule(8, 12, 10, 20, 0, 0, 8)
    assert a[2] == b[2] == 172 and a[3] == 60 and b[3] == 0
    # Check and proof can overlap. A delay still consumes buffer capacity.
    assert schedule(8, 12, 10, 10, 10, 0, 3) == (32, 82, 102, 0, 3, 10)
    assert schedule(8, 12, 10, 8, 2, 2, 2)[-1] == 11
    # Check the asymptotic formula against event times over one slot rotation.
    for slots, shared, proof, check, delay in product(
        range(1, 5), (True, False), (0, 4, 10, 19), (0, 6, 10, 17), (0, 1, 12)
    ):
        args = (12, 10, proof, check, delay, slots, shared)
        before = schedule(64, *args)
        after = schedule(64 + slots, *args)
        assert abs(after[2] - before[2] - slots * before[-1]) < 1e-10


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--slots", type=int, default=2)
    parser.add_argument("--width", type=int, choices=WIDTHS)
    parser.add_argument("--proof-ms", type=Fraction, help="service per block, requires --width")
    parser.add_argument("--verify-ms", type=Fraction, default=0)
    parser.add_argument("--delay-ms", type=Fraction, default=0, help="seal to challenge")
    parser.add_argument("--shared", action="store_true", help="serialize generation and proof")
    args = parser.parse_args()
    if args.slots < 1 or min(args.proof_ms or 0, args.verify_ms, args.delay_ms) < 0:
        parser.error("need positive slots and nonnegative times")
    if args.proof_ms is not None and args.width is None:
        parser.error("supply --width for custom proof time")
    controls()
    first, decode, replays, dot_bytes, extra, frame, prefill = fixtures()
    print(f"Native 64 draws: first {float(first):.3f} ms, mean decode {float(decode):.3f} ms")
    print("Portable retention in MiB per block: first includes prompt")
    print(" T  boundaries  first   dots  first  packed_replay_s")
    widths = (args.width,) if args.width else WIDTHS
    for t in widths:
        sizes = [n * size / MIB for size in (65 * 5120 * 4, dot_bytes) for n in (t, t + extra)]
        print(f"{t:2}", *(f"{x:8.3f}" for x in sizes), f"{float(replays[t])/1000:10.3f}")
    print(f"Reserved MiB, up to {args.slots} slots and one prefill. Separate record formats.")
    print(" T  native   portable_boundaries  portable_dots  whole_request_challenge")
    for t in widths:
        n = min(args.slots * t, DRAWS)
        print(f"{t:2} {(n * frame + prefill)/MIB:8.3f} {(n+extra)*65*5120*4/MIB:14.3f}"
              f" {(n+extra)*dot_bytes/MIB:17.3f}", "fits" if n == DRAWS else "needs replay/spill")
    print("Schedule in ms, hypothetical service. 'replay' imports portable CPU durations only.")
    print(" T scenario   budget  service  first_ok last_gen  last_ok slot_wait peak period")
    for t in widths:
        blocks = DRAWS // t
        period = t * decode
        cases = {"budget": period, "replay": replays[t] / blocks}
        if args.proof_ms is not None:
            cases = {"custom": args.proof_ms}
        for label, work in cases.items():
            row = schedule(blocks, first + (t - 1) * decode, period, work,
                           args.verify_ms, args.delay_ms, args.slots, args.shared)
            print(f"{t:2} {label:7}", *(f"{float(x):8.2f}" for x in (period, work, *row[:4])),
                  f"{row[4]:3} {float(row[5]):8.2f}")


if __name__ == "__main__":
    main()
