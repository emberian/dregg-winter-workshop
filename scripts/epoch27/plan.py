#!/usr/bin/env python3
"""Plan contiguous BSGS projection ranges for one Everyday80 epoch.

Each projection uses one key for the whole requested prefix. Charge one
key-switch upload and every live input coefficient against each session's
sample budget. No replay controls, retries or speculative rows are implicit.
This sizes a schedule under the estimator's assumption, not a security proof.
"""

import argparse
import json
from pathlib import Path

# stream_reinspire.rs: BsgsSubringConfig::everyday80 and KskUpload::wire_bytes.
N, FEATURES, Q_BITS = 2048, 32, 58
SLOTS = N // FEATURES
KSK = (8 + 4) * 9 * N
UPLOAD = (KSK * Q_BITS + 7) // 8
CAP = 1 << 24
BONSAI = tuple(
    shape for layer in range(64) for shape in (
        (5120, 14336 if layer % 4 == 3 else 16384),
        (6144, 5120), (5120, 34816), (17408, 5120),
    )
)


def read_index(path):
    """Read driver.rs rows of k followed by (GGUF offset, width) pairs."""
    shapes = []
    for i, line in enumerate(path.read_text().splitlines(), 1):
        fields = list(map(int, line.split()))
        if (len(fields) < 3 or len(fields) % 2 != 1 or fields[0] <= 0
                or min(fields[1::2]) < 0 or min(fields[2::2]) <= 0):
            raise ValueError(f"malformed matrix at line {i}")
        shapes.append((fields[0], sum(fields[2::2])))
    return tuple(shapes)


def key_ranges(widths, positions, cap=CAP):
    """Minimize key count, then peak coefficients. Ranges are half-open."""
    if not widths or min(widths) < 1 or not 1 <= positions <= SLOTS:
        raise ValueError("need positive widths and 1..64 positions")
    limit = (cap - KSK) // positions
    if max(widths) > limit:
        raise ValueError("one matrix exceeds budget; shorten the epoch")

    def split(bound):
        # With positive widths, taking the longest feasible prefix reaches
        # at least as far after each key as any other contiguous schedule.
        lo = used = 0
        for i, width in enumerate(widths):
            if used + width > bound:
                yield lo, i, used * positions + KSK
                lo = i
                used = 0
            used += width
        yield lo, len(widths), used * positions + KSK

    minimum = len(list(split(limit)))
    lo, hi = max(widths), min(limit, sum(widths))
    while lo < hi:
        mid = (lo + hi) // 2
        if len(list(split(mid))) == minimum:
            hi = mid
        else:
            lo = mid + 1
    return list(split(lo))


def plan(shapes, positions, cap=CAP):
    """Compare with fresh whole-model uploads on disjoint position ranges."""
    if any(n < 1 for _, n in shapes):
        raise ValueError("output widths must be positive")
    widths = [k for k, _ in shapes]
    ranges = key_ranges(widths, positions, cap)
    rows = min(SLOTS, (cap - KSK) // sum(widths))
    mask_bytes = sum((n + FEATURES - 1) // FEATURES * N * 8 for _, n in shapes)

    def cost(keys, passes):
        return dict(keys=keys, upload_bytes=UPLOAD * keys,
                    matrix_key_pairs=len(shapes) * passes,
                    generated_mask_bytes=mask_bytes * passes)

    rotations = (positions + rows - 1) // rows if rows else 0
    return dict(positions=positions, input_coefficients_per_row=sum(widths),
                projection_stop_exclusive=[stop for _, stop, _ in ranges],
                coefficients_per_key=[used for _, _, used in ranges],
                sharded=cost(len(ranges), 1), whole_model_rows_per_key=rows,
                rotating=cost(rotations, rotations) if rotations else None)


def check():
    """Cross-check all 64 counts and minimax loads by exhaustive last cuts."""
    widths = [k for k, _ in BONSAI]
    prefix = [0]
    for k in widths:
        prefix.append(prefix[-1] + k)
    # best[s][j] = smallest possible largest width for j matrices on s keys.
    best = [[0] + [float("inf")] * len(widths)]
    for rows in range(1, SLOTS + 1):
        shards = key_ranges(widths, rows)
        while len(best) <= len(shards):
            prev = best[-1]
            best.append([0] + [
                min(max(prev[i], prefix[j] - prefix[i]) for i in range(j))
                for j in range(1, len(prefix))
            ])
        count = len(shards)
        assert best[count][-1] * rows + KSK <= CAP < best[count - 1][-1] * rows + KSK
        assert best[count][-1] * rows + KSK == max(m for _, _, m in shards)
        assert [i for a, b, _ in shards for i in range(a, b)] == list(range(256))
        assert all(m == KSK + rows * (prefix[b] - prefix[a]) for a, b, m in shards)
    assert plan(BONSAI, 9)["projection_stop_exclusive"] == [128, 256]
    full = plan(BONSAI, 64)
    assert (full["sharded"]["keys"], full["rotating"]["keys"]) == (9, 10)
    assert full["sharded"]["generated_mask_bytes"] == 1_996_488_704
    assert plan([(5, 33), (4, 1), (2, 32)], 2, KSK + 10)["rotating"] is None
    assert key_ranges([5, 4], 2, KSK + 18) == [(0, 2, KSK + 18)]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=Path, help="driver index (default: 27B trunk)")
    parser.add_argument("--positions", type=int, choices=range(1, SLOTS + 1), metavar="R")
    parser.add_argument("--check", action="store_true", help="test planner and verify any supplied 27B index")
    args = parser.parse_args()
    try:
        model = read_index(args.index) if args.index else BONSAI
        if args.check:
            check()
            if model != BONSAI:
                raise ValueError("index differs from the expected 27B projection order")
        if args.positions is not None:
            print(json.dumps(plan(model, args.positions), indent=2))
        else:
            print("rows  shards  rotating  max_coefficients  generated_mask_bytes")
            for r in range(1, SLOTS + 1):
                p = plan(model, r)
                rot = p["rotating"]["keys"] if p["rotating"] else "-"
                print(f"{r:4} {p['sharded']['keys']:7} {rot:9} "
                      f"{max(p['coefficients_per_key']):17} {p['sharded']['generated_mask_bytes']:21}")
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
