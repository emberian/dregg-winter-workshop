"""Exact post-readout boost menus for the fixed 72 Bonsai heads.

Run locally at the private capture from docs/notes/cox-decision.md:
    python3 -B scripts/epoch27/decision_menu.py <capture
No arguments, third-party dependencies, weights or raw output are needed.
Use --test for the synthetic controls alone.

An integer tick is 2^-43 logits. We check lossless conversion of every
binary32 input. Boosts are exact multiples of this tick, with NO subsequent
float rounding. Each query boosts one token at one recorded prefix. No
modified answer is fed back into the model. See DecisionInterface.lean.

The sparse payload counts an 18-bit winner. At positive budget add an
18-bit challenger count, then (18-bit ID, threshold minus one) pairs in
increasing ID order. The threshold ranges from one to B ticks inclusive.
The exact gap is threshold minus [ID > winner]. Unlisted tokens have
clipped threshold B+1. Budget, scale, dimensions and prefix order are
agreed. Ignore padding, framing, authentication and evidence. This size
is neither a lower bound nor the cost of finding or proving the entries.
"""

import hashlib
import itertools
import json
import math
import statistics
import struct
import sys
from bisect import bisect_left

ROWS, VOCAB, HIDDEN = 72, 248320, 5120
# sha256 of the concatenated little-endian u32 serial arrays in
# docs/notes/epoch27-teacher-exact.json, in record order.
WINNERS = "d28cc60eaac9d9822b4a40a77b71e539569ff574ec7e84c95a8551c004b0c7c0"
UNIT = 1 << 43
BUDGETS = (0, *(1 << p for p in range(39, 50)))


def ticks(x):
    value = x * UNIT
    if not value.is_integer():
        raise ValueError("nonfinite or inexact input")
    return int(value)


def threshold(best, winner, value, i):
    return best - value + (i > winner)


def payload_bits(budget, challengers):
    width = (VOCAB - 1).bit_length()
    if budget == 0:
        assert not challengers
        return ROWS * width
    return 2 * ROWS * width + challengers * (width + (budget - 1).bit_length())


def controls():
    assert ticks(-0.0) == ticks(0.0) == 0
    assert ticks(-0.25) == -UNIT // 4
    for x in (2.0**-44, math.nan, math.inf):
        try:
            ticks(x)
        except ValueError:
            continue
        else:
            raise AssertionError("invalid score admitted")
    # Exhaustive tiny heads, including exact ties and both ID orders.
    cases = 0
    for scores in itertools.product(range(-2, 3), repeat=3):
        w = scores.index(max(scores))
        for i, z in enumerate(scores):
            t = threshold(scores[w], w, z, i)
            assert (t == 0) == (i == w)
            for b in range(6):
                clipped = min(t, b + 1)
                for k in range(b + 1):
                    boosted = list(scores)
                    boosted[i] += k
                    assert (i if clipped <= k else w) == boosted.index(max(boosted))
                    cases += 1
    return cases


def summarize(f):
    winner_hash = hashlib.sha256()
    counts = [[] for _ in BUDGETS]
    corrections = [0 for _ in BUDGETS]
    logits = struct.Struct(f"<{VOCAB}f")
    for _ in range(ROWS):
        claim = f.read(4)
        winner_hash.update(claim)
        (w,) = struct.unpack("<I", claim)
        f.read(4 + HIDDEN * 2)  # activation scale and i16 hidden vector
        y = logits.unpack(f.read(logits.size))
        if y.index(max(y)) != w:
            raise ValueError("wrong base winner")
        best = ticks(y[w])
        bins = [0 for _ in BUDGETS]
        for i, x in enumerate(y):
            z = ticks(x)
            t = threshold(best, w, z, i)
            # Independently test both sides of the exact switching point.
            assert (t == 0) == (i == w)
            assert (z + t, -i) >= (best, -w)
            if i == w:
                continue
            assert (z + t - 1, -i) < (best, -w)
            j = bisect_left(BUDGETS, t)
            if j == len(bins):
                raise ValueError("fixture exceeds largest measured budget")
            bins[j] += 1
            corrections[j] += i > w
        for group, count in zip(counts, itertools.accumulate(bins)):
            group.append(count)
    if f.read(1) or winner_hash.hexdigest() != WINNERS:
        raise ValueError("wrong length or teacher trajectory")
    rows = []
    for b, group, ties in zip(BUDGETS, counts, itertools.accumulate(corrections)):
        rows.append(
            {
                "budget_logits": b / UNIT,
                "challengers": sum(group),
                "draws_with_challenger": sum(v > 0 for v in group),
                "median": statistics.median(group),
                "max": max(group),
                "higher_id_strict_crossings": ties,
                "sparse_payload_bits": payload_bits(b, sum(group)),
            }
        )
    return {
        "source": "Fixed portable heads in epoch27-teacher-exact.json record order",
        "draws": ROWS,
        "vocab": VOCAB,
        "raw_fp32_bits": ROWS * VOCAB * 32,
        "ticks_per_logit": UNIT,
        "operation": "Exact integer boost after lossless conversion of binary32. No rerounding or feedback.",
        "challengers": "Excludes winners. Higher IDs require one extra tick to break the tie.",
        "encoding": "18-bit winner. If budget is positive, 18-bit count and pairs of 18-bit ID with ceil(log2(budget in ticks)) bits for threshold minus one. Excludes metadata and evidence.",
        "tiny_queries": controls(),
        "budgets": rows,
    }


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    if sys.argv[1:] == ["--test"]:
        print("tiny queries checked", controls())
    elif len(sys.argv) == 1:
        print(json.dumps(summarize(sys.stdin.buffer), indent=2))
    else:
        raise SystemExit("usage: decision_menu.py [--test]")
