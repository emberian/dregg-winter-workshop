#!/usr/bin/env python3
"""Network-only sensitivity for the epoch27 buyer's sequential worker RPCs.

Run python3 -B scripts/epoch27/latency.py --check. RTT is unloaded propagation.
Completion requires one request and response per remote matrix. No overlap,
setup, transport overhead, receipts, verification, compute or drafting time.
The 58-bit framing is a protocol count; epoch.rs uses the 64-bit pipe.
The placement and speculative cases are alternatives to the measured route.
Speculation assumes local drafts, full-width verification and exact rollback.
Rows rejected by the buyer still consume bandwidth and one-time slots.
"""

import argparse
import json
import math
from fractions import Fraction
from pathlib import Path

from plan import BONSAI, Q_BITS, read_index

MEASUREMENTS = Path(__file__).resolve().parents[2] / "docs/notes/epoch27.json"
TRACE = (5, 1, 1, 1, 1)
STAGES = ("mixer_input", "mixer_output", "gate_up", "down")
MIB = 1 << 20


def wire(matrix, rows, framing):
    k, n = matrix
    if framing == "buyer":
        return 2 + rows*k*4, rows*n*4
    if framing == "pipe":  # epoch.rs Remote::respond
        return 4 + rows * k * 8, rows * n * 8
    # BsgsSubring{BatchQuery,Response}::wire_bytes in stream_reinspire.rs
    return 32 + (rows * k * Q_BITS + 7) // 8, 12 + (rows * n * Q_BITS + 7) // 8


def cost(matrices, batches, framing, link):
    up = down = 0
    for rows in batches:
        for shape in matrices:
            a, b = wire(shape, rows, framing)
            up += a
            down += b
    rounds = len(matrices) * len(batches)
    rtt_ms, up_mbps, down_mbps = link
    propagation = rounds * rtt_ms / 1000
    serial = 8e-6 * (up / up_mbps + down / down_mbps)
    return dict(rounds=rounds, up_B=up, down_B=down, propagation_s=round(propagation, 9),
                serialization_s=round(serial, 9), network_s=round(propagation + serial, 9))


def ptq_bytes(shape):
    # fast_lm_head.rs PTQ1_0_BLOCK_BYTES / PTQ1_0_BLOCK_ELEMS.
    k, n = shape
    return (k // 128) * 28 * n


def placement(shapes, budget, framing, link):
    """Exact transport-only knapsack over complete projections, on one row.

    Local first-use time, memory expansion and multiply time need benchmarking.
    Return the selected indices as a bitset. Equal-shape ties prefer low indices.
    """
    unit = math.gcd(*(ptq_bytes(s) for s in shapes))
    capacity = min(budget, sum(map(ptq_bytes, shapes))) // unit
    # Integer tick costs avoid breaking placement ties by floating-point noise.
    rtt, up, down = (Fraction(str(v)) for v in link)
    prices = (rtt / 1000, 8 / (10**6 * up), 8 / (10**6 * down))
    ticks = math.lcm(*(p.denominator for p in prices))
    propagation, upload, download = [int(p * ticks) for p in prices]
    best = [(0, 0)] * (capacity + 1)
    for i, shape in enumerate(shapes):
        size = ptq_bytes(shape) // unit
        tx, rx = wire(shape, 1, framing)
        saving = propagation + upload * tx + download * rx
        for cap in range(capacity, size - 1, -1):
            old, mask = best[cap - size]
            if old + saving > best[cap][0]:
                best[cap] = old + saving, mask | (1 << i)
    return best[-1][1]


def validate_trace(shapes, obs):
    if tuple(shapes) != BONSAI:
        raise ValueError("GGUF index differs from the 64-layer projection order")
    link = (0, 1, 1)
    compact = cost(shapes, TRACE, "compact", link)
    pipe = cost(shapes, TRACE, "pipe", link)
    # Alternate-key last row on every matrix, then wrong-key fault on the last.
    extra = cost([*shapes, shapes[-1]], [1], "pipe", link)
    if [compact["up_B"], compact["down_B"]] != obs["logical_tx_rx"]:
        raise ValueError("logical byte totals disagree with epoch27")
    if [pipe[d] + extra[d] for d in ("up_B", "down_B")] != obs["ciphertext_pipe_incl_controls"]:
        raise ValueError("pipe bytes disagree with epoch27 including controls")


def model(shapes, framing, link, local_mib, width, emitted):
    runs = json.loads(MEASUREMENTS.read_text())
    validate_trace(shapes, runs["epoch"])
    obs = runs["buyer" if framing == "buyer" else "epoch"]
    if not all(math.isfinite(x) and x >= 0 for x in (*link, local_mib)) or min(link[1:]) == 0:
        raise ValueError("use finite, nonnegative RTT and budget, positive link rates")
    if emitted is not None and not 1 <= emitted <= width:
        raise ValueError("mean emitted must be in [1, width], including the bonus or correction")
    baseline = cost(shapes, [1], framing, link)
    block = cost(shapes, [width], framing, link)
    if baseline["network_s"] <= 0:
        raise ValueError("time below the model's nanosecond resolution")
    threshold = block["network_s"] / baseline["network_s"]
    spec = dict(rows_charged=width, pass_cost=block, must_emit_more_than=round(threshold, 5),
                best_s_per_token=round(block["network_s"] / width, 6))
    if emitted is not None:
        spec.update(mean_emitted=emitted, s_per_token=round(block["network_s"] / emitted, 6))
    mask = placement(shapes, int(Fraction(str(local_mib)) * MIB), framing, link)
    remote = [s for i, s in enumerate(shapes) if not mask >> i & 1]
    chosen = [s for i, s in enumerate(shapes) if mask >> i & 1]
    grouped = {name: [j for j in range(64) if mask >> (4*j + p) & 1]
               for p, name in enumerate(STAGES)}
    slack = obs["median_decode_s_net"] - baseline["serialization_s"]
    cut = cost(remote, [1], framing, link)
    return dict(
        assumption="Prepared worker, serial live traffic only. No compute or setup included.",
        framing=framing, rtt_ms=link[0], up_mbps=link[1], down_mbps=link[2],
        measured_local_median_decode_s=obs["median_decode_s_net"],
        rtt_ms_where_transport_alone_matches_local_median=(
            None if slack < 0 else round(1e3 * slack / len(shapes), 5)),
        warm_decode=baseline, five_row_prefill=cost(shapes, [5], framing, link),
        nine_position_trace=cost(shapes, TRACE, framing, link),
        speculative_trunk_with_local_drafter=spec,
        local_projection_scenario=dict(
            budget_mib=local_mib, raw_ptq_mib=sum(map(ptq_bytes, chosen))/MIB,
            local_macs_per_token=sum(k*n for k, n in chosen), local_layers=grouped,
            remaining_remote=cut, transport_s_saved=round(baseline["network_s"] - cut["network_s"], 6)))


def check():
    link = (20, 100, 100)
    validate_trace(BONSAI, json.loads(MEASUREMENTS.read_text())["epoch"])
    runs = json.loads(MEASUREMENTS.read_text())
    for path in ("buyer", "mixer"):
        shapes = [m for i,m in enumerate(BONSAI) if path == "buyer" or i%4 != 1]
        trial = cost(shapes, TRACE, "buyer", link)
        assert (trial["rounds"],trial["up_B"],trial["down_B"]) == (
            runs[path]["remote_calls"],runs[path]["sent_B"],runs[path]["received_B"])
    one = cost(BONSAI, [1], "compact", link)
    assert (one["rounds"], one["up_B"], one["down_B"]) == (256, 15687680, 28273664)
    raw = cost(BONSAI, TRACE, "pipe", link)
    assert (raw["rounds"], raw["up_B"], raw["down_B"]) == (1280, 155718656, 280756224)
    assert sum(map(ptq_bytes, BONSAI)) == 5075*MIB
    assert placement(BONSAI, 0, "compact", link) == 0
    assert placement(BONSAI, 420*MIB, "compact", link) == sum(1 << (4*j+1) for j in range(64))
    assert model(BONSAI, "compact", link, 420, 4, 3)[
        "speculative_trunk_with_local_drafter"]["s_per_token"] == 6.394976
    assert model(BONSAI, "pipe", (0, 20, 100), 5075, 8, 8)[
        "local_projection_scenario"]["remaining_remote"]["network_s"] == 0
    for fmt in ("pipe", "compact", "buyer"):
        sample = BONSAI[10:18]
        for mib in (13, 35, 77, 151):
            def score(bits):
                picked = [s for i, s in enumerate(sample) if bits >> i & 1]
                if sum(map(ptq_bytes, picked)) > mib*MIB:
                    return -1
                return cost(picked, [1], fmt, (3, 15, 250))["network_s"]
            actual = placement(sample, mib*MIB, fmt, (3, 15, 250))
            assert math.isclose(score(actual), max(map(score, range(1 << len(sample)))), abs_tol=1e-8)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--index", type=Path, help="optional index emitted by driver.rs")
    p.add_argument("--rtt-ms", type=float, default=20)
    p.add_argument("--up-mbps", type=float, default=100)
    p.add_argument("--down-mbps", type=float, default=100)
    p.add_argument("--framing", choices=("compact", "pipe", "buyer"), default="compact")
    p.add_argument("--local-mib", type=float, default=420, help="local raw trunk tensor budget")
    p.add_argument("--width", type=int, choices=range(2, 9), default=4, help="speculative verify width")
    p.add_argument("--mean-emitted", type=float, help="verified tokens produced per local-draft round")
    p.add_argument("--check", action="store_true", help="also check accounting and small optimal placements")
    args = p.parse_args()
    try:
        if args.check:
            check()
        shapes = read_index(args.index) if args.index else BONSAI
        result = model(shapes, args.framing, (args.rtt_ms, args.up_mbps, args.down_mbps),
                       args.local_mib, args.width, args.mean_emitted)
        print(json.dumps(result, indent=2, allow_nan=False))
    except (ValueError, OSError, OverflowError) as e:
        p.error(str(e))
