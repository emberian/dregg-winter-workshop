#!/usr/bin/env python3
"""Exact buyer payload vs serial network frontier for public Bonsai, M31 masks.

Batches are target rows per pass. Account for every proposed/padded row.
The local vocabulary head runs on each decision row, including rejected drafts.
Times omit computation and setup. Storage is array payload, not peak RSS.
"""
import argparse
import bisect
import csv
import json
import math
import sys
from fractions import Fraction
from heapq import merge
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from latency import BONSAI, MEASUREMENTS, MIB, STAGES, TRACE, wire

CSV = MEASUREMENTS.with_name("trajectory-precision.csv")
HEAD = 5120, 248320


def shapes():
    with CSV.open() as f:
        rows = [(int(r["index"]), int(r["inputs"]), int(r["outputs"])) for r in csv.DictReader(f)]
    if rows != [(i, k, n) for i, (k, n) in enumerate(BONSAI)]:
        raise ValueError("projection geometry/order differs from Bonsai 2.5 27B")
    return tuple((k, n) for _, k, n in rows)


def packed(k, n):
    return k*n//128 * 33 + 4*n  # two trit planes, group factors, FP32 scales


def fixed(context, extra):
    # bonsai_catgrad/check.py, ChunkBufClear W=8 with decayed error feedback.
    f32 = 5120 + 64*2*5120 + 48*(2*5120*48 + 4*10240 + 2*48 + 128) + 16*2*256
    return dict(embedding=5120*248320//128*28, head=packed(*HEAD), other_weights=4*f32,
                gdn_base_residual=48*2*48*128*128*8,
                gdn_buffer=48*8*(8*(16+48)*128 + 8*48),
                conv_tail=48*3*10240*4, kv=16*2*1024*4*context, extra=extra)


def remote(k, n, stock):
    return 4*n, 16*(k+n), stock*(32 + 4*n)  # scales, private probes + images, packets


def traffic(shape, passes, rows):
    tx, rx = wire(shape, rows, "buyer")
    return passes, tx + 2*(passes-1), rx


def frontier(matrices, passes, rows, stock, link):
    """Every nondominated (bytes, ticks saved, local bitmask), sorted by bytes."""
    rtt, up, down = map(Fraction, link)
    prices = (rtt/1000, 8/(10**6*up), 8/(10**6*down))
    ticks = math.lcm(*(x.denominator for x in prices))
    prices = [int(x*ticks) for x in prices]
    base = sum(sum(remote(k, n, stock)) for k, n in matrices)
    points = [(base, 0, 0)]
    for i, (k, n) in enumerate(matrices):
        delta = packed(k, n) - sum(remote(k, n, stock))
        gain = sum(p*x for p, x in zip(prices, traffic((k, n), passes, rows)))
        local = ((b+delta, v+gain, m | 1 << i) for b, v, m in points)
        # Adding the same suffix preserves dominance even for negative deltas.
        keep = []
        for b, v, m in merge(points, local):
            if keep and v <= keep[-1][1]:
                continue
            if keep and b == keep[-1][0]:
                keep.pop()
            keep.append((b, v, m))
        points = keep
    return points, ticks


def summarize(matrices, point, passes, rows, stock, link, target_s):
    size, _, mask = point
    local = [s for i, s in enumerate(matrices) if mask >> i & 1]
    rest = [s for i, s in enumerate(matrices) if not mask >> i & 1]
    scales, probes, packets = (sum(z) for z in zip((0, 0, 0), *(remote(*s, stock) for s in rest)))
    tables = sum(packed(*s) for s in local)
    assert size == tables + scales + probes + packets
    calls, tx, rx = (sum(z) for z in zip((0, 0, 0), *(traffic(s, passes, rows) for s in rest)))
    rtt, up, down = link
    prop = calls*rtt/1000
    serial = (tx/up + rx/down)*8/10**6
    # Either direction can bottleneck. Symmetric threshold fixes RTT, RTT threshold fixes rates.
    max_rtt = (target_s-serial)*1000/calls if calls and target_s >= serial else None
    min_rate = 8*(tx+rx)/10**6/(target_s-prop) if calls and target_s > prop else None
    remote_macs = sum(k*n for k, n in rest)
    return dict(local_layers={name: [j for j in range(64) if mask >> (4*j+i) & 1]
                              for i, name in enumerate(STAGES)},
                variable_B=dict(packed_local=tables, remote_scales=scales, probes=probes, stock=packets),
                local_trunk_macs=rows*sum(k*n for k, n in local),
                worker_macs=rows*remote_macs, buyer_setup_probe_macs=4*remote_macs,
                buyer_fill_stock_macs=stock*remote_macs, rounds=calls, up_B=tx, down_B=rx,
                propagation_s=float(prop), serialization_s=float(serial), network_s=float(prop+serial),
                max_rtt_ms=float(max_rtt) if max_rtt is not None else None,
                min_symmetric_mbps=float(min_rate) if min_rate is not None else None)


def check(matrices):
    link = tuple(map(Fraction, (20, 100, 100)))
    counts = json.loads(MEASUREMENTS.read_text())
    for key, mask in (("buyer", 0), ("mixer", sum(1 << i for i in range(1, 256, 4)))):
        size = sum(packed(*s) if mask >> i & 1 else sum(remote(*s, 9)) for i, s in enumerate(matrices))
        row = summarize(matrices, (size, 0, mask), len(TRACE), sum(TRACE), 9, link, Fraction(1))
        assert (row["rounds"], row["up_B"], row["down_B"]) == tuple(
            counts[key][k] for k in ("remote_calls", "sent_B", "received_B"))
        if not mask:
            assert row["variable_B"] == dict(packed_local=0, remote_scales=15597568,
                                             probes=96993280, stock=140451840)
    assert packed(*HEAD) == 328775680
    assert sum(packed(*s) for s in matrices) == 6287392768
    # Enumerate every subset, including the regime where stock exceeds local weights.
    for stock in (9, 256, 1200):
        small = matrices[5:15]
        prices = (Fraction(3), Fraction(20), Fraction(125))
        points, ticks = frontier(small, 5, 9, stock, prices)
        brute = {}
        for mask in range(1 << len(small)):
            b = t = 0
            for i, s in enumerate(small):
                if mask >> i & 1:
                    b += packed(*s)
                else:
                    b += sum(remote(*s, stock))
                    k, n = s
                    t += 5*3000000 + (10 + 36*k)*400 + 36*n*64  # ns
            brute[b] = min(brute.get(b, t), t)
        best = math.inf
        expected = []
        for b, t in sorted(brute.items()):
            if t < best:
                expected.append((b, t))
                best = t
        assert [(b, Fraction(points[-1][1]-v, ticks)*10**9) for b, v, _ in points] == expected


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--batches", default="1", help="comma-separated rows per pass, e.g. 5,1,1,1,1")
    p.add_argument("--stock", type=int, help="reserve this many masks per remote matrix (default all rows)")
    p.add_argument("--past", type=int, default=0, help="already cached context positions")
    p.add_argument("--budget-mib", type=Fraction, default=Fraction(2048))
    p.add_argument("--extra-mib", type=Fraction, default=Fraction(0), help="reserve scratch/draft/rollback")
    p.add_argument("--rtt-ms", type=Fraction, default=Fraction(20))
    p.add_argument("--up-mbps", type=Fraction, default=Fraction(100))
    p.add_argument("--down-mbps", type=Fraction, default=Fraction(100))
    p.add_argument("--target-s", type=Fraction, default=Fraction(1), help="transport ceiling for all passes")
    p.add_argument("--csv", action="store_true", help="all nondominated budgets and local matrix bitsets")
    p.add_argument("--check", action="store_true")
    a = p.parse_args()
    matrices = shapes()
    if a.check:
        if not __debug__:
            p.error("checks require assertions")
        check(matrices)
    try:
        batches = list(map(int, a.batches.split(",")))
    except ValueError:
        p.error("expected comma-separated integers")
    passes, rows = len(batches), sum(batches)
    stock = rows if a.stock is None else a.stock
    link = a.rtt_ms, a.up_mbps, a.down_mbps
    if (min(batches) < 1 or max(batches) > 255 or stock < rows or min(link[1:]) <= 0
            or min(a.past, a.rtt_ms, a.budget_mib, a.extra_mib) < 0 or a.target_s <= 0):
        p.error("use 1..255 rows/pass, stock >= rows, positive rates and target, nonnegative other inputs")
    fixed_bytes = fixed(a.past+rows, math.ceil(a.extra_mib*MIB))
    base = sum(fixed_bytes.values())
    args = passes, rows, stock, link
    points, ticks = frontier(matrices, *args)
    # All-local saves the entire baseline. Invert the monotone frontier for a deadline.
    earliest = bisect.bisect_left(points, points[-1][1] - a.target_s*ticks, key=lambda pt: pt[1])
    threshold = points[earliest]
    if a.csv:
        writer = csv.writer(sys.stdout)
        fields = ("rounds", "up_B", "down_B", "network_s", "max_rtt_ms", "min_symmetric_mbps")
        writer.writerow(("buyer_B", "local_mask_hex", *fields))
        for point in points:
            row = summarize(matrices, point, *args, a.target_s)
            writer.writerow((base+point[0], hex(point[2]), *(row[k] for k in fields)))
        return
    best = next((pt for pt in reversed(points) if base+pt[0] <= a.budget_mib*MIB), None)
    result = dict(batches=batches, stock=stock, past=a.past, fixed_B=fixed_bytes,
                  rtt_ms=float(link[0]), up_mbps=float(link[1]), down_mbps=float(link[2]),
                  target_s=float(a.target_s), budget_mib=float(a.budget_mib), frontier_points=len(points),
                  minimum_B_for_target=base+threshold[0],
                  rounds_at_target=passes*(len(matrices)-threshold[2].bit_count()),
                  minimum_B=base+points[0][0], all_local_B=base+points[-1][0],
                  local_macs_per_head_row=math.prod(HEAD), feasible=best is not None)
    if a.check:
        for idx in (earliest-1, earliest):
            if idx >= 0:
                test = summarize(matrices, points[idx], *args, a.target_s)
                net = (test["rounds"]*a.rtt_ms/1000
                       + (test["up_B"]/a.up_mbps + test["down_B"]/a.down_mbps)*8/10**6)
                assert (net <= a.target_s) == (idx == earliest)
    if best:
        result["meets_target"] = best[1] >= threshold[1]
        result.update(buyer_B=base+best[0], **summarize(matrices, best, *args, a.target_s))
    print(json.dumps(result, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
