#!/usr/bin/env python3
"""Oracle checks and local measurements. Run with python3 -B bench.py."""
import itertools
import json
import random
from statistics import median
from time import perf_counter

import numpy as np

from cross import U, cross, share_word


def oracle(mode, grid, orders):
    # Input = (tick, lots, initially Y-backed lots). No histogram scan.
    if mode == "ladder":
        remaining = sum(y for _, _, y in orders)
        for p, qty, _ in sorted(orders):
            if remaining < qty:
                return dict(price=p)
            remaining -= qty
        return dict(price=grid - 1)
    best = dict(price=0, volume=0)
    for p in range(grid):
        demand = sum(y for tick, _, y in orders if tick >= p)
        supply = sum(qty - y for tick, qty, y in orders if tick <= p)
        if min(demand, supply) > best["volume"]:
            best = dict(price=p, volume=min(demand, supply))
    return best


def ingest(mode, grid, orders):
    # Simulate each client encoding one order into fresh shares. The receivers
    # only add their rows. No plaintext aggregate or per-order log is needed.
    width = grid + 1 if mode == "ladder" else 2 * grid
    agg = np.zeros((3, width), dtype=U)
    for p, qty, y in orders:
        row = np.zeros(width, dtype=U)
        if mode == "ladder":
            row[p], row[-1] = qty, y
        else:
            row[p], row[p + grid] = y, qty - y
        agg += share_word(row)
    return agg


def checked(mode, grid, orders):
    clear = oracle(mode, grid, orders)
    rows = ingest(mode, grid, orders)
    result = cross(mode, rows)
    if not clear.items() <= result.items():
        raise AssertionError((mode, orders, result, clear))


def test():
    n = 0
    for counts in itertools.product(range(3), repeat=3):
        for k in range(sum(counts) + 1):
            # Represent the cut by arbitrary Y-backed lots across input rows.
            orders = []
            for p, q in enumerate(counts):
                orders.append((p, q, min(q, k)))
                k -= min(q, k)
            checked("ladder", 3, orders)
            n += 1
    for amounts in itertools.product(range(3), repeat=6):
        orders = [(i % 3, q, q if i < 3 else 0) for i, q in enumerate(amounts)]
        checked("auction", 3, orders)
        n += 1
    for mode in ("ladder", "auction"):
        for book in [[], [(1, 9, 9), (0, 5, 0), (1, 15, 0)],
                     [(0, 2**31 - 1, 0)], [(0, 2**31 - 1, 2**31 - 1)],
                     [(1, 2**30, 2**30), (0, 2**30 - 1, 0)]]:
            checked(mode, 2, book)
            n += 1
    print(json.dumps(dict(oracle_checks=n)))


def benchmark(mode, grid, count):
    rng = random.Random(17 * grid + count)
    orders = []
    for _ in range(count):
        q = rng.randint(1, 1024)
        p = int(rng.triangular(0, grid, grid / 2))
        orders.append((p, q, rng.choice([0, q])))
    clear = oracle(mode, grid, orders)
    start = perf_counter()
    rows = ingest(mode, grid, orders)
    ingress_ms = (perf_counter() - start) * 1000
    del orders
    runs = [cross(mode, rows) for _ in range(7)]
    if any(not clear.items() <= r.items() for r in runs):
        raise AssertionError((mode, grid, count, clear, runs))
    if any(r["round_bytes"] != runs[0]["round_bytes"] for r in runs):
        raise AssertionError("gate schedule varied")
    result = runs[0].copy()
    for name in ("dealer_ms", "online_ms"):
        result[name] = median(r[name] for r in runs)
    print(json.dumps(dict(orders=count, ingress_bytes=rows.nbytes * count,
                          ingress_ms=round(ingress_ms, 3), **result)))


if __name__ == "__main__":
    test()
    for args in itertools.product(("ladder", "auction"), (64, 256), (1000, 10000)):
        benchmark(*args)
