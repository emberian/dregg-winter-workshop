"""Summarize the deterministic certified_sample.rs control from its CSV."""

import csv
import json
import statistics
import sys
from pathlib import Path

TEMPS = (0, 16384, 45875, 65536, 131072, 262144)
K = (5, 40, 100)
ROWS = 72


def stats(data):
    return {
        "sum": sum(data),
        "no_open": data.count(0),
        "median": statistics.median(data),
        "maximum": max(data),
    }


def summarize(path):
    ids = {}
    seeds = {}
    arms = {"dense": {}, "energy32": {}}
    with path.open() as f:
        for mode, energy, row, k, q, win, n, m in csv.reader(f):
            row, k, q, win, n, m = map(int, (row, k, q, win, n, m))
            if mode == "seed":
                seeds[row, n] = win
                continue
            assert mode == ("full" if k == 0 else "cut")
            assert energy in ("false", "true")
            assert ids.setdefault((row, k, q), win) == win
            arm = arms["energy32" if energy == "true" else "dense"]
            assert (row, k, q) not in arm
            arm[row, k, q] = (n, m)
    assert len(seeds) == 32 and len(ids) == ROWS * 4 * len(TEMPS)
    results = {}
    for name, arm in arms.items():
        assert len(arm) == len(ids)
        full = []
        cut = []
        for q in TEMPS:
            rank = [arm[i, 0, q][0] for i in range(ROWS)]
            cost = [arm[i, 0, q][1] for i in range(ROWS)]
            full.append(
                {
                    "temperature_q16": q,
                    "exact_rows": stats(cost),
                    "different_from_greedy": sum(
                        ids[i, 0, q] != ids[i, 0, 0] for i in range(ROWS)
                    ),
                }
            )
            for k in K:
                ordered = [arm[i, k, q][0] for i in range(ROWS)]
                extra = [arm[i, k, q][1] for i in range(ROWS)]
                shortcut = [
                    cost[i] + (0 if rank[i] <= k else ordered[i] + extra[i])
                    for i in range(ROWS)
                ]
                assert all(
                    ids[i, 0, q] == ids[i, k, q] for i in range(ROWS) if rank[i] <= k
                )
                cut.append(
                    {
                        "temperature_q16": q,
                        "k": k,
                        "ordered_k_rows": sum(ordered),
                        "extra_sampling_rows": sum(extra),
                        "global_winner_in_top_k_certified": sum(v <= k for v in rank),
                        "shortcut_rows_including_full_restart": sum(shortcut),
                        "truncation_changes_token": sum(
                            ids[i, 0, q] != ids[i, k, q] for i in range(ROWS)
                        ),
                    }
                )
        results[name] = {"full_vocabulary": full, "truncated": cut}
    seed_control = {}
    for i in (19, 25):
        distinct = sorted({seeds[i, n] for n in range(16)})
        assert seeds[i, 7] == ids[i, 0, 65536]
        seed_control[str(i)] = {
            str(tok): sum(seeds[i, n] == tok for n in range(16)) for tok in distinct
        }
    return {
        "source": "72 fixed input rows from epoch27-teacher-exact.json in record order. Each step uses its recorded greedy prefix. Alternative samples are not fed back.",
        "assumptions": "Authenticated coarse values or size-32 energies with trusted local head and trusted prefix. Original model, output tie order and binary32 conversion. Counts conditional on authenticated inputs, exclude their checking cost.",
        "sampling": "DRGVTOK2/GUMBEL/v1, seed byte 07 repeated 32 times, step index per prompt starts at 0. Q16 temperature. The truncation experiment masks excluded logits with negative infinity at original token indices.",
        "validation": "Every full sample matches sample_verifiable_token. Ordered first 100 IDs match topk_f32. Truncated samples all match a stock call on masked logits. Endpoint and signed-zero tie controls passed.",
        "coverage": {
            "prefix_rows": ROWS,
            "vocab": 248320,
            "distinct_full_cases": ROWS * 6,
            "distinct_truncated_cases": ROWS * 6 * 3,
            "interval_methods": 2,
        },
        "seed_control_at_T1": "16 deterministic repeated-byte seed variants 00 through 0f. Keys below index the 72 fixed inputs, values count returned IDs.",
        "seed_counts": seed_control,
        "results": results,
    }


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("usage: python3 certified_sample.py sample.csv")
    print(json.dumps(summarize(Path(sys.argv[1])), indent=2))
