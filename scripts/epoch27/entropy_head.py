"""Summarize entropy_head.rs controls and align them to certified_sample.rs."""

import csv
import itertools
import json
import math
import statistics as st
import sys
from pathlib import Path


def ranks(v):
    out = [0.0] * len(v)
    pos = 0
    for _, group in itertools.groupby(
        sorted(range(len(v)), key=v.__getitem__), key=v.__getitem__
    ):
        tied = list(group)
        for i in tied:
            out[i] = pos + (len(tied) - 1) / 2
        pos += len(tied)
    return out


def rho(x, y):
    if len(set(x)) < 2 or len(set(y)) < 2:
        return None
    return round(st.correlation(ranks(x), ranks(y)), 4)


def report(oracle, cluster, samples):
    table = {}
    for path in (oracle, cluster):
        with path.open() as f:
            for r in csv.DictReader(f):
                key = (r.pop("arm"), int(r["row"]), int(r["seed"]), int(r["q16"]))
                assert key not in table
                table[key] = {k: float(v) for k, v in r.items()}
    assert len(table) == 5 * 72 * 9
    arms = sorted({v[0] for v in table})
    sample = {}
    with samples.open() as f:
        for mode, energy, i, _k, q, token, _rank, opened in csv.reader(f):
            if mode == "full" and int(q) in (0, 65536, 131072, 262144):
                assert int(token) == table["static", int(i), 7, int(q)]["winner"]
                sample[int(i), int(q), energy] = int(opened)
    result = {}
    for q in (0, 32768, 65536, 131072, 262144):
        full = {}
        for arm in arms:
            rows = [
                table[arm, i, seed, q]
                for i in range(72)
                for seed in ([7, 0] if q else [7])
            ]
            assert all(
                v["winner"] == table["static", v["row"], v["seed"], q]["winner"]
                for v in rows
            )
            full[arm] = {
                k: round(st.mean(v[k] for v in rows), 4)
                for k in ("opened", "whole", "mean_slack", "expected", "expected_whole")
                if q or not k.startswith("expected")
            }
            full[arm]["min_opened"] = int(min(v["opened"] for v in rows))
        seed7 = [table["static", i, 7, q] for i in range(72)]
        measures = ("entropy", "clean_gap", "shifted_gap")
        predictors = {m: [v[m] for v in seed7] for m in measures}
        costs = {a: [table[a, i, 7, q]["opened"] for i in range(72)] for a in arms}
        if q != 32768:
            costs["dense"] = [sample[i, q, "false"] for i in range(72)]
            costs["energy32"] = [sample[i, q, "true"] for i in range(72)]
        correlations = {
            c: [rho(predictors[m], costs[c]) for m in measures] for c in costs
        }
        result[q] = {
            "entropy_nats_mean": round(st.mean(predictors["entropy"]), 6),
            "means": full,
            "seed7_spearman": correlations,
        }
    examples = []
    for i in [1, 19, 25, 37, 58]:
        v = table["static", i, 7, 65536]
        examples.append(
            {
                **{
                    k: v[k]
                    for k in (
                        "row",
                        "clean",
                        "winner",
                        "entropy",
                        "clean_gap",
                        "shifted_gap",
                    )
                },
                "energy32": sample[i, 65536, "true"],
                "dense": sample[i, 65536, "false"],
                "static_oracle": int(table["static_oracle", i, 7, 65536]["opened"]),
            }
        )
    return {
        "fixture": "72 portable ten-bit teacher-forced 27B rows. Two fixed seeds, bytes 07 and 00 repeated, reset step at each prompt. One greedy arm. Continuous-law predictions use an idealized iid Gumbel.",
        "vocab": 248320,
        "max_entropy_nats": math.log(248320),
        "cluster_count": 1024,
        "ids_sha256": "8cda29f81e4435766aa2caf643e82765abaf021b5e887b6b8d37cee9632f832b",
        "bounds_sha256": "ad27c1ef8662624ce60faf41000e40ed82f347674a47474de8742547220d17f5",
        "schema": "opened counts individual survivors. whole charges every member of a surviving cluster. mean_slack is softmax weighted. Expected columns apply to positive temperatures only. At q16=0, entropy and weighted slack use T=1. Spearman order is entropy, clean margin, sampled margin. Null means constant cost.",
        "controls": "All draws matched sample_verifiable_token. Replacing the winner cluster bound at T=1 with a smaller value changed the selected ID on all 144 attempts.",
        "temperature_q16": result,
        "examples_at_T1_seed7": examples,
    }


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 4:
        raise SystemExit(
            "usage: python3 entropy_head.py oracle.csv static.csv sample.csv"
        )
    print(json.dumps(report(*map(Path, sys.argv[1:])), indent=2))
