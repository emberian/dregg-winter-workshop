"""Edge controls and reproducible report for the 27B greedy head experiment."""

import argparse
import csv
import itertools
import json
import math
import statistics
from pathlib import Path

DOC = Path(__file__).resolve().parents[2] / "docs" / "notes"
ROWS, VOCAB = 72, 248320


def edge_controls():
    # Signed Euclidean division matters even if all other arithmetic is exact.
    for x in range(-511, 512):
        for d in (4, 16, 64):
            h = x // d
            for w in range(-127, 128):
                bound = d * h * w + (d - 1) * max(0, w)
                assert x * w <= bound
    # A strictly larger upper bound test alone skips the lower-ID tie.
    # x=(3,4), d=4.
    # Row 0 = (4,0), row 1 = (0,3). Scores 12 and 12, provisional id 1.
    missed = ties = tested = 0
    for x in itertools.product(range(-4, 5), repeat=2):
        for flat in itertools.product(range(-2, 3), repeat=4):
            scores, coarse, upper = [], [], []
            for a, b in (flat[:2], flat[2:]):
                scores.append(a * x[0] + b * x[1])
                coarse.append(4 * (a * (x[0] // 4) + b * (x[1] // 4)))
                upper.append(coarse[-1] + 3 * (max(0, a) + max(0, b)))
            c = int(coarse[1] > coarse[0])
            j = 1 - c
            should = int(scores[1] > scores[0])
            can_win = (upper[j], -j) > (scores[c], -c)
            got = j if can_win and (scores[j], -j) > (scores[c], -c) else c
            assert got == should
            missed += c != should
            ties += c != should and upper[j] == scores[c]
            tested += 1
    assert missed and ties
    return {
        "two_output_cases": tested,
        "coarse_wrong": missed,
        "would_fail_if_upper_ties_skipped": ties,
    }


def results(directory):
    data = list(csv.reader((directory / "counts").read_text().splitlines()))
    bench = list(csv.reader((directory / "bench").read_text().splitlines()))
    teacher = json.loads((DOC / "epoch27-teacher-exact.json").read_text())
    ids = [token for row in teacher["records"] for token in row["serial"]]
    assert len(data) == 7 * ROWS and len(bench) == 8
    arms = []
    for (bits, rnd, uniform), group in itertools.groupby(data, key=lambda r: r[:3]):
        rows = list(group)
        assert [int(r[3]) for r in rows] == list(range(ROWS))
        assert [int(r[4]) for r in rows] == ids
        counts = [int(r[6]) for r in rows]
        arms.append(
            {
                "bits": int(bits),
                "dither": rnd == "true",
                "uniform_bound": uniform == "true",
                "coarse_only_wrong_draw_indices": [
                    int(r[3]) for r in rows if r[4] != r[5]
                ],
                "refined_including_winner": sum(counts),
                "max": max(counts),
                "counts": counts,
            }
        )
    assert arms[0]["refined_including_winner"] == 84
    timings = {}
    for full, arm in (("true", "full"), ("false", "certified")):
        timed = [[float(v) for v in row[2:]] for row in bench if row[1] == full]
        assert len(timed) == 4
        timings[arm] = {
            "trials": timed,
            "warm_median": [statistics.median(v) for v in zip(*timed[1:], strict=True)],
        }
    return {
        "date": "2026-12-16",
        "machine": "persvati, Ryzen AI 9 HX PRO 370, cores 10-13",
        "model": teacher["model"],
        "sha256": teacher["sha256"]["gguf"],
        "source": "epoch27-teacher-exact.json, trajectories in record order. Each prompt and 23 serial tokens go through 64 portable trunk layers. 24 head inputs per trajectory. No direct KV or GDN state comparison.",
        "scope": "Head arithmetic only, ColMaxNorm7 ten-bit activations. Counts use the supplied true winner as threshold. All upper bounds checked against reference logits. Dither varies by run. All per-row one-word edits failed authentication. Each exact runner-up forced the true winner to be opened.",
        "tests": edge_controls(),
        "vocab": VOCAB,
        "draws": ROWS,
        "simultaneous_dither_failure_log2_bound": math.log2(2 * ROWS * VOCAB)
        - 112 * math.log2(math.e),
        "counts_by_arm": arms,
        "setup": (directory / "setup").read_text().splitlines()[0],
        "timing": "Four paired rounds alternating order, first warmup, medians over remaining three. Nine offline tiles of eight rows. Expanded i8 weights. Exact full two-byte VNNI vs single signed-byte equivalent VNNI and 5 private M31 checks plus deterministic correction. Timed arms choose their own winner. No network, trunk, setup, or capture loading. Exact warmup validates every full logit bit. Disclosure in cox-decision.md.",
        "metrics": [
            "total_s",
            "dense_s",
            "authentication_s",
            "selection_and_first_dot_s",
            "extra_dots_s",
            "ten_bit_row_count_outside_dense",
        ],
        "measurements": timings,
    }


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--args", action="store_true", help="print the three pinned prompt/claim pairs"
    )
    p.add_argument("--results", type=Path)
    a = p.parse_args()
    if a.args:
        records = json.loads((DOC / "epoch27-teacher-exact.json").read_text())[
            "records"
        ]
        print(
            " ".join(
                ",".join(map(str, r[k])) for r in records for k in ("prompt", "serial")
            )
        )
    elif a.results:
        print(json.dumps(results(a.results), indent=2))
    else:
        print(json.dumps(edge_controls()))
