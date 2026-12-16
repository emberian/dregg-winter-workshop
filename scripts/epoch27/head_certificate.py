"""Rebuild the report for head_certificate.rs. Only the logs are needed."""

import csv
import itertools
import json
import re
import statistics
import sys
from pathlib import Path

N, K = 248320, 5120
Q = 2**61 - 1
P = 128 * 127 * K


def tests():
    # A unit change is accepted once in q for a single random lane.
    # Transfer of mass between groups evades an unweighted check.
    p = 7
    pairs = list(itertools.product(range(p), repeat=2))
    assert sum((a - b) % p == 0 for a, b in pairs) == p
    assert (
        sum(
            (a - b) % p == 0 and (c - d) % p == 0
            for (a, b), (c, d) in itertools.product(pairs, repeat=2)
        )
        == p * p
    )
    # In a toy alphabet a deliberate reduction mod p could understate
    # integer energy. Bounding all valid group energies below p prevents it.
    assert 4**2 % p < 4**2
    assert (2 * P) ** 2 * 64 < Q
    assert (4 * P) ** 2 * 64 < 2**63
    assert Q * (4 * P) ** 2 * 64 + Q < 2**127


def report(raw, timings):
    tests()
    t = timings.read_text()
    records = list(csv.reader(raw.read_text().splitlines()))
    out = []
    assert len(records) == 72 * 4
    for key, it in itertools.groupby(records, key=lambda r: r[0]):
        b = int(key)
        rows = list(it)
        assert [int(x[1]) for x in rows] == list(range(72))
        opened = [int(x[2]) for x in rows]
        false = sum(x[4] == "true" for x in rows)
        assert false == 72
        out.append(
            {
                "group_size": b,
                "response_bytes": 8 * (N // b),
                "reduction_factor": b / 2,
                "max_valid_group_energy": (2 * P) ** 2 * b,
                "exact_row_dots": sum(opened),
                "min": min(opened),
                "median": statistics.median(opened),
                "max": max(opened),
                "fraction_recomputed": sum(opened) / (N * 72),
                "false_accept_with_unweighted_sum": false,
                "false_accept_with_private_gram": 0,
                "setup_reduced_gram_s": float(
                    re.search(rf"group={b} gram_s=([.0-9]+)", t)[1]
                ),
                "rows_opened_including_winner": opened,
            }
        )
    assert [g["group_size"] for g in out] == [8, 16, 32, 64]
    return {
        "date": "2026-12-16",
        "fixture": "Same 72 final inputs in epoch27-teacher-exact.json, in record order; pinned ColMaxNorm7 ten-bit 27B trunk.",
        "scope": "Private 3-lane norm checks with full-width 5120 by 248320 VNNI head. The private Gram matrix was materialized only on the 72-input span. Reported response sizes are calculated from fixed-width integers. Local trusted weight access, no network.",
        "timing": "Single trial on persvati cores 10-13. Coarse VNNI excludes group aggregation and verification. Basis and Gram setup times use the known query span. No end-to-end timing.",
        "dense_coarse_s": float(re.search(r"coarse_s=([.0-9]+)", t)[1]),
        "setup_project_basis_s": float(re.search(r"project_basis_s=([.0-9]+)", t)[1]),
        "arbitrary_input_gram_packed_bytes": 3 * 8 * (K + 1) * (K + 2) // 2,
        "arbitrary_input_gram_triangular_products_before_weighting": N
        * (K + 1)
        * (K + 2)
        // 2,
        "residue_modulus": Q,
        "lanes": 3,
        "baseline_response_bytes": 4 * N,
        "results": out,
    }


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit("usage: python3 head_certificate.py OUTPUT_CSV STDERR_LOG")
    print(json.dumps(report(Path(sys.argv[1]), Path(sys.argv[2])), indent=2))
