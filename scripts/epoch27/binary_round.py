"""Validate and combine binary_round.rs normal and --edge JSONL runs."""

import json
import math
import statistics
import sys
from pathlib import Path


def totals(rows):
    scores = [x for r in rows for x in r["scores"]]

    def vector(k):
        return list(map(sum, zip(*(r[k] for r in rows), strict=True)))

    stats = {
        k: sum(r[k] for r in rows)
        for k in (
            "tiles",
            "anchors",
            "integer",
            "erased_tiles",
            "uncovered",
            "orig_sse",
            "extra",
            "first",
            "ties",
            "unmodified_ties",
        )
    }
    for k in ("weight", "attainable", "picked"):
        stats[k] = vector(k)
    n = stats["tiles"]
    changed = sum(i * v for i, v in enumerate(stats["weight"]))
    assert n == len(scores) * 64 * 136 and stats["uncovered"] == 0
    assert n == sum(stats["weight"]) == stats["attainable"][-1] == stats["picked"][-1]
    assert all(
        a >= b for a, b in zip(stats["attainable"], stats["picked"], strict=True)
    )
    assert stats["extra"] <= stats["first"]
    assert all(x[5] >= -1e-12 for x in scores)
    stats.update(
        max_dist=max(r["max_dist"] for r in rows),
        tiles_per_position=64 * 136,
        target_bits=14 * n,
        changed=changed,
        mean_edits=changed / n,
        changed_fraction=changed / (128 * n),
        sse_increase=stats["extra"] / stats["orig_sse"],
        sse_saving_on_extra=1 - stats["extra"] / stats["first"],
        decisions=len(scores),
        changed_top=sum(x[1] != x[2] for x in scores),
        KL_nats=statistics.mean(x[5] for x in scores),
        max_KL_nats=max(x[5] for x in scores),
        min_original_top_two_gap=min(x[6] for x in scores),
    )
    return stats


def build(normal, edge):
    rows = [
        json.loads(l) for p in [normal, edge] for l in Path(p).read_text().splitlines()
    ]
    assert [r["case"] for r in rows] == list(range(8))
    root = Path(__file__).resolve().parents[2] / "docs/notes"
    reference = json.loads((root / "walsh-quality.json").read_text())
    for r in rows:
        assert r["tokens"][1:] == [s[0] for s in r["scores"]]
        if r["case"] < 6:
            match = next(
                x
                for x in reference["runs"]
                if x["case"] == r["case"] and x["mode"] == "Base"
            )
            assert match["tokens"] == r["tokens"]
            for (token_id, top, nll, _), actual in zip(
                match["positions"], r["scores"], strict=True
            ):
                assert (token_id, top, nll) == (actual[0], actual[1], actual[3])
    natural = totals(rows[:6])
    scores = [s for r in rows[:6] for s in r["scores"]]
    natural["perplexity"] = [
        math.exp(statistics.mean(s[i] for s in scores)) for i in [3, 4]
    ]
    return {
        "checkpoint_sha256": reference["checkpoint_sha256"],
        "arithmetic": "ColMaxNorm7 ten bits, ChunkBuf8, no drafting. All trunk layers. Intervention only at rotated FFN down input. Every vocabulary logit checked finite and every scale checked equal within the intervention.",
        "payload": "Public SplitMix64 test word indexed by case, row, layer, tile. 14 low bits. Spare lane 127 excluded.",
        "score_columns": [
            "target",
            "base_top",
            "coded_top",
            "base_NLL_nats",
            "coded_NLL_nats",
            "KL_base_to_coded_nats",
            "base_top_two_gap",
            "coded_top_two_gap",
        ],
        "rounding_slack_above_half": [0, 1 / 1024, 1 / 32, 1 / 8, 1 / 4, 1 / 2],
        "counts": "anchors counts frozen abs(q)=511. integer counts all other exact integers. unmodified_ties counts eligible half ties before editing and ties counts selected ties. attainable uses minimum worst distance and picked uses minimum total squared cost. SSE in quantizer units for the 127 active lanes relative to unmodified rounding of each current input. first uses first legal shortest support.",
        "radius_histogram": [1, 127, 8001, 8255],
        "natural_prompt_cases": natural,
        "edge_cases_including_prefixes": totals(rows[6:]),
        "runs": rows,
    }


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit("usage: python3 binary_round.py rows.jsonl edge.jsonl")
    print(json.dumps(build(*sys.argv[1:]), indent=2, allow_nan=False))
