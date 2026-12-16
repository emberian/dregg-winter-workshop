"""Summarize the full teacher-forced Walsh intervention. Input is JSONL from walsh_quality.rs."""

import json
import math
import statistics
import sys
from pathlib import Path

MODES = ["Base", "Fixed", "Calibrated", "Adaptive", "Mod3"]


def summarize(paths):
    observed = {}
    for path in paths:
        for line in Path(path).read_text().splitlines():
            r = json.loads(line)
            key = (r["case"], r["mode"])
            if key in observed:
                old = observed[key]
                assert old["positions"] == r["positions"]
                assert old["energy"] == r["energy"]
                if "all_empty" in old:
                    continue
            observed[key] = r
    base = [observed[i, "Base"] for i in range(6)]
    count = sum(len(r["positions"]) for r in base)
    assert count == 37 and len(observed) == len(base) * len(MODES)
    for (i, mode), r in observed.items():
        assert r["tokens"] == base[i]["tokens"]
        assert r["tiles"] == 64 * 136 * len(r["positions"])
        assert [x[0] for x in r["positions"]] == r["tokens"][1:]
        assert r["after_invalid"] == 0
        assert all(x[3] >= -1e-12 for x in r["positions"])
        if mode == "Mod3":
            assert r["changed"] <= 14 * r["tiles"]
        if mode != "Base":
            for name in ("fixed_empty", "all_empty", "all_nonmembers"):
                r.pop(name, None)
        else:
            r.pop("after_invalid")
    headers = {
        "checkpoint_sha256": "e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431",
        "arithmetic": "All 64 trunk layers, ColMaxNorm7 10-bit, ChunkBuf8, 248320-way local head, no MTP. Only the rotated FFN down inputs change. All logits finite. No retraining.",
        "source": "epoch27-vulkan-varied.json prompt indices. First ID supplied, then every subsequent ID scored from its true prefix.",
        "calibration": [0, 1],
        "held_out": [2, 10, 8, 4, 6, 3],
        "positions": count,
        "position_columns": [
            "target",
            "top1",
            "negative_log_likelihood_nats",
            "kl_base_to_variant_nats",
        ],
        "energy": "Per arm, pre-intervention squared rotated input. lost is the orthogonal projection loss before requantization. error is squared distance from the float input (integer projection) or squared change between scaled quantized representatives (Mod3).",
        "scope": "Small fixed-prompt intervention diagnostic. No statement about actual benchmark quality or proof soundness.",
    }
    summaries = {}
    for mode in MODES:
        rows = [observed[i, mode] for i in range(6)]

        def total(k, rows=rows):
            return sum(r[k] for r in rows)

        ref = [x[1] for r in base for x in r["positions"]]
        pos = [x for r in rows for x in r["positions"]]
        nll = statistics.mean(x[2] for x in pos)
        summary = {
            "nll_nats": nll,
            "perplexity": math.exp(nll),
            "mean_KL_nats": max(0.0, statistics.mean(x[3] for x in pos)),
            "max_KL_nats": max(0.0, max(x[3] for x in pos)),
            "changed_argmax": sum(y != x[1] for y, x in zip(ref, pos, strict=True)),
            "tiles": total("tiles"),
            "failed_before_this_arm_intervention": total("original_invalid"),
            "changed_integers": total("changed"),
            "changed_fraction": total("changed") / total("tiles") / 128,
            "orthogonal_loss_fraction": None
            if mode == "Mod3"
            else total("lost") / total("energy"),
        }
        if mode == "Base":
            summary.update(
                {k: total(k) for k in ("fixed_empty", "all_empty", "all_nonmembers")}
            )
        else:
            summary["failed_after"] = total("after_invalid")
        summaries[mode] = summary
    return {
        **headers,
        "summary": summaries,
        "runs": [observed[i, m] for i in range(6) for m in MODES],
    }


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) < 2:
        raise SystemExit(__doc__)
    print(json.dumps(summarize(sys.argv[1:]), indent=2, allow_nan=False))
