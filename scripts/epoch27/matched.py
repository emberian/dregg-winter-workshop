"""Validate the pinned whole-model trials from scripts/epoch27/run ... matched."""

import json
import platform
import re
import statistics
import sys
from pathlib import Path

if not __debug__ or len(sys.argv) != 2:
    raise SystemExit("usage: python3 matched.py JOB_DIR")
d = Path(sys.argv[1])
runs = {}
for name in (
    ["matched", "buyer", "tags"] if (d / "tags.log").exists() else ["matched", "buyer"]
):
    s = (d / f"{name}.log").read_text()
    assert "Exit status: 0" in s
    rows = []
    for t, c, wall, rpc, steps, tokens, tip in re.findall(
        r"^trial=(\d+) checks=(\w+) elapsed_ms=(\d+\.\d+) rpc_ms=([.\d]+) steps_ms=(\[.*?\]) tokens=(\[.*?\]) transcript=(\w+)",
        s,
        re.MULTILINE,
    ):
        steps = json.loads(steps)
        assert json.loads(tokens) == [11751, 13, 248046, 198, 248045]
        assert tip == "71374c34827f83545ac25958675ceb014546d1aef12a867845a893c756992691"
        assert int(t) == len(rows) and len(steps) == 5 and c in ("true", "false")
        rows.append(
            {
                "trial": int(t),
                "checked": c == "true",
                "wall_ms": float(wall),
                "projection_pipe_ms": float(rpc),
                "step_ms": [round(x, 3) for x in steps],
            }
        )
    assert len(rows) == 7 and [r["checked"] for r in rows] == [
        True,
        False,
        True,
        True,
        False,
        False,
        True,
    ]
    if name == "matched":
        for t, ct, scan, check in re.findall(
            r"^trial=(\d+) checked_rows=(\d+) scan_ms=([.\d]+) tag_verify_ms=([.\d]+)",
            s,
            re.MULTILINE,
        ):
            r = rows[int(t)]
            assert int(ct) == 2304 * int(r["checked"])
            r.update(scan_ms=float(scan), tag_verify_ms=float(check))
        assert all("scan_ms" in r for r in rows)
    elif name == "tags":
        for t, ct, scan, fold, check in re.findall(
            r"^bench=(\d+) rows=(\d+) scan_ms=([.\d]+) fold_ms=([.\d]+) verify_ms=([.\d]+)",
            s,
            re.MULTILINE,
        ):
            r = rows[int(t)]
            assert int(ct) == 2304 * int(r["checked"])
            r.update(scan_ms=float(scan), fold_ms=float(fold), verify_ms=float(check))
        assert all("scan_ms" in r for r in rows)
    else:
        assert "verified scan calls=5120 sent=311437312 received=561512448" in s
    summary = {}
    for status in [True, False]:
        use = [r for r in rows[1:] if r["checked"] == status]
        summary["checked" if status else "clear"] = {
            "wall_ms": statistics.median([r["wall_ms"] for r in use]),
            "first_ms": statistics.median([r["step_ms"][0] for r in use]),
            "decode_ms": statistics.median(
                [statistics.mean(r["step_ms"][1:]) for r in use]
            ),
        }
    summary["ratio"] = summary["checked"]["wall_ms"] / summary["clear"]["wall_ms"]

    runs[name] = {
        "summary": summary,
        "setup": [
            l
            for l in s.splitlines()
            if l.startswith(
                ("loaded ", "buyer prep=", "pin_s=", "ready_s=", "verified scan calls=")
            )
        ],
        "trials": rows,
    }
print(
    json.dumps(
        {
            "platform": platform.machine(),
            "checkpoint": "e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431",
            "prompt": [760, 6511, 314, 9338, 369],
            "generated": [11751, 13, 248046, 198, 248045],
            "transcript": tip,
            "scope": "7 full requests per pair. Trial 0 warmup. 64 layers, five draws, ColMaxNorm7, ten-bit inputs. Timer includes local transitions, head, per-step transcript and projection IPC. Per-pair setup excluded. Compare only within pairs. Checked means masked-pilot verification on clear activations (matched), or buyer masks plus isolated worker and four private probes (buyer). Optional tags uses five masked M31 probes compiled into 112 ternary output channels.",
            "runs": runs,
        },
        indent=2,
    )
)
