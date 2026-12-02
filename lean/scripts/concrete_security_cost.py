#!/usr/bin/env python3
"""Peak memory and wall time of each `Hfhss/ConcreteSecurity` file, and a gate on them.

    python3 scripts/concrete_security_cost.py [--limit-mb N] [--json OUT] [FILE ...]

Run from `lean/` after `lake build Hfhss.ConcreteSecurity.Audit` (each file is elaborated on its own
with `lake env lean`, against the built `.olean`s of its imports). With no FILE arguments it measures
every `.lean` file under `Hfhss/ConcreteSecurity`. It prints a Markdown table and exits non-zero when
any file fails to elaborate or exceeds `--limit-mb` peak resident memory (default 2048).

`--control` runs the gate on `scripts/cost_gate_control/PlantedBallDecide.lean`, a row closed by `decide`
over a bounded quantifier, and exits zero only if the gate rejects it.

Peak RSS is read from `/usr/bin/time -v` (Linux) or `/usr/bin/time -l` (macOS)."""
import argparse
import json
import os
import platform
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
CONTROL = os.path.join(HERE, "cost_gate_control", "PlantedBallDecide.lean")


def measure(path):
    """(peak RSS in MB, wall seconds, return code, last error line) for `lake env lean path`."""
    if not os.access("/usr/bin/time", os.X_OK):
        sys.exit("concrete_security_cost: /usr/bin/time is required to read peak RSS")
    darwin = platform.system() == "Darwin"
    cmd = ["/usr/bin/time", "-l" if darwin else "-v", "lake", "env", "lean", path]
    t0 = time.monotonic()
    p = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    wall = time.monotonic() - t0
    if darwin:
        m = re.search(r"(\d+)\s+maximum resident set size", p.stderr)
        rss = int(m.group(1)) / 2**20 if m else None
    else:
        m = re.search(r"Maximum resident set size \(kbytes\): (\d+)", p.stderr)
        rss = int(m.group(1)) / 2**10 if m else None
    err = next((ln for ln in (p.stdout + p.stderr).splitlines() if ": error" in ln), "")
    return rss, wall, p.returncode, err


def files():
    base = os.path.join(ROOT, "Hfhss", "ConcreteSecurity")
    out = []
    for d, _, fs in os.walk(base):
        out += [os.path.relpath(os.path.join(d, f), ROOT) for f in fs if f.endswith(".lean")]
    return sorted(out)


def gate(paths, limit):
    """Measured rows and the failures, each `(kind, message)` with kind `fail`, `norss` or `over`."""
    rows, bad = [], []
    for f in paths:
        rss, wall, rc, err = measure(f)
        rows.append(dict(file=f, rss_mb=rss, wall_s=round(wall, 1), rc=rc, error=err))
        if rc != 0:
            bad.append(("fail", f"{f}: elaboration failed (rc {rc}) {err}"))
        elif rss is None:
            bad.append(("norss", f"{f}: no peak RSS reported"))
        elif rss > limit:
            bad.append(("over", f"{f}: peak RSS {rss:.0f} MB > {limit} MB"))
        print(f"{f}\t{'?' if rss is None else f'{rss:.0f}'} MB\t{wall:.1f} s\trc={rc}", file=sys.stderr, flush=True)
    return rows, bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("files", nargs="*")
    ap.add_argument("--limit-mb", type=int, default=2048)
    ap.add_argument("--json")
    ap.add_argument("--control", action="store_true")
    a = ap.parse_args()
    if a.control:
        rows, bad = gate([os.path.relpath(CONTROL, ROOT)], a.limit_mb)
        print("\n".join(m for _, m in bad) if bad else "control: the planted row passed the gate")
        # the plant must elaborate and be rejected for its measured memory, nothing else
        return 0 if [k for k, _ in bad] == ["over"] else 1
    rows, bad = gate(a.files or files(), a.limit_mb)
    print("| file | peak RSS (MB) | wall (s) |\n|---|---:|---:|")
    for r in rows:
        rss = "fail" if r["rc"] else "?" if r["rss_mb"] is None else f"{r['rss_mb']:.0f}"
        print(f"| `{r['file'].removeprefix('Hfhss/ConcreteSecurity/')}` | {rss} | {r['wall_s']} |")
    print(f"\ntotal wall {sum(r['wall_s'] for r in rows):.0f} s, max peak RSS "
          f"{max((r['rss_mb'] or 0) for r in rows):.0f} MB, limit {a.limit_mb} MB")
    if a.json:
        with open(a.json, "w") as fh:
            json.dump(rows, fh, indent=1)
    for _, m in bad:
        print("GATE:", m)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
