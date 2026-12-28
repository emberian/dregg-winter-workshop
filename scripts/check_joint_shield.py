"""Check one registered Rust Shield span against Lean's custody receiver.

Use python3 scripts/check_joint_shield.py VECTOR_OR_LOG with a saved public
JSON object or a log containing its SHIELD_PUBLIC line. Use --fresh to run
only the corresponding integration test first. Requires the same generated
artifacts and Lean projects as the Rust test. No proof or advice is saved.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
TEST = ("l1::way_out::recovered::tests::shield_span::"
        "registered_shield_settles_the_same_closed_child")
MARK = "SHIELD_PUBLIC="


def fresh():
    proc = subprocess.run(
        ["scripts/cargo_unified.py", "test", "--locked", "-p", "solana-squared-runtime",
         "--lib", "--message-format", "short", "--", "--exact", "--nocapture",
         "--include-ignored", "--test-threads=1", TEST],
        cwd=ROOT, env=dict(os.environ, SSQ_SHIELD_PUBLIC="1", DSIG_THREADS="8",
                           RAYON_NUM_THREADS="8", DSIG_PIN="0", RUST_MIN_STACK="67108864"),
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    if proc.returncode or "test result: ok. 1 passed;" not in proc.stdout:
        sys.stderr.write(proc.stdout)
        raise ValueError("registered Shield test failed or selected no test")
    return proc.stdout


def unique(fields):
    result = {}
    for key, value in fields:
        if key in result:
            raise ValueError(f"repeated field {key}")
        result[key] = value
    return result


def vector(text):
    # Rust's harness may prefix the marker with the test's name.
    lines = [line.partition(MARK)[2] for line in text.splitlines() if MARK in line]
    if len(lines) > 1:
        raise ValueError("expected one SHIELD_PUBLIC line")
    record = json.loads(lines[0] if lines else text, object_pairs_hook=unique)
    if not isinstance(record, dict):
        raise ValueError("expected a public vector object")
    return json.dumps(record, allow_nan=False, separators=(",", ":")) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("path", type=Path, nargs="?")
    source.add_argument("--fresh", action="store_true")
    args = parser.parse_args()
    data = vector(fresh() if args.fresh else args.path.read_text(encoding="utf-8"))
    lake = ROOT / "solana-lift" / "lean"
    subprocess.run(["lake", "--log-level=error", "build", "+CustodyShieldVector"],
                   check=True, cwd=lake)
    subprocess.run(["lake", "env", "lean", "--run", "CustodyShieldVector.lean"],
                   input=data, text=True, check=True, cwd=lake)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
