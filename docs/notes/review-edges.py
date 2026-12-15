"""Offline evidence census for the standalone-library review. No builds or RPC."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import runpy
import shlex

ROOT = Path(__file__).resolve().parents[2]


def claims():
    coverage = json.loads((ROOT / "qsag/aeneas/qsag-verified/extraction-coverage.json").read_text())
    functions = coverage["functions"]
    production = [row for row in functions if row["production_call_sites"]]
    untested = [row for row in production if not row["verified_crate_tests"]]
    print("QSAG inventory labels", dict(Counter(row["status"] for row in functions)))
    print("Rows with production references", len(production),
          "without a verified-crate test reference", len(untested))
    for row in untested:
        if "MlDsaReleaseGate" in row["function"]:
            print("  ", row["function"], row["production_call_sites"][0])
    locks = json.loads((ROOT / "scripts/lean_spec_locks.json").read_text())
    for entry in locks["protected_constructions"]:
        if entry.get("module_declaration") != "pending":
            continue
        src = ROOT / entry["path"]
        lib = src.with_name("lib.rs")
        declared = lib.exists() and re.search(
            rf"^\s*(?:pub\s+)?mod\s+{re.escape(src.stem)}\s*;", lib.read_text(), re.M)
        print("Pending declaration", entry["path"], "already declared" if declared else "inspect")


    return untested


def stale(dep, untested):
    # Match the script's current allowlist without executing a controller.
    sdk = ROOT / "dreggference/crates/dreggference-sdk"
    node = sdk.parent / "dreggference-node/src/bonsai_engine"
    watched = {sdk / "examples/funded_inference.rs", sdk / "tests/support/auction.rs",
               node.with_suffix(".rs"), node / "meter.rs", *node.glob("meter/*.rs"),
               *(sdk / "examples/funded_inference").glob("*.*")}
    if not dep.exists():
        print("Missing local depfile, skipping dependency census")
        return
    deptext = dep.read_text().replace("\\\n", " ")
    target, _, edges = deptext.splitlines()[0].partition(": ")
    deps = {Path(x) for x in shlex.split(edges) if Path(x).is_relative_to(ROOT)}
    if not deps:
        raise SystemExit("No local edges found, supply an absolute depfile from this checkout")
    touching = [row["function"] for row in untested
                if any(ROOT / "qsag" / site.split(":")[0] in deps
                       for site in row["production_call_sites"])]
    print("Unlinked QSAG tests whose caller file appears in depfile", len(touching))
    print("File inclusion is not evidence that an individual function ran.")
    exe = Path(shlex.split(target)[0])
    stamp = exe.stat().st_mtime_ns if exe.is_file() else None
    print("Captured local deps", len(deps), "outside the script's list", len(deps - watched))
    if stamp is not None:
        changed = [p for p in deps - watched if p.is_file() and p.stat().st_mtime_ns > stamp]
        print("Unlisted dependencies newer than the example", len(changed))
        for p in sorted(changed)[:5]:
            print("  ", p.relative_to(ROOT))
    print("This compares captured dependencies only. New edges, features and build flags require a build manifest.")


def schedules():
    schedule = runpy.run_path(str(ROOT / "scripts/check_packing_bsgs.py"))["schedule"]
    # Each input has a distinct identity. Require the same sequence and shift as direct.
    shift = lambda terms, k: [(i, j + k) for i, j in terms]
    plus = lambda *terms: [x for term in terms for x in term]
    for mode in ("serial", "blocked", "direct", "binary"):
        bad = []
        for n in range(1, 66):
            got = schedule(mode, [[(i, 0)] for i in range(n)], 4, shift, plus)
            if got != [(i, i) for i in range(n)]:
                bad.append(n)
        print(mode, "mismatched schedules", len(bad), "of 65, first", bad[:4])
    print("The original script uses powers of two only. Decide which widths belong in the contract.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dep", type=Path, default=ROOT / "target/debug/examples/funded_inference.d")
    args = parser.parse_args()
    stale(args.dep, claims())
    schedules()
