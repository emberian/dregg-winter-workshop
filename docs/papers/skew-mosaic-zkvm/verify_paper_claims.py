#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Audit a saved extraction, or replay the compiled claims and measurements."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

import check


def audit(record, rev):
    r = json.loads(record.read_text())
    check.check_record(r)
    check.manuscript()
    if check.BUNDLED:
        check.verify_bundle()
        check.require(r == json.loads((check.HERE / "replay.json").read_text()), "different archive record")
    elif rev:
        paths = [str(check.HERE.relative_to(check.ROOT))]
        # Compare tracked project sources against the specified Git revision.
        # Dependency checkouts and generated inputs have digests in the record.
        for name, path in check.sources(r["modules"]).items():
            if name.startswith(("src/", "programs/")) and not path.is_relative_to(check.PACKAGES):
                paths.append(str(path.relative_to(check.ROOT)))
        subprocess.run(["git", "diff", "--exit-code", rev, "--", *paths], cwd=check.ROOT, check=True)
    check.require(r["sources"] == check.fingerprints(r["modules"]), "source or input digest mismatch")
    for name, text in (("generated_theorems.tex", check.appendix(r)),
                       ("benchmarks.tsv", check.measurements(r)["benchmarks.tsv"])):
        check.require((check.HERE / name).read_text() == text, f"mismatched {name}")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--tex-log", type=Path, help="also check a completed pdflatex log")
    cli.add_argument("--rev", default="HEAD", help="source revision in the checkout")
    cli.add_argument("--record", type=Path, help="existing replay.json for an offline audit")
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--offline", action="store_true", help="audit the record without running Lean")
    mode.add_argument("--replay-only", action="store_true", help="skip Git in a build overlay")
    args = cli.parse_args()
    out = check.HERE / ".lake/paper"
    if args.record and not args.offline:
        cli.error("--record requires --offline")
    if not args.offline:
        subprocess.run([sys.executable, "-B", str(check.HERE / "check.py"), "--lean-only"], check=True)
    record = args.record or ((check.HERE if check.BUNDLED else out) / "replay.json")
    audit(record, None if args.replay_only else args.rev)
    if args.tex_log:
        check.check_log(args.tex_log.read_text(errors="replace"))
    print("Verified source digests, theorem inventory, printed signatures and measurements")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as exc:
        sys.exit(f"claim verification failed: {exc}")
