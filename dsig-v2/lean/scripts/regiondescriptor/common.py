"""Shared by the generators of `Dsig/Compiler/RegionDescriptor`.

Each generator recomputes a section of a committed Lean file from the descriptor's column and
gate lists and replaces that section, leaving the rest of the file alone. `finish` writes the
result, or with `--check` writes it to a temporary file, diffs it against the committed file and
exits `1` on any difference."""

import os
import subprocess
import sys
import tempfile
from pathlib import Path

# The Lean package root: `lean/` of the repository.
ROOT = Path(__file__).resolve().parents[2]
RD = ROOT / "Dsig" / "Compiler" / "RegionDescriptor"


def usage(doc):
    args = sys.argv[1:]
    if args not in ([], ["--check"]):
        sys.exit(doc)
    return args == ["--check"]


def index_once(text, marker, start=0):
    """The position of `marker` in `text` at or after `start`; exits unless it occurs exactly once
    in all of `text`, so a section boundary cannot match the wrong place."""
    if text.count(marker) != 1:
        sys.exit(f"section marker occurs {text.count(marker)} times, not once: {marker!r}")
    i = text.index(marker)
    if i < start:
        sys.exit(f"section marker before the start of its section: {marker!r}")
    return i


def finish(target, new, check):
    target = Path(target)
    if not check:
        target.write_text(new)
        return
    fd, tmp = tempfile.mkstemp(suffix=".lean")
    with os.fdopen(fd, "w") as f:
        f.write(new)
    try:
        r = subprocess.run(["diff", "-u", str(target), tmp])
    finally:
        os.unlink(tmp)
    if r.returncode != 0:
        print(f"{target.relative_to(ROOT)}: the generated section differs from the committed text")
        sys.exit(1)
    print(f"{target.relative_to(ROOT)}: generated section matches")


def lean_eval(source):
    """Run `lake env lean` on `source` written to a temporary file; return its stdout."""
    fd, tmp = tempfile.mkstemp(suffix=".lean")
    with os.fdopen(fd, "w") as f:
        f.write(source)
    try:
        out = subprocess.run(["lake", "env", "lean", tmp], cwd=ROOT, capture_output=True, text=True)
    finally:
        os.unlink(tmp)
    if out.returncode != 0:
        sys.exit(out.stdout + out.stderr)
    return out.stdout
