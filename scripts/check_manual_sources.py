#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""check_manual_sources.py [<rev>]: does what the Manual cites exist in that commit (HEAD)?

Each box of the Manual has a line `src:` or `proof:` with the files that it rests on and names in them. This asks of every such line whether each
file is in that commit, and whether each name is in one of the files of its line. It reads text alone: that a theorem of that name says what the box
says is for a reader to see.

A citation of a past state names its commit first ("At revision `<hash>`: ..."), and is looked up there.
"""
import os
import re
import subprocess
import sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
FILE = re.compile(r"[\w./-]*(?:\{[^}]*\})?[\w./-]*\.(?:lean|rs|md|sol|toml|mjs|ts|typ)\b")
NAME = re.compile(r"\b(?:[A-Za-z]\w*(?:_\w+)+|[a-z]\w*[A-Z]\w*|[A-Z][a-z0-9]+(?:[A-Z][a-z0-9]*)+)(?:::\w+)?\b")


def git(*args):
    return subprocess.run(["git", "-C", ROOT, *args], capture_output=True, text=True)


def spread(path):
    """`a/{b,c}.rs` is two paths."""
    m = re.search(r"\{([^}]*)\}", path)
    return [path] if not m else [path[: m.start()] + part.strip() + path[m.end():] for part in m.group(1).split(",")]


def places(rev, cache={}):
    if rev not in cache:
        r = git("ls-tree", "-r", "--name-only", rev)
        cache[rev] = r.stdout.splitlines() if r.returncode == 0 else None
    return cache[rev]


def cited(line, now):
    """The stretches of a line, each with the commit it is of."""
    parts = re.split(r"At revision ([0-9a-f]{7,40})\s*:", line)
    return [(now, parts[0])] + list(zip(parts[1::2], parts[2::2]))


def check(text, now):
    bad = []
    for rev, part in cited(text, now):
        all_files = places(rev)
        if all_files is None:
            bad.append(f"no commit {rev}")
            continue
        read, files = "", [p for f in FILE.findall(part) for p in spread(f)]
        for f in files:
            tail = f.removeprefix("./")
            # A crate is cited by its name, a Lean file from its library's root.
            hits = [p for p in all_files if p == tail or p.endswith("/" + tail)]
            if not hits:
                bad.append(f"no file {f}")
            for p in hits:
                read += os.path.basename(p) + "\n" + git("show", f"{rev}:{p}").stdout
        rest = FILE.sub(" ", part)
        for name in dict.fromkeys(NAME.findall(rest)):
            last = name.split("::")[-1]
            if files:
                there = re.search(rf"\b{re.escape(last)}\b", read)
            else:
                there = git("grep", "-qw", last, rev, "--", "*.lean", "*.rs").returncode == 0
            if not there:
                bad.append(f"no {name} in {', '.join(files) or 'any source'}")
    return bad


def main():
    now = sys.argv[1] if len(sys.argv) > 1 else "HEAD"
    lines = 0
    failed = []
    manual = [p for p in places(now) or [] if p.startswith("docs/manual/") and p.endswith(".typ")]
    for path in manual:
        for n, line in enumerate(git("show", f"{now}:{path}").stdout.splitlines(), 1):
            m = re.match(r"\s*(?:src|proof):\s*([\[\"].*)", line)
            if m:
                lines += 1
                text = re.sub(r"\\(.)", r"\1", m.group(1)).replace("`", "")
                failed += [f"{path}:{n}: {b}" for b in check(text, now)]
    print("\n".join(failed))
    print(f"{lines} citations, {len(failed)} that name nothing here")
    return 1 if failed or not lines else 0


if __name__ == "__main__":
    sys.exit(main())
