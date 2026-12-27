#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Move legacy rows into independent files. Always write a new scratch overlay.

    python3 scripts/split_registries.py --base REV --added gates COPY DEST
    python3 scripts/split_registries.py --base REV --added artifacts COPY DEST
    python3 scripts/split_registries.py --base REV --cutover DEST

COPY is the full old list after your edits. Use --added only for additions.
Pass the printed paths to check.py change with --as. Only the initial
cutover uses numeric prefixes, preserving historical order and receipts.
"""
import argparse
from collections import defaultdict
from datetime import datetime, timedelta, timezone
from pathlib import Path
import re
import subprocess

import registries as r


def split(text, registry, until=None):
    """Split contiguous subjects without rearranging rows or losing comments."""
    parts, pending, header = [], [], []
    for line in text.splitlines(keepends=True):
        if (not line.strip() or line.startswith("#") or
                (registry == r.ARTIFACTS and line.startswith("name\t"))):
            if line.startswith("# reviewed-command\t") and parts:
                parts[-1][1].append(line)
            else:
                pending.append(line)
            continue
        if not parts and until:
            header, pending = pending, []
        fields = line.split("\t")
        if len(fields) != 8:
            raise ValueError(f"expected eight columns: {line[:80]}")
        subject = fields[0].replace("/", "-")
        if not re.fullmatch(r"[a-zA-Z0-9_][a-zA-Z0-9_.-]*", subject):
            raise ValueError(f"choose a filename for {fields[0]!r}")
        if not parts or parts[-1][0] != subject:
            parts.append((subject, []))
        parts[-1][1].extend([*pending, line])
        pending = []
    if not parts:
        raise ValueError(f"no rows to split in {registry}")
    parts[-1][1].extend(pending)
    out = {}
    if until:
        out[registry] = f"{r.MARKER}{r.DIRECTORY[registry]}/*.tsv. Legacy additions accepted until {until}\n" + "".join(header)
    for i, (subject, lines) in enumerate(parts, 1):
        prefix = f"{i:04}-" if until else ""
        path = f"{r.DIRECTORY[registry]}/{prefix}{subject}.tsv"
        out[path] = out.get(path, "") + "".join(lines)
    if until and r.combine(out, registry) != text:
        raise ValueError(f"split changed the bytes of {registry}")
    if not until and "".join(out.values()) != text:
        raise ValueError("interleaved additions, use a separate subject file for each contiguous group")
    return out


def read(rev, path):
    return subprocess.check_output(["git", "show", f"{rev}:{path}"]).decode()


def cutover(rev):
    until = (datetime.now(timezone.utc) + timedelta(days=1)).isoformat(timespec="seconds")
    out = {}
    for key in r.DIRECTORY:
        if subprocess.check_output(["git", "ls-tree", rev, "--", r.DIRECTORY[key]]):
            raise ValueError(f"{r.DIRECTORY[key]} already exists")
        out.update(split(read(rev, key), key, until))
    # Remove only exact entries for emitted outputs. Preserve independent
    # ignores, including patterns and paths which have outlived their job.
    emitted = {"/" + p for p in r.outputs(r.combine(out, r.ARTIFACTS))}
    # A warm checkout must stay clean immediately after pulling, before its
    # first emission under the new rules. Move the old exact rules beside
    # their projects once. Future rows use only the checkout's local excludes.
    tracked = set(subprocess.check_output(["git", "ls-tree", "-r", "--name-only", rev], text=True).splitlines())
    projects = {Path(p).parent for p in tracked if Path(p).name in ("Cargo.toml", "lakefile.toml", "lakefile.lean")}
    top = {p.partition("/")[0] for p in tracked if "/" in p}
    moved, relocated = defaultdict(list), set()
    for output in sorted(emitted):
        path = Path(output[1:])
        # Never put a tracked rule inside a generated directory. A root
        # product with no tracked parent keeps its anchored top-level rule.
        if len(path.parts) == 1 or path.parts[0] not in top:
            continue
        project = next((d for d in path.parents if d in projects and d.parts), Path(path.parts[0]))
        moved[str(project / ".gitignore")].append(output[len(str(project)) + 1:] + "\n")
        relocated.add(output)
    lines = read(rev, ".gitignore").splitlines(keepends=True)
    keep = (line for line in lines if not line.startswith("# emit-all ("))
    kept = "".join(line for line in keep if line.rstrip("\n") not in relocated)
    out[".gitignore"] = re.sub(r"\n{3,}", "\n\n", kept).rstrip("\n") + "\n"
    for path, rules in moved.items():
        prior = read(rev, path) if path in tracked else ""
        prefix = prior + ("\n" if prior and not prior.endswith("\n") else "")
        out[path] = prefix + "# Outputs present before the registry split. New jobs use scripts/emit-all.\n" + "".join(rules)
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--base", required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--cutover", action="store_true")
    mode.add_argument("--added", nargs=2, metavar=("TABLE", "COPY"))
    p.add_argument("dest", type=Path)
    args = p.parse_args()
    rev = subprocess.check_output(["git", "rev-parse", "--verify", "--end-of-options", args.base + "^{commit}"],
                                  text=True).strip()
    if args.cutover:
        files = cutover(rev)
    else:
        name, copy = args.added
        key = {"gates": r.GATES, "artifacts": r.ARTIFACTS}[name]
        files = split(r.additions(read(rev, key), Path(copy).read_text()), key)
    args.dest.mkdir(parents=True)
    for path, text in files.items():
        target = args.dest / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text)
        print(path)


if __name__ == "__main__":
    main()
