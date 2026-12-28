#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""One view of workshop registries for checkouts, exports and immutable Git trees.

Each fragment is an ordinary TSV without a header. The original file holds
the preamble and any in-flight additions. Never sort or deduplicate individual
rows. Receipts hash the complete artifact table.
"""
import argparse
import difflib
import fcntl
import io
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

GATES = "scripts/integrator-gates.tsv"
ARTIFACTS = "scripts/artifacts.tsv"
DIRECTORY = {GATES: "scripts/gates.d", ARTIFACTS: "scripts/artifacts.d"}


def matches(path, registry):
    return path == registry or (path.endswith(".tsv") and path.rpartition("/")[0] == DIRECTORY[registry])


def paths(files, registry):
    return sorted(f for f in files if matches(f, registry))


MARKER = "# Put new rows in "


def additions(old, new):
    """Only additive edits can cross the cutover without operator input."""
    left, right = old.splitlines(), new.splitlines()
    out = []
    for kind, a, _, i, j in difflib.SequenceMatcher(None, left, right, autojunk=False).get_opcodes():
        if kind == "insert":
            out.extend(right[i:j])
        elif kind != "equal":
            raise ValueError(f"legacy row {a + 1} changed or disappeared. Edit its subject file instead")
    return "".join(line + "\n" for line in out)


def combine(texts, registry):
    """texts maps repository-relative paths to text. An absent registry is
    permitted for small fixtures and historical trees without that table."""
    legacy = texts.get(registry, "")
    if legacy.startswith(MARKER):
        legacy = legacy.partition("\n")[2]
    parts = [f for f in paths(texts, registry) if f != registry]
    if not parts:
        return legacy
    lines = legacy.splitlines(keepends=True)
    n = 0
    for line in lines:
        if line.strip() and not line.startswith("#") and not (registry == ARTIFACTS and line.startswith("name\t")):
            break
        n += 1
    chunks = ["".join(lines[:n]), *(texts[f] for f in parts), "".join(lines[n:])]
    return "".join(s if s.endswith("\n") else s + "\n" for s in chunks if s)


def workspace_paths(root, registry):
    root = Path(root)
    old = root / registry
    if old.exists():
        yield old
    yield from sorted((root / DIRECTORY[registry]).glob("*.tsv"))


def workspace(root, registry):
    texts = {}
    for p in workspace_paths(root, registry):
        if p.is_symlink():
            raise ValueError(f"registry must be a regular file: {p}")
        texts[p.relative_to(root).as_posix()] = p.read_text(encoding="utf-8")
    if not texts:
        raise FileNotFoundError(f"no {registry} or {DIRECTORY[registry]}/*.tsv in {root}")
    return combine(texts, registry)


def batch_blobs(repo, ids):
    """Read blobs in request order, including repeated object IDs.

    With two pipes, Git can block writing the first large reply while Python
    is still writing IDs on macOS. Finish the small request before starting
    Git so only the reply needs a pipe.
    """
    lane = os.environ.get("SWARM_LANE")
    scratch = Path.home() / "claude-tmp" / lane if lane else None
    with tempfile.TemporaryFile(dir=scratch if scratch and scratch.is_dir() else None) as request:
        request.writelines(oid + b"\n" for oid in ids)
        request.seek(0)
        return io.BytesIO(subprocess.check_output(
            ["git", "-C", str(repo), "cat-file", "--batch"], stdin=request, stderr=subprocess.PIPE))


def at(repo, rev, registry):
    """Read both forms at one revision. Two Git calls even for 1000 pieces."""
    cmd = ["git", "-C", str(repo)]
    tree = subprocess.check_output([*cmd, "ls-tree", "-rz", rev, "--", registry, DIRECTORY[registry]], stderr=subprocess.PIPE)
    ids = {}
    for entry in tree.split(b"\0"):
        if entry:
            meta, path = entry.split(b"\t", 1)
            if matches(path.decode(), registry):
                ids[path.decode()] = meta.split()[2]
    if not ids:
        return ""
    data = batch_blobs(repo, ids.values())
    texts = {}
    for f in ids:
        header = data.readline().split()
        if len(header) != 3 or header[:2] != [ids[f], b"blob"]:
            raise ValueError(f"missing registry blob for {f} at {rev}")
        size = int(header[2])
        raw = data.read(size)
        if len(raw) != size or data.read(1) != b"\n":
            raise ValueError(f"truncated registry blob for {f} at {rev}")
        texts[f] = raw.decode()
    return combine(texts, registry)


def outputs(manifest):
    for line in manifest.splitlines():
        if line.strip() and not line.startswith(("#", "name\t")):
            fields = line.split("\t")
            if len(fields) != 8:
                raise ValueError(f"expected eight columns for job {fields[0]}")
            for path in fields[5].split():
                if not re.fullmatch(r"[\w.+@/-]+", path) or set(path.removesuffix("/").split("/")) & {"", ".", "..", ".git"}:
                    raise ValueError(f"expected a literal repository output path: {path}")
                yield path


BEGIN = b"# BEGIN scripts/emit-all outputs\n"
END = b"# END scripts/emit-all outputs\n"


def sync_ignores(root, manifest):
    """Exclude only declared paths, locally. Exports and bare mirrors have
    no working-tree excludes. Leave everything outside our block intact."""
    root = Path(root)
    if not (root / ".git").exists():
        return
    env = {k: v for k, v in os.environ.items() if k not in {"GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_COMMON_DIR"}}
    name = subprocess.check_output(["git", "-C", str(root), "rev-parse", "--git-path", "info/exclude"],
                                   text=True, env=env).strip()
    file = root / name
    file.parent.mkdir(parents=True, exist_ok=True)
    block = BEGIN + "".join("/" + p + "\n" for p in sorted(set(outputs(manifest)))).encode() + END
    with (file.parent / "emit-all.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if file.is_symlink():
            raise ValueError(f"refusing to replace symlink {file}")
        old = file.read_bytes() if file.exists() else b""
        head, mark, rest = old.partition(BEGIN)
        _, stop, tail = rest.partition(END)
        if bool(mark) != bool(stop) or BEGIN in rest or END in head or END in tail:
            raise ValueError(f"damaged emit-all block in {file}")
        new = head + (b"\n" if head and not head.endswith(b"\n") else b"") + block + tail
        if new != old:
            with tempfile.NamedTemporaryFile(dir=file.parent, delete=False) as out:
                out.write(new)
                if file.exists():
                    os.fchmod(out.fileno(), file.stat().st_mode & 0o777)
            os.replace(out.name, file)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", choices=["gates", "artifacts"])
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--at", help="read a Git revision instead of the checkout")
    parser.add_argument("--sync-ignores", action="store_true")
    args = parser.parse_args()
    key = GATES if args.table == "gates" else ARTIFACTS
    text = at(args.root, args.at, key) if args.at else workspace(args.root, key)
    if args.sync_ignores:
        if args.at or key != ARTIFACTS:
            parser.error("--sync-ignores requires the working tree's artifacts")
        sync_ignores(args.root, text)
    sys.stdout.write(text)


if __name__ == "__main__":
    main()
