#!/usr/bin/env python3
"""Audit the theorem boxes against Git and replay their extraction with Lake."""
import argparse
import collections
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
TEX = HERE / "generated_theorems.tex"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PROJECT = {"Dsig": "dsig-v2", "PanZk": "panzk", "Solana": "panzk",
           "RvLift": "rvlift", "SolanaLift": "solana-lift"}
HEADER = "% ExtractTheorems.lean — compiled signatures\n"
END = "% end of compiled signatures\n"
TARGET = re.compile(r'  \("([A-Za-z]+)", `([\w.]+), `([\w.]+)\),?')
SOURCE = re.compile(r"% source ([\w./-]+\.lean) ([0-9a-f]{40})\n")
BOX = re.compile(
    r"% theorem ([A-Za-z]+) ([\w.]+) ([\w.]+) \[([\w.,]*)\]\n"
    r"\\newcommand\{\\Lean\1\}\{\\begin\{leanbox\}\\typeout\{MosaicBox-\1\}\n"
    r"(theorem\\ .*?)\n\\end\{leanbox\}\}\n", re.S)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def inventory():
    code = (HERE / "ExtractTheorems.lean").read_text()
    data = code.split("Name × Name) := #[\n", 1)[-1].split("\n]", 1)[0]
    rows = []
    for line in data.splitlines():
        m = TARGET.fullmatch(line)
        require(m, f"bad target line {line!r}")
        rows.append(m.groups())
    require(rows and len({r[0] for r in rows}) == len(rows)
            and len({r[2] for r in rows}) == len(rows), "empty or duplicate theorem inventory")
    imports = (HERE / "PaperImports.lean").read_text()
    modules = re.findall(r"^import ([\w.]+)$", imports, re.M)
    require(modules == ["ExtractTheorems"] + sorted({r[1] for r in rows}), "wrong static import list")
    return rows


def parse(data, targets):
    require(data.startswith(HEADER), "missing extractor header")
    pos = len(HEADER)
    sources = {}
    while m := SOURCE.match(data, pos):
        path, blob = m.groups()
        require(path not in sources and ".." not in path and
                path.startswith(tuple(p + "/lean/" for p in PROJECT.values())),
                f"bad or duplicate path {path}")
        sources[path] = blob
        pos = m.end()
    for label, module, decl in targets:
        m = BOX.match(data, pos)
        require(m and m.groups()[:3] == (label, module, decl), f"wrong box or declaration for {label}")
        path = PROJECT[module.split(".")[0]] + "/lean/" + module.replace(".", "/") + ".lean"
        require(path in sources, f"missing defining source for {decl}")
        axs = m[4].split(",") if m[4] else []
        require(axs == sorted(set(axs)) and set(axs) <= ALLOWED, f"invalid axioms of {decl}: {axs}")
        name = decl.replace("_", r"\_").replace(".", r".\allowbreak{}")
        require(m[5].startswith("theorem\\ " + name + "\\")
                and "\\begin{" not in m[5] and "\\end{" not in m[5],
                f"wrong printed theorem name or invalid body for {label}")
        pos = m.end()
    require(data[pos:] == END, "extra or malformed material after the last box")
    return sources


def manuscript(targets):
    # Each invocation stands alone, in the body. Count commands even in
    # macro definitions so accidental redefinitions cannot pass this check.
    main = re.sub(r"(?<!\\)%.*", "", (HERE / "main.tex").read_text())
    require(main.count(r"\input{generated_theorems}") == 1, "include generated_theorems exactly once")
    require(r"\begin{leanbox}" not in main, "handwritten leanbox")
    body = main.split(r"\begin{document}", 1)[-1].split(r"\end{document}", 1)[0]
    expected = collections.Counter(t[0] for t in targets)
    for uses in (re.findall(r"\\Lean([A-Za-z]+)", main),
                 re.findall(r"^\\Lean([A-Za-z]+)\s*$", body, re.M)):
        actual = collections.Counter(uses)
        require(actual == expected, f"missing {expected - actual}, unexpected {actual - expected}")
    meta = json.loads((HERE / "hexagon_meta.json").read_text())
    plain = " ".join(body.split())
    require(meta["title"] in plain and meta["abstract"] in plain, "title or abstract differs from metadata")


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def audit_git(sources, revision):
    commit = git("rev-parse", "--verify", revision + "^{commit}").decode().strip()
    # Pin the inventory and package configuration as well as the printed bytes.
    files = [TEX, HERE / "ExtractTheorems.lean", HERE / "PaperImports.lean", HERE / "lakefile.lean",
             HERE / "lake-manifest.json", HERE / "lean-toolchain"]
    expected = {}
    packages = "solana-lift/lean/.lake/packages/"
    manifest = json.loads((HERE / "lake-manifest.json").read_text())
    pins = {p["name"]: p["rev"] for p in manifest["packages"] if p["type"] == "git"}
    for name, blob in sources.items():
        if name.startswith(packages):
            package, path = name[len(packages):].split("/", 1)
            dep = ROOT / packages / package
            pinned = pins[package]
            require(git("-C", dep, "rev-parse", f"{pinned}:{path}").decode().strip() == blob,
                    f"wrong dependency hash for {name}")
            require(git("-C", dep, "hash-object", "--no-filters", path).decode().strip() == blob,
                    f"modified dependency source {name}")
        else:
            expected[name] = blob
    for f in files:
        expected[f.relative_to(ROOT).as_posix()] = git("hash-object", "--no-filters", str(f)).decode().strip()
    tree = {}
    for row in git("ls-tree", "-r", commit, "--", *expected).decode().splitlines():
        info, p = row.split("\t")
        tree[p] = info.split()[2]
    bad = [p for p, h in expected.items() if tree.get(p) != h]
    require(not bad, f"missing or changed at {commit}: " + ", ".join(bad))
    return commit


def replay(targets):
    # The frontend reads these compiled roots when it elaborates PaperImports.
    modules = sorted({"+" + m for _, m, _ in targets})
    subprocess.run(["lake", "build", *modules], cwd=HERE, stdout=sys.stderr, check=True)
    actual = subprocess.check_output(["lake", "exe", "extract-theorems"], cwd=HERE)
    require(actual == TEX.read_bytes(), "compiled signatures, axioms or source hashes differ")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rev", default="HEAD", help="Git commit to audit (default HEAD)")
    parser.add_argument("--tex-log", type=Path, help="also check the expanded boxes in a fresh pdflatex log")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--offline", action="store_true", help="Git and structure only, without Lake")
    mode.add_argument("--replay-only", action="store_true", help="compiled comparison in a build overlay, without Git audit")
    args = parser.parse_args()
    targets = inventory()
    sources = parse(TEX.read_text(), targets)
    manuscript(targets)
    checks = []
    if args.tex_log:
        marks = re.findall(r"^MosaicBox-([A-Za-z]+)$", args.tex_log.read_text(errors="replace"), re.M)
        require(collections.Counter(marks) == collections.Counter(t[0] for t in targets),
                "TeX did not expand every theorem once")
        checks.append("TeX expansion")
    if not args.replay_only:
        checks.append("Git " + audit_git(sources, args.rev))
    if not args.offline:
        replay(targets)
        checks.append("compiled replay")
    print(f"{len(targets)} theorems, {len(sources)} source blobs, " + ", ".join(checks))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as e:
        sys.exit(f"claim verification failed: {e}")
