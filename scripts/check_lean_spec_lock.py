#!/usr/bin/env python3
"""Spec-lock, Lean anti-cheat and protected-constructions gate.

    python3 scripts/check_lean_spec_lock.py --check              # all source gates (+ MetaM artifact gate on built trees)
    python3 scripts/check_lean_spec_lock.py --lock <relpath>...  # record/refresh a spec hash
    python3 scripts/check_lean_spec_lock.py --axioms [<root>...] # #print-axioms gate (built trees)
    python3 scripts/check_lean_spec_lock.py --artifacts [<pkg>.] # MetaM kernel-type artifact->semantics gate (built trees)
    python3 scripts/check_lean_spec_lock.py --self-test          # negative-probe self-test of MetaM ArtifactGate
    python3 scripts/check_lean_spec_lock.py --kats [<exe>...]    # compiled known-answer checks
    python3 scripts/check_lean_spec_lock.py --tighten            # drop baseline slack that vanished

State lives in scripts/lean_spec_locks.json:

* ``spec_locks``: relpath -> SHA-256 of a Lean spec file. A spec is the statement the proofs and the
  Rust are held to; changing it is a decision, so the check fails until someone re-runs ``--lock``
  for that file on purpose.
* ``anticheat``: the proof directories scanned, the forbidden tokens, and the baseline exceptions
  as ``{file, token, max, reason}``. A file may hold at most ``max`` occurrences of ``token``; any
  other occurrence anywhere fails. Comments and string literals are stripped first, so prose that
  says "no sorry" is not a hit. Exceptions are added by hand with a reason, never by this script;
  ``--tighten`` only lowers ``max`` (or drops an entry) when occurrences went away.
* ``protected_constructions``: research constructions that must stay on disk (review 2026-12-08
  section 7). Each entry is a non-empty file and, for a Rust module, is declared with ``mod`` in its
  crate root, so a file that is present but no longer compiled also fails. An entry may carry
  ``module_declaration: "pending"`` only while a restored module awaits its crate-root wiring lane;
  that explicit marker degrades the check to file existence/non-emptiness for that one file.
* ``axiom_roots``: Lean packages and root modules for ``--axioms``. That mode needs built
  ``.olean`` files, so it is separate from ``--check``; it runs
  ``scripts/lean_axiom_gate/AxiomGate.lean`` and fails if any theorem under the root depends on an
  axiom outside ``propext``, ``Classical.choice``, ``Quot.sound``.
* ``kat_exes``: Lean executables that run the known-answer and falsifier checks compiled (they are
  not theorems; as ``#guard`` they cost the build minutes of interpreter time). ``--kats`` runs
  ``lake exe <exe>`` in each package and fails on a nonzero exit.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from collections import Counter
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
STATE = REPO / "scripts" / "lean_spec_locks.json"
AXIOM_GATE = REPO / "scripts" / "lean_axiom_gate" / "AxiomGate.lean"
ARTIFACT_GATE = REPO / "scripts" / "lean_artifact_gate" / "ArtifactGate.lean"
SKIP_DIRS = {".lake", "build", "lake-packages", ".git"}


def find_lake() -> str | None:
    found = shutil.which("lake")
    if found:
        return found
    elan_lake = Path.home() / ".elan" / "bin" / "lake"
    if elan_lake.is_file():
        return str(elan_lake)
    return None


def load_state() -> dict:
    with STATE.open(encoding="utf-8") as f:
        return json.load(f)


def save_state(state: dict) -> None:
    STATE.write_text(json.dumps(state, indent=2, sort_keys=False) + "\n", encoding="utf-8")


def sha256_of(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rel(path: Path) -> str:
    return path.resolve().relative_to(REPO).as_posix()


# ---------------------------------------------------------------- spec locks


def check_spec_locks(state: dict) -> list[str]:
    errors = []
    for relpath, want in sorted(state["spec_locks"].items()):
        p = REPO / relpath
        if not p.is_file():
            errors.append(f"spec-lock: {relpath} is locked but missing")
            continue
        have = sha256_of(p)
        if have != want:
            errors.append(
                f"spec-lock: {relpath} changed (locked {want[:16]}..., now {have[:16]}...); "
                f"if the spec change is intended, re-lock it: --lock {relpath}"
            )
    return errors


def do_lock(state: dict, paths: list[str]) -> int:
    for raw in paths:
        p = (Path.cwd() / raw) if not Path(raw).is_absolute() else Path(raw)
        if not p.is_file():
            p = REPO / raw
        if not p.is_file() or p.suffix != ".lean":
            print(f"--lock: {raw} is not a Lean file", file=sys.stderr)
            return 2
        r = rel(p)
        old = state["spec_locks"].get(r)
        new = sha256_of(p)
        state["spec_locks"][r] = new
        print(f"locked {r} {new}" + ("" if old in (None, new) else f" (was {old})"))
    state["spec_locks"] = dict(sorted(state["spec_locks"].items()))
    save_state(state)
    return 0


# ---------------------------------------------------------------- anti-cheat scan


def strip_lean(src: str) -> str:
    """Blank out comments (``--``, nested ``/- -/`` incl. doc comments) and string literals,
    keeping newlines so line numbers survive."""
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        if src.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth > 0 and src.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth > 0:
            if src[i] == "\n":
                out.append("\n")
            i += 1
            continue
        c = src[i]
        if c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                if src[j] == "\\":
                    j += 1
                if j < n and src[j] == "\n":
                    out.append("\n")
                j += 1
            out.append('""')
            i = j + 1
            continue
        if c == "'" and i + 2 < n and src[i + 2] == "'":  # char literal such as '"'
            out.append("' '")
            i += 3
            continue
        out.append(c)
        i += 1
    return "".join(out)


def token_regex(tokens: list[str]) -> re.Pattern[str]:
    words = [re.escape(t) for t in tokens if not t.startswith("@[")]
    attrs = [re.escape(t[2:].rstrip("]")) for t in tokens if t.startswith("@[")]
    parts = []
    if words:
        parts.append(r"(?<![\w.'])(?P<w>" + "|".join(words) + r")(?![\w'])")
    if attrs:
        # `@[extern "x"]`, `@[inline, extern "x"]`, ...
        parts.append(r"@\[[^\]]*?(?<![\w.])(?P<a>" + "|".join(attrs) + r")(?![\w'])")
    return re.compile("|".join(parts))


def scan(state: dict) -> Counter:
    ac = state["anticheat"]
    rx = token_regex(ac["tokens"])
    hits: Counter = Counter()
    for root in ac["roots"]:
        base = REPO / root
        if not base.is_dir():
            hits[(root, "<missing root>")] += 1
            continue
        for dp, dn, fn in os.walk(base):
            dn[:] = sorted(d for d in dn if d not in SKIP_DIRS)
            for f in fn:
                if not f.endswith(".lean"):
                    continue
                p = Path(dp) / f
                raw = p.read_text(encoding="utf-8")
                if not rx.search(raw):  # stripping only removes hits, so no raw hit means none
                    continue
                text = strip_lean(raw)
                for m in rx.finditer(text):
                    tok = m.group("w") if m.groupdict().get("w") else f"@[{m.group('a')}]"
                    hits[(rel(p), tok)] += 1
    return hits


def check_anticheat(state: dict) -> tuple[list[str], list[str]]:
    hits = scan(state)
    allowed = {(e["file"], e["token"]): e["max"] for e in state["anticheat"]["exceptions"]}
    errors, slack = [], []
    for (f, tok), count in sorted(hits.items()):
        if tok == "<missing root>":
            errors.append(f"anticheat: proof root {f} does not exist")
            continue
        cap = allowed.get((f, tok), 0)
        if count > cap:
            errors.append(f"anticheat: {f}: {count} x `{tok}` (baseline allows {cap})")
    for (f, tok), cap in sorted(allowed.items()):
        have = hits.get((f, tok), 0)
        if have < cap:
            slack.append(f"anticheat: baseline {f} `{tok}` allows {cap}, tree has {have}; run --tighten")
    return errors, slack


def do_tighten(state: dict) -> int:
    hits = scan(state)
    kept = []
    for e in state["anticheat"]["exceptions"]:
        have = hits.get((e["file"], e["token"]), 0)
        if have == 0:
            print(f"dropped {e['file']} `{e['token']}`")
            continue
        if have < e["max"]:
            print(f"lowered {e['file']} `{e['token']}` {e['max']} -> {have}")
            e["max"] = have
        kept.append(e)
    state["anticheat"]["exceptions"] = kept
    save_state(state)
    return 0


# ---------------------------------------------------------------- protected constructions


def crate_root_for(p: Path) -> Path | None:
    for parent in p.parents:
        if parent.name == "src":
            for root in ("lib.rs", "main.rs"):
                if (parent / root).is_file():
                    return parent / root
            return None
        if parent == REPO:
            return None
    return None


def check_constructions(state: dict) -> list[str]:
    errors = []
    for entry in state["protected_constructions"]:
        relpath = entry["path"]
        p = REPO / relpath
        if not p.is_file():
            errors.append(f"construction: {relpath} ({entry['name']}) is missing; recover from git, do not drop it")
            continue
        if p.stat().st_size == 0 or not p.read_text(encoding="utf-8", errors="replace").strip():
            errors.append(f"construction: {relpath} ({entry['name']}) is empty")
            continue
        if p.suffix == ".rs" and p.name not in ("lib.rs", "main.rs", "mod.rs"):
            root = crate_root_for(p)
            if root is None or root.parent != p.parent:
                continue  # nested module: declared by its parent module, not the crate root
            mod = p.stem
            decl = re.compile(rf"^\s*(?:#\[[^\]]*\]\s*)*(?:pub(?:\([^)]*\))?\s+)?mod\s+{re.escape(mod)}\s*;", re.M)
            if not decl.search(root.read_text(encoding="utf-8")):
                if entry.get("module_declaration") == "pending":
                    continue
                errors.append(f"construction: {relpath} is on disk but `mod {mod};` is gone from {rel(root)}")
    return errors


# ---------------------------------------------------------------- axioms & artifact gate (built trees)


def run_axioms(state: dict, only: list[str]) -> list[str]:
    lake_bin = find_lake() or "lake"
    errors = []
    roots = state["axiom_roots"]
    if only:
        roots = [r for r in roots if r["package"] in only or r["module"] in only]
        if not roots:
            return [f"axioms: no axiom_roots entry matches {only}"]
    for r in roots:
        pkg = REPO / r["package"]
        cmd = [lake_bin, "env", "lean", "--run", str(AXIOM_GATE), r["module"], *r.get("prefixes", [])]
        proc = subprocess.run(cmd, cwd=pkg, capture_output=True, text=True)
        out = (proc.stdout + proc.stderr).strip()
        print(out)
        if proc.returncode != 0:
            errors.append(f"axioms: {r['package']} {r['module']} rc={proc.returncode}")
    return errors


def run_kats(state: dict, only: list[str]) -> list[str]:
    lake_bin = find_lake() or "lake"
    errors = []
    exes = [k for k in state.get("kat_exes", []) if not only or k["exe"] in only or k["package"] in only]
    if only and not exes:
        return [f"kats: no kat_exes entry matches {only}"]
    for k in exes:
        proc = subprocess.run([lake_bin, "exe", k["exe"]], cwd=REPO / k["package"], capture_output=True, text=True)
        out = (proc.stdout + proc.stderr).strip()
        print(out)
        if proc.returncode != 0:
            errors.append(f"kats: {k['package']} {k['exe']} rc={proc.returncode}")
    return errors


def run_artifact_self_test() -> list[str]:
    if not ARTIFACT_GATE.is_file():
        return [f"artifact-gate: {rel(ARTIFACT_GATE)} is missing"]
    lake_bin = find_lake()
    if lake_bin is None:
        return ["artifact-gate: `lake` binary not found on PATH or ~/.elan/bin/lake"]
    cwd = REPO / "panzk" / "lean" if (REPO / "panzk" / "lean").is_dir() else REPO
    proc = subprocess.run(
        [lake_bin, "env", "lean", "--run", str(ARTIFACT_GATE), "--self-test"],
        cwd=cwd,
        capture_output=True,
        text=True,
    )
    out = (proc.stdout + proc.stderr).strip()
    if out:
        print(out)
    if proc.returncode != 0:
        return [f"artifact-gate --self-test failed (rc={proc.returncode})"]
    return []


def check_artifact_theorems(
    state: dict,
    only: list[str] | None = None,
    require_built: bool = False,
) -> tuple[list[str], int]:
    entries = state.get("artifact_theorems", [])
    if only:
        entries = [
            e
            for e in entries
            if e.get("package") in only or e.get("module") in only or e.get("theorem") in only
        ]
        if not entries:
            return [f"artifact-gate: no artifact_theorems entry matches {only}"], 0

    if not ARTIFACT_GATE.is_file():
        return [f"artifact-gate: {rel(ARTIFACT_GATE)} is missing"], 0

    errors: list[str] = []
    by_pkg: dict[str, list[dict]] = {}
    for idx, entry in enumerate(entries):
        pkg = entry.get("package", "").strip()
        mod = entry.get("module", "").strip()
        thm = entry.get("theorem", "").strip()
        art = entry.get("artifact_const", "").strip()
        tgt = entry.get("target_const", "").strip()
        if not (pkg and mod and thm and art and tgt):
            errors.append(f"artifact-gate: entry #{idx} has empty required field(s): {entry}")
            continue
        if art == tgt:
            errors.append(f"artifact-gate: {thm}: artifact_const and target_const must be distinct ({art})")
            continue
        pkg_dir = REPO / pkg
        if not pkg_dir.is_dir():
            errors.append(f"artifact-gate: {thm}: package dir {pkg} does not exist")
            continue
        src_path = pkg_dir / Path(*mod.split(".")).with_suffix(".lean")
        if not src_path.is_file():
            errors.append(f"artifact-gate: {thm}: module source {rel(src_path)} does not exist")
            continue
        by_pkg.setdefault(pkg, []).append(entry)

    if errors:
        return errors, 0

    lake_bin = find_lake()
    checked = 0
    for pkg, pkg_entries in sorted(by_pkg.items()):
        pkg_dir = REPO / pkg
        olean_root = pkg_dir / ".lake" / "build" / "lib" / "lean"
        built_entries: list[dict] = []
        missing_oleans: list[str] = []
        for e in pkg_entries:
            olean_p = olean_root / Path(*e["module"].split(".")).with_suffix(".olean")
            if olean_p.is_file():
                built_entries.append(e)
            else:
                missing_oleans.append(rel(olean_p))
        if missing_oleans:
            if require_built:
                uniq_missing = list(dict.fromkeys(missing_oleans))
                errors.append(
                    f"artifact-gate: {pkg} missing compiled .olean(s): {', '.join(uniq_missing)} "
                    "(build Lean package first)"
                )
                continue
            print(
                f"artifact-gate: {pkg}: {len(pkg_entries) - len(built_entries)} manifest entries schema-valid "
                f"(skipping .olean MetaM check on unbuilt module(s) on this host; run --artifacts on built tree)"
            )
        if not built_entries:
            continue
        if lake_bin is None:
            errors.append(f"artifact-gate: `lake` binary not found to inspect {pkg}/.lake/build")
            continue
        mods = list(dict.fromkeys(e["module"] for e in built_entries))
        triples = [f"{e['theorem']}:{e['artifact_const']}:{e['target_const']}" for e in built_entries]
        cmd = [lake_bin, "env", "lean", "--run", str(ARTIFACT_GATE), ",".join(mods), *triples]
        proc = subprocess.run(cmd, cwd=pkg_dir, capture_output=True, text=True)
        out = (proc.stdout + proc.stderr).strip()
        if out:
            print(out)
        if proc.returncode != 0:
            errors.append(f"artifact-gate: {pkg} MetaM verification failed (rc={proc.returncode})")
        else:
            checked += len(built_entries)
    return errors, checked


# ---------------------------------------------------------------- main


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", action="store_true", help="spec locks + anti-cheat scan + protected constructions + artifact gate")
    ap.add_argument("--lock", nargs="+", metavar="RELPATH", help="record the SHA-256 of these Lean spec files")
    ap.add_argument("--axioms", nargs="*", metavar="ROOT", help="run the axiom gate on built trees (all axiom_roots if none named)")
    ap.add_argument("--artifacts", nargs="*", metavar="TARGET", help="run the MetaM artifact->semantics gate on built trees")
    ap.add_argument("--self-test", action="store_true", help="run MetaM ArtifactGate negative-probe self-test (catches Theatre of Teeth)")
    ap.add_argument("--kats", nargs="*", metavar="EXE", help="run the compiled known-answer checks (all kat_exes if none named)")
    ap.add_argument("--tighten", action="store_true", help="lower anti-cheat baseline caps to what the tree now has")
    args = ap.parse_args()
    state = load_state()

    if args.lock:
        return do_lock(state, args.lock)
    if args.tighten:
        return do_tighten(state)
    if (
        not args.check
        and args.axioms is None
        and args.artifacts is None
        and not args.self_test
        and args.kats is None
    ):
        args.check = True

    errors: list[str] = []
    if args.self_test:
        errors += run_artifact_self_test()
    if args.check:
        errors += check_spec_locks(state)
        ac_errors, slack = check_anticheat(state)
        errors += ac_errors
        errors += check_constructions(state)
        art_errors, art_checked = check_artifact_theorems(state, require_built=False)
        errors += art_errors
        for s in slack:
            print(s)
        print(
            f"spec-lock: {len(state['spec_locks'])} specs, "
            f"anticheat: {len(state['anticheat']['roots'])} roots / {len(state['anticheat']['exceptions'])} baseline exceptions, "
            f"constructions: {len(state['protected_constructions'])} entries, "
            f"artifact-theorems: {len(state.get('artifact_theorems', []))} manifest ({art_checked} .olean-verified)"
        )
    if args.axioms is not None:
        errors += run_axioms(state, args.axioms)
    if args.artifacts is not None:
        art_errors, _ = check_artifact_theorems(state, only=args.artifacts, require_built=True)
        errors += art_errors
    if args.kats is not None:
        errors += run_kats(state, args.kats)

    for e in errors:
        print("FAIL " + e, file=sys.stderr)
    print("OK" if not errors else f"{len(errors)} failure(s)")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
