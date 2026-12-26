#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Every name that a comment cites in the other language is there.

Much of the Rust is held to Lean by a comment alone: "(Lean `X`)" in Rust, "`module::function`" in Lean. This reads both kinds out of the tracked
sources and asks that the last part of the name is declared in the other language, and prints those that are not. It says nothing of whether the
two agree. Names of other projects are in scripts/cited_names_elsewhere.txt, and those
that were dead when this began, a list that only gets shorter: a name of it that nobody cites any more is an error too.

    scripts/check_cited_names.py [<rev>]     the working tree's tracked files, or a commit's
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REV = sys.argv[1] if len(sys.argv) > 1 else None
LEAN_IN_RUST = re.compile(r"\bLean(?:'s)?:?\s+`([A-Za-z_][\w.'₀-₉]*)`")
RUST_IN_LEAN = re.compile(r"`((?:[a-z_][a-z0-9_]*|[A-Z]\w*)(?:::(?:[A-Za-z_]\w*))+)(?:\([^`]*\))?`")
LEAN_NAME = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local|nonrec|public|meta)\s+)*"
                       r"(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom|namespace|section|syntax|macro|elab|class inductive|#tooth)\s+([^\s:({\[⦃]+)", re.M)
LEAN_PART = re.compile(r"^\s*(?:\|\s*|)([A-Za-z_][\w']*)", re.M)
RUST_NAME = re.compile(r'\b(?:fn|struct|enum|trait|type|const(?!\s+(?:unsafe\s+)?(?:extern\s+"C"\s+)?fn\b)|static|mod|union|macro_rules!)\s+(?:mut\s+)?([A-Za-z_]\w*)')
PRIMITIVE = re.compile(r"(?:std|core|alloc|str|[uif]\d+|usize)::")
RUST_WORD = re.compile(r"[A-Za-z_]\w*")


def sources():
    names = subprocess.run(["git", "ls-tree", "-r", "--name-only", REV] if REV else ["git", "ls-files"], cwd=ROOT, check=True, capture_output=True, text=True).stdout.split("\n")
    names = [n for n in names if n.endswith((".lean", ".rs"))]
    if not REV:
        for n in names:
            p = ROOT / n
            if p.is_file():
                yield n, p.read_text(errors="replace")
        return
    cat = subprocess.Popen(["git", "cat-file", "--batch"], cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    for n in names:
        cat.stdin.write(f"{REV}:{n}\n".encode())
        cat.stdin.flush()
        size = int(cat.stdout.readline().split()[2])
        yield n, cat.stdout.read(size + 1)[:-1].decode(errors="replace")


def main():
    lean, rust = {}, {}
    for name, text in sources():
        (lean if name.endswith(".lean") else rust)[name] = text
    in_lean, in_rust = set(), set()
    for name, t in lean.items():
        for d in LEAN_NAME.findall(t):
            in_lean.update(d.split("."))
        in_lean.update(LEAN_PART.findall(t))          # fields and constructors begin a line
        in_lean.update(re.findall(r"@\[[^\]]*\bexport\s+([A-Za-z_][\w']*)", t))  # C-ABI @[export name] symbols
        in_lean.update(re.findall(r'"([A-Za-z_][\w.]*)"', t))   # notations, and the names of regions
        in_lean.update(name[:-5].split("/"))          # modules
    for name, t in rust.items():
        code = re.sub(r"^\s*//.*$", "", t, flags=re.M)
        in_rust.update(RUST_NAME.findall(code))
        in_rust.update(w for m in re.findall(r"^\s*(?:pub(?:\([^)]*\))?\s+)?[A-Za-z_]\w*\s*(?:[:,({=]|$)", code, flags=re.M) for w in RUST_WORD.findall(m))
        in_rust.update(name[:-3].split("/"))
        in_rust.update(x.replace("-", "_") for x in name.split("/"))
    listed = ROOT / "scripts/cited_names_elsewhere.txt"
    elsewhere = {l.split()[0] for l in listed.read_text().splitlines() if l.strip() and not l.startswith("#")} if listed.exists() else set()
    bad, met = [], set()
    for name, t in rust.items():
        for m in LEAN_IN_RUST.finditer(re.sub(r"\n\s*//[/!]?", lambda x: "\n" + " " * (len(x[0]) - 1), t)):
            cited = m[1].rstrip(".")
            met.add(cited)
            # In capitals it is the name of a format, WPRG or SLBC.
            if cited not in elsewhere and not cited.isupper() and cited.split(".")[-1] not in in_lean:
                bad.append((name, t.count("\n", 0, m.start(1)) + 1, "Lean", cited))
    for name, t in lean.items():
        for m in RUST_IN_LEAN.finditer(t):
            cited = m[1]
            met.add(cited)
            if cited not in elsewhere and cited.split("::")[-1] not in in_rust and not PRIMITIVE.match(cited):
                bad.append((name, t.count("\n", 0, m.start(1)) + 1, "Rust", cited))
    for name, line, of, cited in sorted(bad):
        print(f"{name}:{line}: no {of} declaration of `{cited}`")
    for cited in sorted(elsewhere - met):
        print(f"scripts/cited_names_elsewhere.txt: nobody cites `{cited}` any more: take its line out")
    print(f"cited names: {len(bad)} that nobody declares" if bad else "cited names: all are declared or listed")
    return 1 if bad or elsewhere - met else 0


if __name__ == "__main__":
    sys.exit(main())
