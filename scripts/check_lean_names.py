#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""check_lean_names.py [<rev>] [--with <file.lean>...]: can the modules of each Lean library be imported together, in that commit (HEAD)?

Two modules of one library that declare the same name are green alone, and whatever imports both does not build: the statement audit imports
all of a library and stops there. A module that is imported and that nobody has is found as well. `--with` lays files of the checkout over the
commit: ask before you land a helper. It reads text alone, so a name that a macro or an attribute makes is not seen. Some seconds.
"""
import collections
import io
import os
import re
import subprocess
import sys
import tarfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DECL = re.compile(r"\s*(?:@\[[^\]]*\]\s*)*((?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|local)\s+)*)"
                  r"(?:def|theorem|lemma|structure|inductive|abbrev|class|opaque|axiom)\s+([^\s:({\[]+)")


# Imported, and in another repository: `Captured` reads a Solana client (AGENTS.md, "Whole-tree verdict").
ELSEWHERE = {"Solana.Alpenglow"}


def git(*args):
    return subprocess.run(["git", "-C", ROOT, *args], check=True, capture_output=True).stdout


def bare(text):
    """The text without its comments and strings, each line where it was."""
    out, depth, i = [], 0, 0
    for m in re.finditer(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"', text):
        if m.start() < i:
            continue
        if depth == 0:
            out.append(text[i:m.start()])
        else:
            out.append("\n" * text.count("\n", i, m.start()))
        t, i = m.group(), m.end()
        if t == "/-":
            depth += 1
        elif t == "-/":
            depth = max(0, depth - 1)
        else:
            if depth and "-/" in t:        # a comment's end behind two dashes or a quotation mark
                i = m.start() + t.index("-/")
            out.append("\n" * text.count("\n", m.start(), i))
    return "".join(out) + (text[i:] if depth == 0 else "")


def declared(text):
    spaces = []
    for line in bare(text).split("\n"):
        if m := re.match(r"\s*namespace\s+(\S+)", line):
            spaces.append(m[1])
        elif re.match(r"\s*(?:(?:noncomputable|public)\s+)*(?:section|mutual)\b", line):
            spaces.append("")
        elif re.match(r"\s*end\b\s*\S*\s*$", line) and spaces:
            spaces.pop()
        elif (m := DECL.match(line)) and "private" not in m[1]:
            yield m[2].removeprefix("_root_.") if m[2].startswith("_root_.") else ".".join([s for s in spaces if s] + [m[2]])


def main():
    args = sys.argv[1:]
    own = args[args.index("--with") + 1:] if "--with" in args else []
    rev = (args[:args.index("--with")] if own or "--with" in args else args) or ["HEAD"]
    names = git("ls-tree", "-r", "--name-only", rev[0]).decode().split("\n")
    lakefiles = [n for n in names if os.path.basename(n) in ("lakefile.toml", "lakefile.lean")]
    projects = sorted({os.path.dirname(n) for n in lakefiles}, key=len, reverse=True)
    # A module is named from its project's directory, or from any that a library names (`srcDir`): then a file is several modules.
    roots = {os.path.normpath(os.path.join(os.path.dirname(n), d)) for n in lakefiles
             for d in [".", *re.findall(r"\bsrcDir\s*:?=\s*\"([^\"]+)\"", git("show", f"{rev[0]}:{n}").decode())]}
    files = {}
    with tarfile.open(fileobj=io.BytesIO(git("archive", rev[0], *projects))) as tar:
        for m in tar:
            if m.name.endswith(".lean"):
                files[m.name] = tar.extractfile(m).read().decode()
    for f in own:
        path = os.path.relpath(os.path.abspath(f), ROOT)
        files[path] = open(f).read()
    where, there, libraries, imports = collections.defaultdict(dict), set(ELSEWHERE), set(), []
    for path, text in sorted(files.items()):
        project = next((p for p in projects if path.startswith(p + "/")), None)
        for root in (r for r in roots if path.startswith(r + "/")):
            there.add(path[len(root) + 1:-5].replace("/", "."))
        module = path[len(project) + 1:-5].replace("/", ".") if project else ""
        library = module.split(".")[0]
        if not project or library in ("lakefile", "scripts"):
            continue
        libraries.add(library)
        imports += [(path, i) for i in re.findall(r"^(?:public )?(?:meta )?import (?:all )?(\S+)", text, re.M)]
        for name in declared(text):
            where[project, library, name].setdefault(module, path)
    bad = [f"{name}: declared in {', '.join(sorted(at.values()))}" for (_, _, name), at in sorted(where.items()) if len(at) > 1 and name != "main"]
    bad += [f"{path}: imports {i}, which is no module here" for path, i in imports if i.split(".")[0] in libraries and i not in there]
    print("\n".join(bad + [f"{len(files)} Lean files, {len(bad)} that keep a library from being imported whole"]))
    return bool(bad)


if __name__ == "__main__":
    sys.exit(main())
