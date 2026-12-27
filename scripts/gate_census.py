#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Which tests of the Rust workspace no registered gate reaches, and which filters there reach no test.

  scripts/gate_census.py                 one line per crate: tests in no gate, of how many
  scripts/gate_census.py <crate>...      the names of those tests
  scripts/gate_census.py --filters       lines of the gates file with a filter that names no test; exit code 1 when there are any
  scripts/gate_census.py --json          all of it, for the integrator's verdict

It counts origin/main; `--at <commit>` counts another, and `--here` the files as they lie in this checkout, which in a shared one has
other lanes' tests that are not on main. The integrator's trees have no other than their commit's, and are read as they are.

It reads the sources: every function with a test attribute, found by walking the `mod` declarations of each cargo target, against the
filters as libtest matches them. Tests that a macro makes are not counted; `MADE` stands for them, so that a filter for them is not
called dead. An `#[ignore]`d test counts as reached only by a line that asks for ignored tests, and is counted by itself otherwise.
"""
import concurrent.futures as cf
import contextlib
import registries
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

# Comments, strings and characters first, so that a brace or an attribute inside one is nothing.
TOKEN = re.compile(r"""
    (?P<skip>//[^\n]*|b?r(?P<h>\#*)".*?"(?P=h)|b?"(?:[^"\\]|\\.)*"|b?'(?:[^'\\\n]|\\(?:x..|u\{[^}]*\}|.))')
  | (?P<block>/\*)
  | (?P<attr>\#!?\[)
  | (?P<mod>\bmod\s+(?:r\#)?(?P<modname>\w+)\s*(?P<modend>[;{]))
  | (?P<fn>\bfn\s+(?:r\#)?(?P<fnname>\w+|\$))
  | (?P<inc>\binclude!\s*\(\s*"(?P<incname>[^"]+)"\s*\))
  | (?P<open>\{) | (?P<close>\}) | (?P<semi>;)""", re.X | re.S)
STRING = re.compile(r'"((?:[^"\\]|\\.)*)"')
MADE = "$"                   # the name of a macro's `fn $name`
TEST = re.compile(r"^\s*(?:\w+::)*(?:test|rstest|test_case)\b")
IGNORED = re.compile(r"\s*(?:cfg_attr\s*\(\s*debug_assertions\s*,\s*)?ignore\b")      # the integrator's test profile has debug assertions


def block_end(s, i):
    """Behind the block comment that begins at `i`; they nest."""
    depth = 0
    for m in re.compile(r"/\*|\*/").finditer(s, i):
        depth += 1 if m[0] == "/*" else -1
        if not depth:
            return m.end()
    return len(s)


def bracket_end(s, i):
    """Behind the bracket opened just before `i`."""
    depth = 1
    for m in re.compile(r'"(?:[^"\\]|\\.)*"|[\[\]]').finditer(s, i):
        depth += {"[": 1, "]": -1}.get(m[0], 0)
        if not depth:
            return m.end()
    return len(s)


def features(attrs):
    """The features without which an item under these attributes is not compiled. `any` and `not` are left alone."""
    return frozenset(f for a in attrs if (m := re.match(r"\s*cfg\s*\((.*)\)\s*$", a, re.S)) and not re.search(r"\b(?:any|not)\s*\(", m[1])
                     for f in re.findall(r'\bfeature\s*=\s*"([^"]+)"', m[1]))


def walk(file, path, at, out, seen, needs=None, under=frozenset()):
    """The tests of `file`, whose items are at module `path`; a `mod x;` in it is looked for in the directory `at`.
    `needs`, where given, gets the features that a test is compiled with only, those of the modules around it (`under`) among them."""
    if (file, path) in seen or not file.is_file():
        return
    seen.add((file, path))
    gated = []                      # beside `stack`: the features each open brace asks for
    s, i, attrs, stack = file.read_text(errors="replace"), 0, [], []      # stack: what each open brace is, a module's name or None
    while m := TOKEN.search(s, i):
        i = m.end()
        mods = [x for x in stack if x]
        if m["block"]:
            i = block_end(s, m.start())
        elif m["attr"]:
            i = bracket_end(s, i)
            if not s.startswith("#!", m.start()):
                attrs.append(s[m.end():i - 1])
            elif not stack:
                under |= features([s[m.end():i - 1]])
        elif m["fn"]:
            if any(TEST.match(a) for a in attrs):
                out.append(("::".join([*path, *mods, m["fnname"]]), any(IGNORED.match(a) for a in attrs)))
                if needs is not None and (n := under.union(features(attrs), *gated)):
                    needs[out[-1][0]] = n
            attrs = []
        elif m["mod"]:
            named = next((STRING.search(a)[1] for a in attrs if re.match(r"\s*path\s*=", a)), None)
            asks = features(attrs)
            attrs = []
            if m["modend"] == "{":
                stack.append(m["modname"])
                gated.append(asks)
                continue
            # #[path] is from the file's own directory, or, inside an inline module, from where that module's files are.
            here = at.joinpath(*mods)
            if named:
                f = (here if mods else file.parent) / named
                walk(f, (*path, *mods, m["modname"]), f.parent, out, seen, needs, under.union(asks, *gated))
            else:
                f = here / f"{m['modname']}.rs"
                walk(f if f.is_file() else here / m["modname"] / "mod.rs", (*path, *mods, m["modname"]), here / m["modname"], out, seen, needs,
                     under.union(asks, *gated))
        elif m["inc"]:
            walk(file.parent / m["incname"], (*path, *mods), at, out, seen, needs, under.union(*gated))
        elif m["open"]:
            stack.append(None)
            gated.append(frozenset())
            attrs = []
        elif m["close"]:
            if stack:
                stack.pop()
                gated.pop()
            attrs = []
        elif m["semi"]:
            attrs = []


def rows(tree):
    for l in registries.workspace(tree, registries.GATES).splitlines():
        f = ["" if x == "-" else x for x in l.split("\t")]
        if l.strip() and not l.startswith("#") and len(f) == 8:
            yield l, f


def kind_of(t):
    return "lib" if any("lib" in k or k == "proc-macro" for k in t["kind"]) else t["kind"][0]


def packages(tree, manifest="Cargo.toml"):
    m = json.loads(subprocess.run(["cargo", "metadata", "--no-deps", "--offline", "--format-version", "1", "--manifest-path", str(tree / manifest)],
                                  capture_output=True, text=True, check=True, cwd=tree).stdout)
    return {p["name"]: p for p in m["packages"]}


def tests_of(pkg):
    """{(kind, target): [(test, ignored)]}"""
    out = {}
    for t in pkg["targets"]:
        if kind_of(t) in ("lib", "bin", "test", "example"):
            f = Path(t["src_path"])
            walk(f, (), f.parent, out.setdefault((kind_of(t), t["name"]), []), set())
    return out


def matches(tests, filters, args):
    """The tests that libtest runs of `tests` for a line's filters and arguments."""
    a, f = args.split(), filters.split()
    skip = [y for x, y in zip(a, a[1:]) if x == "--skip"]
    return {n for n, ignored in tests
            if (not f or any(x == n if "--exact" in a else x in n for x in f)) and not any(x in n for x in skip)
            and ("--ignored" in a and ignored or "--include-ignored" in a or "--ignored" not in a and not ignored)}


def census(tree, only=()):
    """`only`: of these crates and no others."""
    ws, own = {c: p for c, p in packages(tree).items() if not only or c in only}, {}
    with cf.ProcessPoolExecutor(4) as ex:                # the largest first, for they take most of the time
        big = sorted(ws, key=lambda c: -sum(f.stat().st_size for f in Path(ws[c]["manifest_path"]).parent.glob("src/**/*.rs")))
        tests = dict(zip(big, ex.map(tests_of, [ws[c] for c in big])))
    got, dead = {}, []
    for line, (_, crate, target, _, filters, _, _, args) in rows(tree):
        if crate.startswith("path:"):
            if only:
                continue
            if crate not in own:
                try:
                    all_ = packages(tree, crate[5:] + "/Cargo.toml")
                    own[crate] = tests_of(next(p for p in all_.values() if Path(p["manifest_path"]).parent == (tree / crate[5:]).resolve()))
                except (subprocess.CalledProcessError, StopIteration):
                    own[crate] = None
            of = own[crate]
        else:
            of = tests.get(crate)
        if of is None:                                   # a script's line, or a crate that is not there, of which the integrator says so
            continue
        kind, _, name = (target or "all").partition(":")
        mine = [k for k in of if kind == "all" and k[0] != "example" or k[0] == kind and (kind == "lib" or k[1] == name)]
        ran = set()
        for k in mine:
            hit = matches(of[k], filters, args)
            ran |= hit
            got.setdefault((crate, k), set()).update(hit)
        miss = [f for f in filters.split() if not any(f in n for n in ran)]
        if miss:
            dead.append({"line": line, "filters": miss})
    crates = {}
    for c, of in tests.items():
        seen = {(k, n): ig for k, ts in of.items() for n, ig in ts if not n.endswith(MADE)}
        hit = {(k, n) for k in of for n in got.get((c, k), ()) if (k, n) in seen}
        crates[c] = {"tests": len(seen), "reached": len(hit), "ignored": sum(ig for x, ig in seen.items() if x not in hit),
                     "unreached": sorted(f"{k[0]}:{k[1]} {n}" if k[0] != "lib" else n for (k, n), ig in seen.items() if (k, n) not in hit and not ig)}
    return {"crates": crates, "dead": dead}


@contextlib.contextmanager
def tree_of(rev):
    """The Rust sources, manifests and gate table of a commit, in a directory of their own."""
    here = Path(__file__).resolve().parent.parent
    if rev is None:
        yield here
        return
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as t:
        # cargo wants every target's file and every member's manifest, and nothing of a build.
        # Pin both path selection and archive. git archive rejects a missing directory on older commits.
        rev = subprocess.check_output(["git", "-C", str(here), "rev-parse", "--verify", rev + "^{commit}"], text=True).strip()
        # The temporary directory is outside the checkout. Without the
        # revision's Rust pin, a worker may run a different Cargo or none.
        optional = [registries.GATES, registries.DIRECTORY[registries.GATES], "rust-toolchain.toml", "rust-toolchain", "Cargo.lock"]
        present = subprocess.check_output(["git", "-C", str(here), "ls-tree", "--name-only", rev, "--", *optional],
                                          text=True).splitlines()
        tar = subprocess.run(["git", "-C", str(here), "archive", rev, "--", ":(glob)**/Cargo.toml", ":(glob)**/*.rs", *present],
                             capture_output=True, check=True).stdout
        subprocess.run(["tar", "-x", "-C", t], input=tar, check=True)
        yield Path(t).resolve()


def main():
    args = sys.argv[1:]
    rev = "origin/main"
    if "--at" in args:
        i = args.index("--at")
        rev = args[i + 1]
        del args[i:i + 2]
    if "--here" in args:
        args.remove("--here")
        rev = None
    if not (Path(__file__).resolve().parent.parent / ".git").exists():      # an exported tree, as the integrator's
        rev = None
    with tree_of(rev) as tree:
        return report(tree, args)


def report(tree, args):
    if args[:1] == ["--json"]:
        print(json.dumps(census(tree)))
        return 0
    if args and not args[0].startswith("-"):
        got = census(tree, args)
        for c in args:
            print("\n".join(got["crates"][c]["unreached"]))
        return 0
    got = census(tree)
    if args == ["--filters"]:
        for d in got["dead"]:
            print(f"no test for {' '.join(d['filters'])}: {d['line'].replace(chr(9), ' ')}")
        return 1 if got["dead"] else 0
    have = {c: x for c, x in got["crates"].items() if x["tests"]}
    for c, x in sorted(have.items(), key=lambda cx: -len(cx[1]["unreached"])):
        print(f"{len(x['unreached']):5} of {x['tests']:4}  {c}" + (f"  ({x['ignored']} more are ignored)" if x["ignored"] else ""))
    print(f"{sum(len(x['unreached']) for x in have.values())} of {sum(x['tests'] for x in have.values())} tests are in no gate; "
          f"{sum(x['ignored'] for x in have.values())} more are ignored and no gate asks for them")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except subprocess.CalledProcessError as exc:
        details = exc.stderr or ""
        if isinstance(details, bytes):
            details = details.decode(errors="replace")
        print(f"gate census: {exc}\n{details.strip()}", file=sys.stderr)
        sys.exit(exc.returncode)
