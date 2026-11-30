#!/usr/bin/env python3
"""Check that the Lean dsig-v2 pin says the same thing as the Rust one.

The Lean package pins dsig-v2 at LEAN_REV (for `compileDfaRoutingDescriptor` and its soundness
theorem); the Rust crate pins every dsig-v2 crate at RUST_REV (the descriptor interpreter and
the spine), the revision panzk-passkey pins. If no file in the import closure of the Lean modules
this repository imports differs between the two revisions, the definitions and theorems used
here are the ones dsig-v2 has at RUST_REV, the same revision as the Rust code that loads the
descriptor. This script lists every file in that closure that differs, and exits 1 if any does.

    python3 scripts/dsig_pin_drift.py PATH-TO-DSIG-V2-CHECKOUT
"""
import re
import subprocess
import sys

LEAN_REV = "70d27e9e229d8dc2fa126c7dd3123ad2ccbdfde9"
RUST_REV = "a7c2f0193b74c582668703c8964d32032b329e91"
LEAN_ROOTS = ["Dsig.Emit.Relations", "Dsig.Automata.Compositional"]


def git(repo, *args):
    return subprocess.run(["git", "-C", repo, *args], check=True, capture_output=True, text=True).stdout


def closure(repo, rev):
    seen, todo = set(), list(LEAN_ROOTS)
    while todo:
        mod = todo.pop()
        if mod in seen or not mod.startswith("Dsig"):
            continue
        seen.add(mod)
        path = "lean/" + mod.replace(".", "/") + ".lean"
        try:
            text = git(repo, "show", f"{rev}:{path}")
        except subprocess.CalledProcessError:
            sys.exit(f"{path} missing at {rev}")
        todo += re.findall(r"^import\s+(\S+)", text, re.M)
    return {"lean/" + m.replace(".", "/") + ".lean" for m in seen}


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    repo = sys.argv[1]
    changed = set(git(repo, "diff", "--name-only", RUST_REV, LEAN_REV).split())
    lean = closure(repo, LEAN_REV) | closure(repo, RUST_REV)
    print(f"Lean import closure: {len(lean)} files; changed between the pins: {len(changed)} files")
    bad = sorted(changed & lean)
    for f in bad:
        print(f"DRIFT: {f}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
