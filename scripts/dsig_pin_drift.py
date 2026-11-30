#!/usr/bin/env python3
"""Check that the Lean dsig-v2 pin says the same thing as the Rust one.

The Lean package pins dsig-v2 at LEAN_REV (for `compileDfaRoutingDescriptor` and its soundness
theorem); the Rust crate pins every dsig-v2 crate at RUST_REV (the descriptor interpreter and
the spine), the revision panzk-passkey pins. If no file in the import closure of the Lean modules
this repository imports differs between the two revisions, the definitions and theorems used
here are the ones dsig-v2 has at RUST_REV, the same revision as the Rust code that loads the
descriptor. This script lists every file in that closure that differs, and exits 1 if any
differs in more than its comments.

    python3 scripts/dsig_pin_drift.py PATH-TO-DSIG-V2-CHECKOUT
"""
import re
import subprocess
import sys

LEAN_REV = "70d27e9e229d8dc2fa126c7dd3123ad2ccbdfde9"
RUST_REV = "a7c2f0193b74c582668703c8964d32032b329e91"
# The envelope descriptor's compiler and theorem, and the definition of the P-256 ECDSA descriptor
# whose soundness theorem (`p256Ecdsa_sound`, restated at LEAN_REV to conclude that the witness's
# own signature verifies) the README relies on.
LEAN_ROOTS = ["Dsig.Emit.Relations", "Dsig.Automata.Compositional", "Dsig.Emit.P256EcdsaDescriptor"]


def git(repo, *args):
    return subprocess.run(["git", "-C", repo, *args], check=True, capture_output=True, text=True).stdout


def strip_comments(text):
    """Lean source without comments (nested `/- -/` blocks, doc comments, `--` lines)."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return re.sub(r"\s+", " ", "".join(out)).strip()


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
    bad = []
    for f in sorted(changed & lean):
        raw = [git(repo, "show", f"{r}:{f}") for r in (RUST_REV, LEAN_REV)]
        # A comment marker inside a string literal would make the stripper hide code; such a
        # file never counts as comment-only.
        literal = any(re.search(r'"[^"\n]*(/-|-/|--)[^"\n]*"', t) for t in raw)
        if not literal and strip_comments(raw[0]) == strip_comments(raw[1]):
            print(f"comments only: {f}")
        else:
            bad.append(f)
    for f in bad:
        print(f"DRIFT: {f}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
