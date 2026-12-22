#!/usr/bin/env python3
"""The six rounds of tendermint_six_rounds.py under four release rules: the shares an adversary holds.

For each rule, the keys whose index conflicts with the decision (w) and, over those keys, the largest number of
shares held: one per validator that published a share of the key, and the f corrupt validators' own.
Thresholds are the k with (shares held) < k <= 2f+1.  Run: python3 -I release_rules_table.py
"""
import io, sys
from contextlib import redirect_stdout
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import tendermint_six_rounds as six


def execution(f):
    """The validators of one replay, with everything each has sent."""
    made = []

    class Recorded(six.Honest):
        def __init__(self, name):
            super().__init__(name)
            made.append(self)

    keep, six.Honest = six.Honest, Recorded
    try:
        with redirect_stdout(io.StringIO()):
            six.run(f)
    finally:
        six.Honest = keep
    return made


def held(f, honest, kind, with_round):
    """Largest number of shares held of a key for u, when a share goes out with each vote of this kind."""
    keys = {}
    for p in honest:
        for k, r, v in p.sent:
            if k == kind and v == 'u':
                keys.setdefault((r, v) if with_round else v, set()).add(p.name)
    return f + max(len(x) for x in keys.values())


print("published with | key index | " + " | ".join(f"f={f}" for f in (1, 2, 5, 33, 666)) + " | formula | thresholds k")
rows = [("precommit", "(h, a)", lambda f, h: held(f, h, 'PRECOMMIT', False), lambda f: 3 * f + 1, "3f+1"),
        ("prevote", "(h, r, v)", lambda f, h: held(f, h, 'PREVOTE', True), lambda f: 3 * f, "3f"),
        ("precommit", "(h, r, v)", lambda f, h: held(f, h, 'PRECOMMIT', True), lambda f: 2 * f, "2f"),
        ("own decision", "(h, a)", lambda f, h: f, lambda f: f, "f")]      # nobody decides u: six.run asserts it
runs = {f: execution(f) for f in (1, 2, 5, 33, 666)}
for name, index, count, formula, text in rows:
    got = {f: count(f, h) for f, h in runs.items()}
    assert all(got[f] == formula(f) for f in got), (name, got)
    ks = {f: 2 * f + 1 - got[f] for f in got}
    assert all((k <= 0) == (text in ("3f+1",) or text == "3f") for k in ks.values())
    allowed = "none" if ks[1] <= 0 else ("2f+1 only" if text == "2f" else "f+1 to 2f+1")
    print(f"{name} | {index} | " + " | ".join(str(x) for x in got.values()) + f" | {text} | {allowed}")
