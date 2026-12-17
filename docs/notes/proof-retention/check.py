#!/usr/bin/env python3
"""Check interval plans on already anchored worker policy captures."""
import argparse
import copy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
POLICY = ROOT / "consensus" / "policy"
sys.path.insert(0, str(POLICY))
import history

LEAN = ["lean", "+leanprover/lean4:v4.37.0-rc2", "-j2"]


def load(path):
    return json.loads(path.read_bytes(), object_pairs_hook=history._unique)


def balanced(first, end):
    if first == end:
        return "empty"
    if first + 1 == end:
        return str(first)
    mid = (first + end) // 2
    return f"{balanced(first, mid)},{balanced(mid, end)},+"


def case(summary, issued, plan=None):
    """Build Lean input from verified points, not from a sender's reduction."""
    if plan is None:
        plan = balanced(0, len(summary.updates))
    if not plan or any(c not in "0123456789,+empty" for c in plan):
        raise ValueError("invalid plan")
    if not 0 <= issued <= history.MAX:
        raise ValueError("invalid issue slot")
    rows = ",".join(
        f"{int(p.pin(summary.scope), 16)}:{p.slot}:{p.index}:{p.window}"
        for p in (summary.start, *summary.updates)
    )
    return f"{summary.through} {issued} {rows} {plan}"


def evaluate(cases):
    with tempfile.TemporaryDirectory(prefix="policy-tree-") as out:
        path = Path(out)
        data = path / "cases"
        data.write_text("\n".join(cases))
        env = dict(os.environ, LEAN_NUM_THREADS="2", LEAN_PATH=out, DWW_RETENTION_CASES=str(data))
        for cwd, module in [(ROOT / "consensus" / "compiler", "PolicyHistory"),
                            (HERE, "RetentionTree")]:
            result = subprocess.check_output(
                [*LEAN, "-o", path / f"{module}.olean", f"{module}.lean"],
                cwd=cwd, env=env, text=True, stderr=subprocess.STDOUT)
            if "sorry" in result or "warning:" in result:
                raise RuntimeError(result)
        return subprocess.check_output([*LEAN, "Run.lean"], cwd=HERE, env=env,
                                       text=True).splitlines()


def controls():
    pins = load(POLICY / "receiver.json")
    documents = {k: load(POLICY / "fixture" / f"{k}.json") for k in ("steady", "extended")}
    tests = []
    refused = 0
    for name, doc in documents.items():
        capture = history.verify(doc, *pins[name])
        for issue in (0, 10002, capture.cutoff() - 1, capture.cutoff(), capture.through,
                      capture.through + 10, capture.through + 11):
            expected = "future"
            if issue <= capture.through + 10:
                owed = str(capture.live(issue)).lower()
                keep = str(capture.watermark() - issue <= history.DEFAULT_RETAIN).lower()
                expected = f"{capture.cutoff()} {capture.watermark()} {owed} {keep}"
            tests.append((case(capture, issue), expected))
        for broken in ("0", "1", "1,0,+", "0,0,+", "0,1", "0,1,+,0,+", "empty"):
            tests.append((case(capture, 10002, broken), "refused"))
        for kind in ("omitted", "renumbered", "swapped", "spliced"):
            bad = copy.deepcopy(doc)
            if kind == "swapped":
                bad["updates"].reverse()
            elif kind == "spliced":
                other = "steady" if name == "extended" else "extended"
                bad["updates"][0] = documents[other]["updates"][0]
            else:
                del bad["updates"][0]
                if kind == "renumbered":
                    bad["updates"][0]["index"] -= 1
            try:
                history.verify(bad, *pins[name])
            except ValueError:
                refused += 1
            else:
                raise AssertionError(f"{kind} unexpectedly accepted")
    # Synthetic same-slot stress test, based on the two real postimages.
    # All sampled endpoints still carry the steady window.
    doc = copy.deepcopy(documents["extended"])
    first, last = doc["updates"]
    first["slot"] = last["slot"]
    doc["updates"].append(dict(last, index=3))
    sample = history.verify(doc, *history.anchor(doc))
    if sample.live(10002) is not True:
        raise AssertionError("same-slot temporary extension should be live")
    for tree in ("0,1,+,2,+", "0,1,2,+,+"):
        tests.append((case(sample, 10002, tree), "7600 61030 true true"))
    tests.append((case(sample, 10002, "0,2,+"), "refused"))
    # Zero updates in a segment starting at a nonzero absolute ordinal.
    _, tail = sample.split(3)
    try:
        tail.cutoff()
    except ValueError:
        tests.append((case(tail, 10002), "refused"))
    empty = history.verify(dict(doc, updates=[]), *history.anchor(dict(doc, updates=[])))
    tests.append((case(empty, 10002), "11570 65000 false false"))
    rows = evaluate([row for row, _ in tests])
    for i, (got, (_, want)) in enumerate(zip(rows, tests, strict=True)):
        if got != want:
            raise AssertionError(f"case {i}: got {got!r}, expected {want!r}")
    print(f"{len(rows)} Lean cases passed, {refused} invalid anchored captures refused")
    for name in documents:
        capture = history.verify(documents[name], *pins[name])
        print(f"{name} issue 10002 deadline {capture.deadline(10002)} "
              f"cutoff {capture.cutoff()} watermark {capture.watermark()} live {capture.live(10002)}")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("file", type=Path, nargs="?")
    cli.add_argument("start_pin", nargs="?")
    cli.add_argument("end_pin", nargs="?")
    cli.add_argument("issued", type=int, nargs="?")
    cli.add_argument("--plan", help="postfix tree of zero-based edge positions, e.g. 0,1,+")
    args = cli.parse_args()
    if args.file is None:
        return controls()
    if args.issued is None:
        cli.error("supply capture, trusted start pin, trusted end pin and issue slot")
    segment = history.verify(load(args.file), args.start_pin, args.end_pin)
    [answer] = evaluate([case(segment, args.issued, args.plan)])
    if answer in ("future", "refused"):
        cli.error(answer)
    cutoff, clock, owed, keep = answer.split()
    print(json.dumps(dict(cutoff=int(cutoff), watermark=int(clock),
                          live=owed == "true", retain=keep == "true")))


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        if exc.output:
            print(exc.output, file=sys.stderr)
        raise
