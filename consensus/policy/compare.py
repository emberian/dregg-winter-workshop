"""Bridge checked LiteSVM histories to the actual worker journal test."""
import argparse
import json
import subprocess
import sys
from pathlib import Path

import history

LABELS = ("steady", "extended")
ISSUE = 10_002


def load(path):
    return json.loads(path.read_bytes(), object_pairs_hook=history._unique)


def expect_blocked(call):
    try:
        call()
    except ValueError:
        return
    raise AssertionError("unbound history was accepted")


def compare(directory, pins, compiler):
    summaries = []
    for name in LABELS:
        path = directory / (name + ".json")
        start, end = pins[name]
        doc = load(path)
        checked = history.verify(doc, start, end)
        # Reopen the proposed update in an interpreter with no producer state.
        cold = json.loads(subprocess.check_output([
            sys.executable, "-B", Path(history.__file__), path, start, end, str(ISSUE)
        ]))
        left, right = checked.split(1)
        horizon = checked.through
        fold = left.reduce(horizon).join(right.reduce(horizon))
        if fold != checked.reduce(horizon) or fold.watermark() != cold["watermark"]:
            raise ValueError("split reduction mismatch")
        spans = [f"{a}:{b}:{w}" for a, b, w in checked.intervals]
        for query, expected in [([str(ISSUE)], cold["latest_open"]),
                                (["cutoff", str(horizon)], cold["cutoff"])]:
            got = subprocess.check_output([compiler / "policy", *query, *spans], text=True)
            if int(got) != expected:
                raise ValueError("native policy disagreement")
        print(name, json.dumps(cold, sort_keys=True), file=sys.stderr)
        summaries.append(checked)
    a, b = summaries
    if not (a.start_pin == b.start_pin and a.end.state == b.end.state
            and a.end_pin != b.end_pin and a.through == b.through == 65000
            and a.deadline(ISSUE) == 63432 and b.deadline(ISSUE) == 71030):
        raise ValueError("unexpected signed trace endpoints")
    expect_blocked(lambda: history.verify(a.document(), b.start_pin, b.end_pin))
    expect_blocked(lambda: a.split(1)[0].join(b.split(1)[1]))
    # The marker question is whether timely reclamation is possible. If
    # extra storage is free, keeping everything is a common safe action.
    for safe, fields, wanted in [
        (["0", "1"], ["0", "0"], "impossible"),
        (["0,1", "1"], ["0", "0"], "ok"),
        (["0", "1"], [f"0,{int(s.live(ISSUE))}" for s in summaries], "ok"),
    ]:
        result = subprocess.run([compiler / "message", "1,1" if "," in fields[0] else "1",
                                 *(f"{action}:{view}" for action, view in zip(safe, fields))],
                                capture_output=True, text=True)
        table = json.loads(result.stdout)
        if table["status"] != wanted or result.returncode != int(wanted == "impossible"):
            raise ValueError("wrong disclosure decision")
        if wanted == "ok" and table["fields"] != ([1] if "," in fields[0] else []):
            raise ValueError("wrong disclosure cost")
    return [s.watermark() for s in summaries]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("capture", type=Path)
    parser.add_argument("pins", type=Path)
    parser.add_argument("--enroll-local", action="store_true", help="trusted local producer only")
    parser.add_argument("--compiler", type=Path)
    args = parser.parse_args()
    if args.enroll_local:
        expected = {name: history.anchor(load(args.capture / (name+".json"))) for name in LABELS}
        with args.pins.open("x") as file:
            print(json.dumps(expected, sort_keys=True, indent=2), file=file)
    else:
        if args.compiler is None:
            parser.error("supply native decision binaries with --compiler")
        print(json.dumps(compare(args.capture, load(args.pins), args.compiler.resolve())))
