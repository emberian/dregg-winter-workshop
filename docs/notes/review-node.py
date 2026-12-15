#!/usr/bin/env python3
"""Check restart transcripts using only nonsecret operation and evidence IDs.

With no path, model all cuts of three abstract histories and compare two
recovery procedures. With a JSON file, check a list of operation transcripts.
Each transcript has a label, a required ordered list of effects and events
of the form [kind, effect, receipt]. Never pass private frames or openings.
"""
import argparse
import json
from pathlib import Path


def check(trace):
    order = trace["effects"]
    if not order or len(set(order)) != len(order):
        raise ValueError("each required effect needs a distinct label")
    accepted = {}
    applied = {}
    seen = {}
    completed = False
    for kind, effect, receipt in trace["events"]:
        if completed:
            return "event after completion"
        if kind == "restart":
            seen.clear()
            continue
        if effect not in order or not receipt:
            return "unbound"
        if kind == "apply":
            if effect in applied:
                return "duplicate"
            if any(p not in accepted for p in order[:order.index(effect)]):
                return "predecessor missing"
            applied[effect] = receipt
        elif kind == "observe":
            if applied.get(effect) != receipt:
                return "observation mismatch"
            seen[effect] = receipt
        elif kind == "persist":
            if seen.get(effect) != receipt:
                return "receipt missing"
            accepted[effect] = receipt
        elif kind == "complete":
            if effect != order[-1] or applied != accepted or len(accepted) != len(order):
                return "premature completion"
            if accepted[effect] != receipt:
                return "completion mismatch"
            completed = True
        else:
            raise ValueError(kind)
    return "complete" if completed else "unresolved"


def generated(effects, cut, recover):
    def commit(effect):
        return [(k, effect, "receipt-" + effect) for k in ("apply", "observe", "persist")]

    events = [e for effect in effects for e in commit(effect)][:cut]
    events.append(("restart", "", ""))
    for effect in effects:
        steps = commit(effect)
        if steps[2] in events:
            continue
        if recover and steps[0] in events:
            # The model assumes the authoritative receipt can be fetched.
            # A failed lookup must leave the action unresolved.
            events.extend(steps[1:])
        else:
            events.extend(steps)
    events.append(("complete", effects[-1], "receipt-" + effects[-1]))
    return {"effects": effects, "events": events}


def pilot():
    for name, effects in [
        ("R011-3", ["record-packet", "retire-donor", "link-successor"]),
        ("R019-1", ["open", "write-0", "write-1", "accept"]),
        ("R031-1", ["fund", "commit-nullifier", "register"]),
    ]:
        count = 3 * len(effects) + 1
        failures = 0
        for cut in range(count):
            naive = check(generated(effects, cut, False))
            safe = check(generated(effects, cut, True))
            if safe != "complete" or naive != ("complete" if cut % 3 == 0 else "duplicate"):
                raise RuntimeError((name, cut, naive, safe))
            failures += naive == "duplicate"
        print(f"{name} model cuts {count}, naive duplicate attempts {failures}, reconciled {count}")
    trace = generated(["claim"], 1, True)
    trace["events"] = trace["events"][:2]
    if check(trace) != "unresolved":
        raise RuntimeError("lost receipt treated as complete")
    trace["events"].append(("persist", "claim", "receipt-claim"))
    if check(trace) != "receipt missing":
        raise RuntimeError("receipt accepted after lost observation")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", nargs="?", type=Path)
    args = parser.parse_args()
    if args.path is None:
        pilot()
    else:
        bad = False
        for case in json.loads(args.path.read_text()):
            status = check(case)
            print(case["label"], status)
            bad |= status != case.get("expect", "complete")
        raise SystemExit(int(bad))
