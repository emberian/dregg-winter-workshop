"""Decide the two observed Agave jobs together, before handing off the purse.

The controller authenticates the original terms, stage generation, operator
and payer. These quotes neither allocate capacity nor extend any deadline.
"""
import json
import os
import subprocess
from pathlib import Path

if __package__:
    from .partition import compare
else:
    from partition import compare


def invoke(name, *args):
    binary = Path(os.environ["DEPARTURE_COMPILER"]) / name
    result = subprocess.run([binary, *map(str, args)], text=True, capture_output=True, timeout=10)
    if result.returncode not in (0, 1):
        raise ValueError(f"{name} failed: {result.stderr[:160]}")
    return result.returncode, result.stdout.strip()


def check_queue(now, latency, cash, floor, jobs):
    code, text = invoke("dispatch", now, latency, cash, floor,
                        *(":".join(map(str, row)) for row in jobs))
    verdict, needed, topup, delay, witness = text.split()
    if verdict != ("blocked" if code else "accepted"):
        raise ValueError("inconsistent dispatch verdict")
    return dict(accepted=not code, needed=int(needed), extra_cash=int(topup),
                extra_slots=int(delay), witness=witness)


def select_actions(jobs):
    # Two checked stages with the same outcome marker but different upload
    # progress. The local verifier can project completeness to one bit.
    # The much larger digest is an alternative local lookup key. Neither
    # bit nor digest alone authenticates a stage received from a peer.
    rows = [f"{int(ready)}:1,{int(ready)},{int(commitment, 16)}"
            for _, commitment, ready, *_ in jobs]
    code, text = invoke("message", "1,1,256", *rows)
    result = json.loads(text)
    if code or result["fields"] != [1] or result["cost"] != 1:
        raise ValueError("stage projection did not separate the required actions")
    next_action = {tuple(row["view"]): row["action"] for row in result["cells"]}
    return [next_action[(int(j[2]),)] for j in jobs]


def forecast(scope, cash, floor, now, jobs, available, *, latency=2, delay=0, other=0):
    """Read a snapshot without admission authority. Vary handoff delay and competing demand."""
    if len(jobs) != 2 or jobs[0][2] is not False or jobs[1][2] is not True:
        raise ValueError("expected partial upload followed by a complete upload")
    if not (0 < latency < 2**64 and 0 <= delay < 2**64 and 0 <= other <= available):
        raise ValueError("invalid delay, latency or competing allocation")
    a, b = jobs
    split = compare(scope, cash - floor - other, [(j, c, need, maximum)
                    for j, c, _, _, need, maximum in jobs])
    if available != cash - floor - a[5]:
        raise ValueError("unexpected reservation balance")
    if select_actions(jobs) != [0, 1]:
        raise ValueError("incorrect action selection")
    # The first hold is already committed and can be released only after
    # cleanup. Charge funding, wait for expiry, then sweep and recall.
    start = max(now + latency, a[3]) + 2 * latency + delay
    queue = [(a[0], 0, 0, a[4]), (b[0], 37, b[3], b[4])]
    decision = check_queue(start, latency, cash - other, floor, queue)
    latest = b[3] - 37 * latency - 1
    return dict(slot=now, modeled_start=start, pay_by=b[3]-1, latency=latency,
                  latest_start=latest, slack=latest-start, competing=other,
                  reservation_gap=split["before"]["shortfall"],
                  reversed_split_idle=split["crossed"]["idle"] if split["crossed"] else None,
                  ordered=decision, stage_bit="cleanup then payment")


def decide(scope, cash, floor, now, jobs, available, *, latency=2):
    report = forecast(scope, cash, floor, now, jobs, available, latency=latency)
    print("departure", json.dumps(report, sort_keys=True), flush=True)
    if not report["ordered"]["accepted"]:
        raise ValueError("no feasible sequential handoff under these bounds")
    return report


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshot", type=Path, nargs="?", default=Path(__file__).with_name("paired.json"))
    parser.add_argument("--delay", type=int, default=0, help="additional slots between jobs")
    parser.add_argument("--other", type=int, default=0, help="competing lamport reservation")
    parser.add_argument("--latency", type=int, default=2, help="maximum slots per packet")
    args = parser.parse_args()
    report = forecast(*json.loads(args.snapshot.read_bytes()), latency=args.latency,
                      delay=args.delay, other=args.other)
    print(json.dumps(report, indent=2))
    raise SystemExit(0 if report["ordered"]["accepted"] else 1)
