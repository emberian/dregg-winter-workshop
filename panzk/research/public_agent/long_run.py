"""A public request stream over real pinned observations with generated audience IDs.

The workload polls existing facts. It does not simulate additional bank traffic.
Stage and resume run in separate processes. Audit independently regenerates
the workload from the public seed and replays all requests in ordinal order.
"""

import argparse
import hashlib
import time
from pathlib import Path

import agent
import chain
import history
import observations
import query
from ledger import BOUND, Evidence, Ledger, Request, project_updates, renew, require

LATE = (0, 1, 2, 3)
READY = (4, 5, 6, 7, 8, 9, 11, 12, 13, 14)
DEFAULT = 1 << 16


def demand(index):
    q = LATE[index] if index < len(LATE) else READY[(index - len(LATE)) % len(READY)]
    audience = hashlib.sha256(b"public-agent/workload/v1" + index.to_bytes(8, "big")).digest()
    return Request(q, audience)


def save(path, obj):
    with path.open("xb") as file:
        file.write(obj if type(obj) is bytes else agent.encode(obj))


def reader(path, cert, trusted):
    return observations.Reader(path, cert, trusted=trusted)


def stage(out, count, source, cert, trusted):
    out.mkdir()
    early = out / "early"
    query.issue(list(READY), reader(source, cert, trusted), "public", early)
    known = Evidence(reader(early, cert, trusted), READY, "public")
    ledger = Ledger()
    sizes = {}
    start = time.monotonic()
    maximum = 0
    for i in range(count):
        request = demand(i)
        if i < len(LATE):
            ledger.append(i, request)
        elif i + 1 in (8, count):
            answer, proof = ledger.issue(i, request, known)
            if i + 1 == 8:
                save(
                    out / "early-subscriber.json",
                    {"answer": answer, "proof": proof, "root": ledger.root},
                )
        else:
            ledger.append(i, request, known)
        # Record every increase in frontier depth. No requests or answers
        # are stored in the service once delivered, except pending witnesses.
        size = len(ledger.checkpoint())
        maximum = max(maximum, size)
        if (i + 1) & i == 0 or (i + 2) & (i + 1) == 0:
            sizes[i + 1] = size
    raw = ledger.checkpoint()
    save(out / "checkpoint", raw)
    save(out / "subscriber.json", {"index": count - 1, "proof": proof, "answer": answer})
    report = {
        "count": count,
        "open": list(ledger.waiting),
        "root": ledger.root,
        "pin": Ledger.pin(raw),
        "checkpoint_bytes": len(raw),
        "maximum": maximum,
        "absolute_bound": BOUND,
        "sample": sizes,
        "early_wire": known.cost["total_bytes"],
        "elapsed_ms": round(1000 * (time.monotonic() - start), 2),
    }
    save(out / "issued.json", report)
    return report


def resume(out, pin, source, cert, trusted, order):
    """Only checkpoint, independent pin and credit evidence are required."""
    raw = agent.bounded(out / "checkpoint", BOUND)
    ledger = Ledger.restore(raw, pin)
    require(tuple(sorted(order)) == ledger.waiting, "unexpected pending set")
    # Recover the demands from the checkpoint itself. No issuer workload
    # generator or knowledge of the original submission order is needed.
    known = Evidence(
        reader(source, cert, trusted), [ledger.pending(i).question for i in order], "omitted"
    )
    if ledger.count >= 8:
        save(out / "bridge.bin", ledger.bridge(8, 7))
    transitions = []
    for i in order:
        old = ledger.root
        request, answer, proof = ledger.fill(i, known)
        transitions.append(
            {
                "before": old,
                "after": ledger.root,
                "index": i,
                "question": request.question,
                "audience": request.audience.hex(),
                "answer": answer,
                "proof": proof,
            }
        )
        # Exercise a restart at each cut, without the original answer log.
        checkpoint = ledger.checkpoint()
        ledger = Ledger.restore(checkpoint, Ledger.pin(checkpoint))
    save(out / "closed", ledger.checkpoint())
    # The successor knows only the recipient ordinal. The recipient
    # retains its own original receipt and obtains a new authenticated root.
    updates = [
        (r["index"], Request(r["question"], bytes.fromhex(r["audience"])), r["answer"], r["proof"])
        for r in transitions
    ]
    if ledger.count >= 8:
        save(out / "early-renew.bin", project_updates(ledger.count, 7, updates))
    wire = project_updates(ledger.count, ledger.count - 1, updates)
    save(out / "renew.bin", wire)
    save(out / "updates.json", transitions)
    return {
        "root": ledger.root,
        "pin": ledger.pin(ledger.checkpoint()),
        "count": ledger.count,
        "bytes": len(ledger.checkpoint()),
        "pending": ledger.waiting,
        "late_wire": known.cost["total_bytes"],
        "update_bytes": (out / "updates.json").stat().st_size,
    }


def check_subscriber(opening, changes, start, end, count):
    """An independent subscriber supplies its own authenticated opening."""
    i = opening["index"]
    leaf = demand(i).leaf(opening["answer"])
    proof = opening["proof"]
    require(history.verify(start, count, i, leaf, proof), "old receipt invalid")
    root = start
    for change in changes:
        require(change["before"] == root, "patch gap")
        j = change["index"]
        proof = renew(
            root,
            change["after"],
            count,
            j,
            Request(change["question"], bytes.fromhex(change["audience"])),
            change["answer"],
            change["proof"],
            i,
            leaf,
            proof,
        )
        root = change["after"]
    require(root == end and history.verify(end, count, i, leaf, proof), "wrong terminal receipt")
    return proof


def audit(count, source, cert, trusted, waiting):
    """Replay without the delivery machine or its cached state."""
    known = Evidence(reader(source, cert, trusted), READY if waiting else LATE + READY, "public")
    peaks = []
    for i in range(count):
        request = demand(i)
        answer = None if waiting and i < len(LATE) else known.answer(request)
        history._push(i, peaks, request.leaf(answer))
    return history.root({"count": count, "peaks": [p.hex() for p in peaks]})


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=["stage", "resume", "audit"])
    p.add_argument("directory", type=Path)
    p.add_argument("--count", type=int, default=DEFAULT)
    p.add_argument("--evidence", type=Path, required=True)
    p.add_argument("--trusted", type=Path, required=True)
    p.add_argument("--cert", type=Path, default=chain.CERT)
    p.add_argument("--pin")
    p.add_argument("--order", type=int, nargs="+", default=[2, 0, 3, 1])
    a = p.parse_args()
    if not len(LATE) < a.count <= 1 << 22:
        p.error("sample count outside test budget")
    args = (a.evidence, a.cert, a.trusted)
    if a.action == "stage":
        result = stage(a.directory, a.count, *args)
    elif a.action == "resume":
        if not a.pin:
            p.error("supply an independent --pin")
        result = resume(a.directory, a.pin, *args, a.order)
    else:
        result = {"root": audit(a.count, *args, False)}
    print(agent.encode(result).decode())
