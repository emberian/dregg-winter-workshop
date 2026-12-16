"""Run Personal's compiled reader over two histories of real checked observations."""

import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import agent, history, observations, publication, query, service
    from .ledger import Request
else:
    import agent
    import history
    import observations
    import publication
    import query
    import service
    from ledger import Request

require = agent.require
TABLE = Path(__file__).with_name("receipt_activity.table")


def execute(table, receipt, old, head, donor, destination, *, prefix=None):
    """The host owns the payloads. Only the generated table picks the next operation."""
    pc, *rows = table.splitlines()
    pc = int(pc)
    trace = []
    proof = None
    index, leaf = receipt["index"], service.answer_leaf(receipt)
    for _ in rows:
        require(0 <= pc < len(rows), "invalid instruction")
        row = rows[pc]
        if row in ("done", "refuse"):
            return row, trace
        label, yes, no = row.split()
        op = label.removeprefix("ReceiptActivity.Op.")
        if op == "accepted":
            # Both heads come from our own store. Reject malformed inputs
            # without reporting an observation about availability.
            require(history.verify(old["root"], old["count"], index, leaf, receipt["proof"]),
                    "unverified old receipt")
            result = True
        elif op == "graft":
            proof = service.renew_from_reply(old["root"], old["count"], receipt,
                                             head["root"], head["count"], donor)
            result = proof is not None
        elif op == "retain":
            require(history.verify(head["root"], head["count"], index, leaf, proof),
                    "cannot save an invalid renewal")
            with destination.open("xb") as out:
                out.write(agent.encode(proof))
            result = True
        elif op == "awaitRepair":
            require(proof is None, "unnecessary archive request")
            if prefix is None:
                return "waiting", trace + ["?" + op]  # No answer, no jump.
            wire = prefix + upper(head, index, donor)
            proof = history.try_graft(old["root"], old["count"], index, leaf, receipt["proof"],
                                      head["root"], head["count"], wire)
            require(proof is not None, "unverified peer repair")
            result = True
        else:
            raise ValueError("unrecognized reader operation")
        trace.append(("+" if result else "-") + op)
        pc = int(yes if result else no)
    raise ValueError("activity did not terminate")


def upper(head, index, donor):
    return history.project_path(head["root"], head["count"], index, donor["index"],
                                service.answer_leaf(donor), donor["proof"])


def scenario(folder, reader, order):
    db = folder / "order.db"
    pin = service.initialize(db)["pin"]
    for i in range(16):
        request = Request(4, i.to_bytes(32, "big"))
        op = "reserve" if i in order else "answer"
        result = service.submit(db, pin, op, i, request, reader=reader)
        pin = result["pin"]
        if i == 7:
            old = service.current(db)
            receipt = result["reply"]
    for j, i in enumerate(order):
        service.submit(db, pin, "fill", i, reader=reader)  # Drop the acknowledgment.
        head = service.current(db)
        pin = head["pin"]
        if j == 0:
            # A bystander can retain the changed sibling alone. Later
            # changes may invalidate it, so this is untrusted advice.
            fragment = upper(head, receipt["index"], head["last"])[:32]
    ledger, _, _ = service._unpack(publication.read(db, service.NAME)[2])
    return old, receipt, head, ledger.checkpoint(), fragment


def exercise(table, evidence, cert, work):
    # Repeat one certified outcome for 16 distinct synthetic audiences.
    trusted = evidence / "proof/trusted"
    packets = work / "packets"
    query.issue([4], observations.Reader(evidence, cert, trusted=trusted), "public", packets)
    reader = observations.Reader(packets, cert, trusted=trusted)
    old, receipt, a, first, _ = scenario(work / "A", reader, (15, 1))
    other, duplicate, b, second, fragment = scenario(work / "B", reader, (1, 15))
    require(old == other and receipt == duplicate, "different subscriber inputs")
    require(first == second and a["root"] == b["root"], "different ledger")
    require(a["revision"] == b["revision"] == 18 and a["pin"] != b["pin"], "bad service heads")
    require(a["count"] == b["count"] == 16 and not a["waiting"] and not b["waiting"], "open work")
    saved, missing, forwarded = [work / name for name in ("saved", "missing", "forwarded")]
    ok = execute(table, receipt, old, a, a["last"], saved)
    gap = execute(table, receipt, old, b, b["last"], missing)
    # Only the common answer root is relevant. A never gets to select B's service pin.
    peer = execute(table, receipt, old, b, a["last"], forwarded)
    require(ok == peer and ok[0] == "done" and saved.read_bytes() == forwarded.read_bytes(),
            "forwarded receipt diverged")
    require(gap[0] == "waiting" and gap[1][-1] == "?awaitRepair" and not missing.exists(),
            "incomplete witness passed")
    # Restart B at the entry point with just 32 extra bytes saved
    # from the first fill. No PC or prior Boolean result is reused.
    resumed = service.current(work / "B/order.db")
    require(resumed["pin"] == b["pin"], "service advanced while waiting")
    repaired = work / "repaired"
    partial = execute(table, receipt, old, resumed, resumed["last"], repaired, prefix=fragment)
    require(len(fragment) == 32 and partial[0] == "done" and repaired.read_bytes() == saved.read_bytes(),
            "one-sibling repair diverged")
    wrong = bytes([fragment[0] ^ 1]) + fragment[1:]
    for invalid, prefix in [(dict(a["last"], audience="ff" * 32), None), (receipt, None),
                            (b["last"], wrong)]:
        try:
            execute(table, receipt, old, b, invalid, missing, prefix=prefix)
        except ValueError as exc:
            require(str(exc) in ("history root mismatch", "wrong history proof or frontier length",
                                 "unverified peer repair") and not missing.exists(),
                    "unexpected interruption")
        else:
            raise AssertionError("invalid donor yielded an activity reply")
    return {"root": a["root"], "revision": a["revision"], "checkpoint_bytes": len(first),
            "service_bytes": [a["live_bytes"], b["live_bytes"]],
            "last_1": ok, "last_15": gap, "forwarded_1": peer, "fragment": partial,
            "saved_proof_json_bytes": saved.stat().st_size, "retained_sibling_bytes": len(fragment)}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--table", type=Path, default=TABLE)
    p.add_argument("evidence", type=Path)
    p.add_argument("cert", type=Path)
    args = p.parse_args()
    with TemporaryDirectory() as tmp:
        print(json.dumps(exercise(args.table.read_text(), args.evidence, args.cert, Path(tmp))))
