"""Price and gate one retry-slot replacement using actual public-agent fills."""
import itertools
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import sys
from contextlib import closing

import reader
from panzk.research.public_agent import (
    agent, history, observations, publication, query, receipt_activity, service,
)
from panzk.research.public_agent.ledger import Request

require = agent.require
OWED = (0, 2, 3, 4, 5, 6, 7)
# Holders always have their own receipt. A silent holder sends nothing to peers.
POLICIES = {"forward": (), "silent0": (0,), "isolated": OWED}


def prepare(db, requests, source):
    pin = service.initialize(db)["pin"]
    issued, records = {}, []
    for i, request in enumerate(requests):
        op = "reserve" if i in (1, 15) else "answer"
        result = service.submit(db, pin, op, i, request, reader=source)
        pin, reply = result["pin"], result["reply"]
        if i < 8:
            records.append(request.leaf(reply.get("answer")))
            if i in OWED:
                issued[i] = reply
        if i == 7:
            old = {"root": reply["root"], "count": 8}
    receipts = {}
    for i, reply in issued.items():
        leaf = service.answer_leaf(reply)
        proof = history.advance(reply["root"], i+1, i, leaf, reply["proof"], records[i+1:])
        require(history.verify(old["root"], 8, i, leaf, proof), "old receipt did not advance")
        receipts[i] = dict(index=i, question=reply["question"], audience=reply["audience"],
                           answer=reply["answer"], proof=proof)
    return old, receipts


def copy_db(db, target):
    with closing(sqlite3.connect(db)) as src, closing(sqlite3.connect(target)) as dst:
        src.backup(dst)


def bundle_catalog(before):
    # Only the outgoing retry slot can contribute new material.
    hashes = sorted({receipt_activity.upper(before, i, before["last"])[:32] for i in OWED})
    return [b"".join(group) for k in range(len(hashes)+1)
            for group in itertools.combinations(hashes, k)]


def coverage(old, receipts, head, data, silent, *, cold=False):
    forwarded, renewed = [], {}
    # Fixed forwarding schedule. Earlier successful renewals are offered to later readers.
    for i in OWED:
        inputs = dict(old=old, receipt=receipts[i], head=head, payload=data.hex(),
                      forwarded=[] if silent == OWED else forwarded)
        if cold:
            output = subprocess.check_output(
                [sys.executable, "-B", reader.__file__], input=agent.encode(inputs))
            result = json.loads(output)
        else:
            result = reader.renew(**inputs)
        if result is None:
            continue
        leaf = service.answer_leaf(receipts[i])
        require(history.verify(head["root"], head["count"], i, leaf, result["proof"]),
                "consumer returned the wrong opening")
        renewed[i] = result["proof"]
        if i not in silent:
            forwarded.append(result)
    return renewed


def select(out, rows, futures, budget):
    def csv(nums):
        return ",".join(map(str, nums))

    required = [16*f+i for f in futures for i in OWED]
    offers = [(data, covered) for data, covered in rows if len(data) <= budget]
    command = [out / "select", csv(required)]
    command.extend(csv([len(data), *covered]) for data, covered in offers)
    decision = subprocess.check_output(command, text=True).strip()
    if decision == "hold":
        return None
    op, which, cost = decision.split()
    data, covered = offers[int(which)]
    require(op == "keep" and len(data) == int(cost) and set(required) <= set(covered),
            "unbound selection")
    return data


def reopened(db, head, old, receipts):
    proofs = {}
    for i in OWED:
        inputs = dict(db=str(db), pin=head["pin"], old=old, receipt=receipts[i])
        reply = json.loads(subprocess.check_output(
            [sys.executable, "-B", reader.__file__], input=agent.encode(inputs)))
        require(reply is not None and history.verify(
            head["root"], head["count"], i, service.answer_leaf(receipts[i]), reply["proof"]),
            "cold recovery from installed store failed")
        proofs[i] = reply["proof"]
    return proofs


def silence_curve(out, old, receipts, after, catalog):
    """Choose once before learning which holders will withhold forwarding."""
    schedules = [silent for k in range(len(OWED)+1)
                 for silent in itertools.combinations(OWED, k)]
    rows = [(data, [16*f+i for f, silent in enumerate(schedules)
                    for i in coverage(old, receipts, after, data, silent)]) for data in catalog]
    prices = []
    for n in range(len(OWED)+1):
        futures = [f for f, silent in enumerate(schedules) if len(silent) <= n]
        chosen = select(out, rows, futures, 96)
        require(chosen is not None, "missing robust offer")
        prices.append(len(chosen))
    require(prices == [32, 64, 64, 96, 96, 96, 96, 96], "unexpected silence curve")
    print(json.dumps(dict(forwarding_schedules=len(schedules), bytes_by_max_silent=prices)),
          flush=True)


def protect(table, stage, data, readback, replace, *, interrupt=None):
    """Execute Personal's compiled retention program. Re-enter from scratch on retry."""
    pc, *rows = table.splitlines()
    pc = int(pc)
    for _ in rows:
        row = rows[pc]
        if row in ("done", "refuse"):
            return row
        label, yes, no = row.split()
        op = label.removeprefix("RetainActivity.Op.")
        if op == "covered":
            ok = data is not None
        elif op == "checkpoint":
            if not stage.exists():
                with stage.open("xb") as f:
                    f.write(data)
                    f.flush()
                    os.fsync(f.fileno())
                parent = os.open(stage.parent, os.O_RDONLY | os.O_DIRECTORY)
                try:
                    os.fsync(parent)
                finally:
                    os.close(parent)
            ok = stage.read_bytes() == data
        elif op == "readback":
            recovered = stage.read_bytes()
            ok = recovered == data and readback(recovered)
        elif op == "replace":
            ok = replace(data)
        else:
            raise ValueError("unknown activity instruction")
        if interrupt == op:
            return "interrupted"
        pc = int(yes if ok else no)
    raise ValueError("unfinished activity")


def next_append(out, work, db, old, receipts, source, request):
    """A later answer evicts even the final fill reply. Keep the readers offline."""
    before = service.current(db)
    previous = publication.replies(db, service.NAME, before["pin"])[before["revision"]]
    # Derive additional offers solely from the outgoing retry slot. Hashes
    # already stored at the prior revision remain available, charged once.
    paths = [receipt_activity.upper(before, i, before["last"]) for i in OWED]
    extra = sorted({word for path in paths for word in (path[:32], path[-32:])})
    preview = work / "append.db"
    copy_db(db, preview)
    service.submit(preview, before["pin"], "answer", 16, request, reader=source)
    after = service.current(preview)
    rev, pin, raw = publication.read(preview, service.NAME)
    require(rev == before["revision"] + 1 and pin == after["pin"], "wrong append")
    require(not coverage(old, receipts, after, previous, OWED), "old repair unexpectedly worked")
    rows = []
    for k in range(len(extra)+1):
        for group in itertools.combinations(extra, k):
            data = b"".join(group)
            covered = coverage(old, receipts, after, previous + data, OWED)
            rows.append((data, list(covered)))
    chosen = select(out, rows, [0], 128)
    require(chosen is not None and len(previous) + len(chosen) == 128, "wrong append quote")

    def readback(data):
        return set(coverage(old, receipts, after, previous + data, OWED, cold=True)) == set(OWED)

    def publish(data):
        return publication.publish(db, service.NAME, before["revision"], before["pin"], raw,
                                   replies_by_id={rev: data}) == "won"

    table = (out / "retain.table").read_text()
    require(protect(table, work/"append-stage", chosen, readback, publish) == "done",
            "append blocked")
    installed = service.current(db)
    saved = publication.replies(db, service.NAME, installed["pin"])
    require(installed == after and saved == {rev-1: previous, rev: chosen}, "lost archive")
    renewed = reopened(db, installed, old, receipts)
    require(set(renewed) == set(OWED), "cold append failed")
    print(json.dumps(dict(revision=rev, extra_bytes=len(chosen), total_bytes=128,
                          old_bundle_alone=0, cold_readers=len(renewed))), flush=True)
    return installed, renewed


def exercise(out, base, old, receipts, source, order, request):
    work = out / f"last-{order[1]}"
    work.mkdir()
    db = work / "current.db"
    copy_db(base, db)
    service.submit(db, service.current(db)["pin"], "fill", order[0], reader=source)
    before = service.current(db)
    require(not publication.replies(db, service.NAME, before["pin"]), "unexpected archive")
    catalog = bundle_catalog(before)

    # Derive the proposed bytes with service.submit on a private transaction preview.
    # Only those exact bytes can win the live predecessor compare-and-swap.
    preview = work / "preview.db"
    copy_db(db, preview)
    service.submit(preview, before["pin"], "fill", order[1], reader=source)
    after = service.current(preview)
    rev, pin, raw = publication.read(preview, service.NAME)
    require(rev == before["revision"] + 1 and pin == after["pin"], "wrong preview")
    table = (out / "retain.table").read_text()
    policies = list(POLICIES.values())
    rows = [(data, [16*f+i for f, silent in enumerate(policies)
                    for i in coverage(old, receipts, after, data, silent)]) for data in catalog]
    options = [select(out, rows, [f], 96) for f in range(len(policies))]
    costs = [len(data) for data in options]
    require(costs == ([32, 64, 96] if order[1] == 15 else [0, 0, 0]), "unexpected costs")
    futures = range(len(policies))
    chosen = select(out, rows, futures, 96)
    require(chosen is not None and len(chosen) == max(costs), "joint selection failed")

    def readback(data):
        return all(set(coverage(old, receipts, after, data, silent, cold=True)) == set(OWED)
                   for silent in policies)

    def publish(data, target=db):
        status = publication.publish(target, service.NAME, before["revision"], before["pin"],
                                     raw, replies_by_id={rev: data})
        return status in ("won", "retry")

    if chosen:
        silence_curve(out, old, receipts, after, catalog)
        under = select(out, rows, futures, len(chosen)-1)
        require(protect(table, work/"short", under, readback, publish) == "refuse",
                "short budget permitted")
        require(not (work/"short").exists(), "checkpoint before coverage")
        # Even a false upstream success cannot bypass the real readback.
        false_offer = select(out, [(b"", [16*f+i for f in futures for i in OWED])], futures, 0)
        require(false_offer == b"" and protect(table, work/"lie", false_offer,
                readback, publish) == "refuse", "trusted unsupported coverage claim")
        torn = work/"torn"
        torn.write_bytes(chosen[:-1])
        require(protect(table, torn, chosen, readback, publish) == "refuse",
                "torn checkpoint accepted")
        broken = bytes([chosen[0] ^ 1]) + chosen[1:]
        require(protect(table, work/"bad", broken, readback, publish) == "refuse",
                "corrupted repair accepted")
        stranded = sorted(set(OWED) - set(coverage(old, receipts, after, options[0], (0,))))
        require(stranded == [2, 3, 4, 5, 6, 7], "unexpected silent-holder dependencies")
        require(service.current(db) == before, "premature overwrite")

    stage = work/"stage"
    require(protect(table, stage, chosen, readback, publish, interrupt="checkpoint")
            == "interrupted" and service.current(db) == before, "checkpoint advanced service")
    if chosen:
        competitor = work/"competing.db"
        copy_db(db, competitor)
        service.submit(competitor, before["pin"], "reserve", 16, Request(4, os.urandom(32)))
        advanced = service.current(competitor)
        require(protect(table, stage, chosen, readback, lambda d: publish(d, competitor))
                == "refuse" and service.current(competitor) == advanced
                and not publication.replies(competitor, service.NAME, advanced["pin"]),
                "competing update accepted a stale plan")

    require(protect(table, stage, chosen, readback, publish, interrupt="replace")
            == "interrupted", "lost acknowledgement control")
    require(service.current(db) == after, "successor did not land")
    require(protect(table, stage, chosen, readback, publish) == "done", "exact retry failed")
    installed = service.current(db)
    saved = publication.replies(db, service.NAME, installed["pin"])
    require(installed == after and saved == {rev: chosen}, "wrong published evidence")
    for silent, material in zip(policies, options):
        require(set(coverage(old, receipts, installed, material, silent, cold=True)) == set(OWED),
                "quoted repair failed after publication")
    # Reopen from the committed bundle only. No staged file or preview is an input.
    isolated = reopened(db, installed, old, receipts)
    require(set(isolated) == set(OWED), "committed bundle failed")
    print(json.dumps(dict(last=order[1], costs=dict(zip(POLICIES, costs)),
                          joint_bytes=len(chosen), service_bytes=installed["live_bytes"],
                          revision=rev, cold_readers=len(isolated))), flush=True)
    return installed, isolated, next_append(out, work, db, old, receipts, source, request)


def main(evidence, cert, out):
    trusted = evidence / "proof/trusted"
    packets = out / "packets"
    query.issue([4], observations.Reader(evidence, cert, trusted=trusted), "public", packets)
    source = observations.Reader(packets, cert, trusted=trusted)
    base = out / "base.db"
    old, receipts = prepare(base, [Request(4, os.urandom(32)) for _ in range(16)], source)
    request = Request(4, os.urandom(32))
    a, proof_a, next_a = exercise(out, base, old, receipts, source, (15, 1), request)
    b, proof_b, next_b = exercise(out, base, old, receipts, source, (1, 15), request)
    require(a["root"] == b["root"] and a["pin"] != b["pin"] and proof_a == proof_b,
            "different final answers")
    require(next_a[0]["root"] == next_b[0]["root"] and next_a[1] == next_b[1],
            "different appended answers")
    print("Both schedules returned identical verified openings for all seven subscribers.")


if __name__ == "__main__":
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
