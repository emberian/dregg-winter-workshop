"""Reproduce bounded continuation, receipt renewal and terminal agreement."""

import argparse
import json
import shutil
import subprocess
import sys
from pathlib import Path

import history
import query
from agent import encode, require
from chain import CERT
from experiment import isolate
from ledger import Ledger, apply_updates, extend_receipt
from long_run import DEFAULT, LATE, READY, check_subscriber, demand, reader, save
from service import answer_leaf

HERE = Path(__file__).resolve().parent


def exercise(work, source, cert, count):
    work.mkdir()
    trusted = source / "proof/trusted"

    def execute(action, path, *, base=HERE, evidence=source, policy=trusted, verifier=cert, extra=()):
        command = [
            sys.executable,
            "-B",
            base / "long_run.py",
            action,
            path,
            "--evidence",
            evidence,
            "--trusted",
            policy,
            "--cert",
            verifier,
            "--count",
            str(count),
            *extra,
        ]
        return json.loads(subprocess.check_output(command, cwd=path.parent))

    first = work / "issuer"
    sent = execute("stage", first)

    # The old worker is gone. Transfer the checkpoint, not the archive.
    cold = work / "replacement"
    base = isolate(cold, cert).parent
    for f in ("query.py", "ledger.py", "long_run.py"):
        shutil.copyfile(HERE / f, base / f)
    binary = base.parent / "bank/target/release/bank-xof"
    binary.parent.mkdir(parents=True)
    shutil.copy2(HERE.parent / "bank/target/release/bank-xof", binary)
    shutil.copytree(trusted, cold / "trusted")
    shutil.copyfile(first / "checkpoint", cold / "checkpoint")
    late = cold / "late"
    query.issue(list(LATE), reader(source, cert, trusted), "omitted", late)
    require(not (late / "proof/packets/expire").exists(), "accidental expiry dependency")
    done = execute(
        "resume",
        cold,
        base=base,
        evidence=late,
        policy=cold / "trusted",
        verifier=cold / "cert",
        extra=["--pin", sent["pin"]],
    )
    raw = (cold / "closed").read_bytes()
    closed = Ledger.restore(raw, done["pin"])
    require(not closed.waiting and closed.count == count, "unfinished requests")

    # A separate reader regenerates the public input sequence and computes
    # the root once in-order. It does not consume issuer or replacement state.
    audit_input = work / "audit-evidence"
    query.issue(list(LATE + READY), reader(source, cert, trusted), "public", audit_input)
    audit = execute("audit", work / "audit", evidence=audit_input)
    require(audit["root"] == closed.root == done["root"], "history differs from on-time answers")
    subscriber = json.loads((first / "subscriber.json").read_bytes())
    changes = json.loads((cold / "updates.json").read_bytes())
    renewed = check_subscriber(subscriber, changes, sent["root"], closed.root, count)
    # This reader receives no change log. It has independent roots
    # plus the opening it accepted when its own response arrived.
    compact = (cold / "renew.bin").read_bytes()
    leaf = demand(count - 1).leaf(subscriber["answer"])
    small = apply_updates(
        sent["root"], closed.root, count, count - 1, leaf, subscriber["proof"], compact
    )
    require(small == renewed, "selective renewal diverged")
    early_cost = None
    if count >= 8:
        long_absent = json.loads((first / "early-subscriber.json").read_bytes())
        bridge = (cold / "bridge.bin").read_bytes()
        update = (cold / "early-renew.bin").read_bytes()
        old_leaf = demand(7).leaf(long_absent["answer"])
        extended = extend_receipt(
            long_absent["root"], sent["root"], 8, count, 7, old_leaf, long_absent["proof"], bridge
        )
        via_bridge = apply_updates(sent["root"], closed.root, count, 7, old_leaf, extended, update)
        # Independent alternative. Neither the issuer's checkpoint nor a
        # before-fill bridge is an input to this renewal.
        donor = {k: changes[-1][k] for k in ("index", "question", "audience", "answer", "proof")}
        suffix = history.project_path(closed.root, count, 7, donor["index"],
                                      answer_leaf(donor), donor["proof"])
        via_last = history.try_graft(long_absent["root"], 8, 7, old_leaf, long_absent["proof"],
                                     closed.root, count, suffix)
        require(via_last == via_bridge, "last reply and two-stage renewal differ")
        early_cost = {"appends": count - 8, "bridge_bytes": len(bridge), "change_bytes": len(update),
                      "last_opening_json_bytes": len(encode(donor)), "projected_bytes": len(suffix)}
    report = {
        "early": early_cost,
        "renewal_bytes": len(compact),
        "issued": sent,
        "resumed": done,
        "independent": audit,
        "subscriber_bytes": (first / "subscriber.json").stat().st_size,
        "renewed_proof_bytes": len(encode(renewed)),
    }
    save(work / "measurements.json", report)
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("evidence", type=Path)
    p.add_argument("--cert", type=Path, default=CERT)
    p.add_argument("--count", type=int, default=DEFAULT)
    p.add_argument("--save", type=Path, required=True)
    a = p.parse_args()
    print(
        json.dumps(
            exercise(a.save.resolve(), a.evidence.resolve(), a.cert.resolve(), a.count), indent=2
        )
    )
