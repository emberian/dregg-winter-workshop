"""Withhold the earlier bank until every later question is independently answered."""

import argparse
import json
import shutil
import tempfile
from pathlib import Path

import agent
import chain
import experiment
import observations
import publication
import query
import watch

HERE = Path(__file__).resolve().parent
require = agent.require


def run(work, evidence, cert):
    db = work / "order.db"
    packets = chain.packets()
    trusted = evidence / "proof/trusted"
    reader = observations.Reader(evidence, cert, trusted=trusted)
    early = work / "expiry-evidence"
    query.issue([4, 5], reader, "public", early)
    require(not (early / "public/packets/credit").exists(), "unexpected credit dependency")
    watch_bin = HERE / "watch.py"

    def call(where, action, *args, executable=watch_bin, refuse=False):
        return experiment.worker(where, action, *args, executable=executable, refuse=refuse)

    call(work, "init", "--db", db)
    first = []
    maximum = 0
    for packet in packets:
        with tempfile.TemporaryDirectory(dir=work) as temporary:
            actor = Path(temporary)
            _, pin, raw = publication.read(db, watch.SCOPE)
            source = experiment.write(actor / "old", raw)
            item = experiment.write(actor / "slot", packet)
            event = call(
                actor,
                "tick",
                "--db",
                db,
                "--before",
                source,
                "--pin",
                pin,
                "--packet",
                item,
                "--cert",
                cert,
            )
            first.extend(event["available"])
            maximum = max(maximum, event["bytes"])
            if packet["slot"] == 12:
                _, pin, raw = publication.read(db, watch.SCOPE)
                source = experiment.write(actor / "waiting", raw)
                base = (
                    "--db",
                    db,
                    "--before",
                    source,
                    "--pin",
                    pin,
                    "--cert",
                    cert,
                    "--trusted",
                    trusted,
                    "--evidence",
                    early,
                )
                call(actor, "resolve", *base, "--slot", 10, refuse=True)
                require(publication.read(db, watch.SCOPE)[1] == pin, "failed read moved clock")
                # Ignore the first reply as if notification had been lost.
                call(actor, "resolve", *base, "--slot", 12)
                retry = call(actor, "resolve", *base, "--slot", 12)
                require(retry["status"] == "retry" and not retry["available"], "duplicate delivery")
                _, recovered_pin, recovered = publication.read(db, watch.SCOPE)
                first.extend(watch.recover(db, recovered, recovered_pin))
                maximum = max(maximum, len(recovered))

    revision, pin, raw = publication.read(db, watch.SCOPE)
    state = watch.restore(raw, pin)
    require(
        state["state"]["clock"]["slot"] == 13 and set(state["pending"]) == {"10"}, "gap or clock lost"
    )
    require(
        state["state"]["history"]["count"] == 0 and len(first) == 10,
        "confused release with publication order",
    )
    require(first == watch.recover(db, raw, pin), "delayed archive mismatch")

    cold = work / "new-reader"
    binary = experiment.isolate(cold, cert)
    exe = binary.with_name("watch.py")
    shutil.copyfile(watch_bin, exe)
    # This reader needs the bank verifier for the late proof, no previous
    # bank data, clock headers, publication service or answer archive.
    bank_exe = binary.parent.parent / "bank/target/release/bank-xof"
    bank_exe.parent.mkdir(parents=True)
    shutil.copy2(observations.BANK / "target/release/bank-xof", bank_exe)
    shutil.copytree(trusted, cold / "trusted")
    query.issue([0], reader, "omitted", cold / "credit-evidence")
    before = experiment.write(cold / "waiting", raw)
    # A new reader can independently authenticate this gap using only
    # the expired orders and the clock, without trusting the previous host.
    audit = ("--before", before, "--slot", 13, "--cert", cert, "--evidence", early, "--trusted", trusted)
    replay = call(work, "audit", *audit, "--resolved", 12)
    require(replay["pin"] == pin, "independent gap reconstruction disagrees")
    call(work, "audit", *audit, "--resolved", refuse=True)
    after = cold / "caught-up"
    late_args = (
        "--before",
        before,
        "--pin",
        pin,
        "--slot",
        10,
        "--policy",
        "omitted",
        "--evidence",
        cold / "credit-evidence",
        "--trusted",
        cold / "trusted",
        "--cert",
        cold / "cert",
    )
    late = call(cold, "resolve", *late_args, "--out", after, executable=exe)
    require(late["committed"] == list(range(15)) and len(late["available"]) == 5, "wrong release")
    call(
        cold, "close", "--before", after, "--pin", late["pin"], "--out", cold / "ordered", executable=exe
    )
    call(
        cold,
        "resolve",
        "--before",
        after,
        "--pin",
        late["pin"],
        "--evidence",
        cold / "credit-evidence",
        "--cert",
        cold / "cert",
        "--trusted",
        cold / "trusted",
        "--slot",
        10,
        "--out",
        cold / "replayed",
        executable=exe,
        refuse=True,
    )

    # A distinct receiver checks the small public packet. Both wire
    # representations must identify exactly the same new checkpoint.
    accepted = call(
        work,
        "resolve",
        "--db",
        db,
        "--before",
        before,
        "--pin",
        pin,
        "--slot",
        10,
        "--cert",
        cert,
        "--evidence",
        evidence,
        "--trusted",
        trusted,
    )
    require(accepted["pin"] == late["pin"], "public and proof modes diverged")
    _, final_pin, final = publication.read(db, watch.SCOPE)
    require(after.read_bytes() == final, "operator-dependent checkpoint")
    expected, answers, _ = experiment.replay(packets, evidence, cert, "public")
    require((cold / "ordered").read_bytes() == expected, "late answers changed history")
    merged = first + late["available"]
    require(sorted(merged, key=lambda r: r["id"]) == answers, "duplicate or missing publication")
    require(watch.recover(db, final, final_pin) == answers, "public archive recovery failed")
    report = {
        "clock_slot": 13,
        "waiting_revision": revision,
        "waiting_pin": pin,
        "checkpoint_bytes": len(raw),
        "max_before_recovery": maximum,
        "before": [a["id"] for a in first],
        "later": [a["id"] for a in late["available"]],
        "final": final_pin,
        "ordered": publication.digest(expected),
        "ordered_bytes": len(expected),
        "publication_bytes": db.stat().st_size,
        "reply_bytes": sum(len(agent.encode(a)) for a in answers),
        "late_packet_bytes": late["packet_bytes"],
        "public_packet_bytes": accepted["packet_bytes"],
    }
    experiment.write(work / "late.json", report)
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("evidence", type=Path)
    p.add_argument("--cert", type=Path, default=chain.CERT)
    p.add_argument("--save", type=Path)
    a = p.parse_args()
    if a.save:
        a.save.mkdir()
        result = run(a.save.resolve(), a.evidence.resolve(), a.cert.resolve())
    else:
        with tempfile.TemporaryDirectory() as tmp:
            result = run(Path(tmp), a.evidence.resolve(), a.cert.resolve())
    print(json.dumps(result, indent=2))
