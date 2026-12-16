"""Run the public observer with ten fresh proposers, then an archive-free successor.

The publisher's local SQLite database models an ordered head. This experiment
also checks the complete deterministic trace from genesis with two different
admissible evidence sources, without asking the publisher to authenticate it.
"""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from observations import Reader as agent_reader
from agent import (REQUESTS, SCOPE, chain, encode, historical, history, initial,
                   open_state, publication, require, transition)

HERE = Path(__file__).resolve().parent


def worker(directory, action, *argv, executable=HERE/"agent.py", refuse=False):
    args = [sys.executable, "-B", str(executable), action, *map(str, argv)]
    done = subprocess.run(args, cwd=directory, text=True, capture_output=True, timeout=60)
    if refuse:
        require(done.returncode != 0 and not done.stdout and "refused" in done.stderr,
                f"expected clean {action} refusal: {done}")
        return None
    require(done.returncode == 0, f"{action} failed: {done.stderr}")
    return json.loads(done.stdout)


def write(path, value):
    path.write_bytes(value if type(value) is bytes else encode(value))
    return path


def negative(fn):
    try:
        fn()
    except ValueError:
        return
    raise AssertionError("unexpected acceptance")


def isolate(dst, cert):
    """Copy the executable closure without the original captures, proofs or DB."""
    app = dst/"panzk/research/public_agent"
    bank = app.parent/"bank"
    footer = dst/"consensus/research/bank"
    for folder in (app, bank, footer):
        folder.mkdir(parents=True, exist_ok=True)
    for name in ("agent.py", "publication.py", "history.py", "observations.py", "chain.py"):
        shutil.copyfile(HERE/name, app/name)
    for name in ("certified.py", "receive.py"):
        shutil.copyfile(HERE.parent/"bank"/name, bank/name)
    shutil.copyfile(HERE.parents[2]/"consensus/research/bank/footer.py", footer/"footer.py")
    shutil.copy2(cert, dst/"cert")
    return app/"agent.py"


def replay(items, source, cert, policy):
    raw = initial()
    costs = []
    answers = []
    for packet in items:
        raw, rows, meta = transition(raw, publication.digest(raw), packet, cert, source, policy)
        answers.extend(rows)
        costs.append(meta["packet_bytes"])
    return raw, answers, costs


def demonstration(work, source, cert):
    db = work/"observer.db"
    origin = initial()
    publication.initialize(db, SCOPE, origin)
    items = chain.packets()
    require(len(items) == 11, "unexpected range")
    raw = origin
    answers = []
    sizes = []
    costs = []
    retries = 0
    for i, packet in enumerate(items[:10]):
        pin = publication.digest(raw)
        with tempfile.TemporaryDirectory(dir=work) as scratch:
            d = Path(scratch)
            path = write(d/"old", raw)
            incoming = write(d/"packet", packet)
            proposal = d/"candidate"
            inputs = ("--before", path, "--pin", pin, "--packet", incoming,
                      "--cert", cert, "--proposal", proposal)
            # The worker has neither a signing key nor the database path.
            has_bank = packet["slot"] in (10, 12)
            work_inputs = ("--evidence", source) if has_bank else ()
            selected = "omitted" if packet["slot"] == 12 else "public"
            offer = worker(d, "propose", *inputs, *work_inputs, "--policy", selected)
            winner = proposal.read_bytes()
            if has_bank:
                # Tamper with a pending answer while leaving the historical
                # records, counters and clock intact. A hash alone is no check.
                bad = json.loads(winner)
                key = next(iter(bad["later"]))
                bad["later"][key][1] = "fabricated"
                write(proposal, bad)
                worker(d, "apply", *inputs, *work_inputs, "--db", db, refuse=True)
                require(publication.read(db, SCOPE) == (i, pin, raw), "changed after refusal")
                write(proposal, winner)
                worker(d, "propose", *inputs[:-1], d/"missing", refuse=True)
            # The publisher chooses its own evidence policy. It has no need
            # to trust the worker, its claimed cost or the proposed answers.
            accepted = worker(d, "apply", *inputs, *work_inputs, "--db", db)
            require(accepted["action"] == "won", "lost head")
            if i == 9:
                # Simulate lost notification. The producer can rederive and
                # retry the exact proposal with different admissible evidence.
                accepted = worker(d, "apply", *inputs, *work_inputs, "--db", db)
                require(accepted["action"] == "retry", "ambiguous retry")
                retries += 1
            require(accepted["answers"] == offer["answers"], "projection mismatch")
            answers.extend(accepted["answers"])
            costs.append((offer["cost"]["packet_bytes"], accepted["cost"]["packet_bytes"]))
            require(publication.read(db, SCOPE) == (i+1, accepted["pin"], winner),
                    "published other bytes")
            raw = winner
            sizes.append(len(raw))

    # Publication orders attempts. Independent readers can reconstruct the
    # same checkpoint by validating the original evidence from a fixed prior.
    pin = publication.digest(raw)
    state = open_state(raw, pin)
    require(len(answers) == state["history"]["count"] == 10, "request count")
    require(historical(raw, pin, 0) == answers[0], "history")
    routes = {}
    for mode in ["public", "omitted"]:
        rebuilt, expected, traffic = replay(items[:10], source, cert, mode)
        require(rebuilt == raw and expected == answers, "different authenticated state")
        routes[mode] = sum(traffic)
    archive = list(map(encode, answers))
    portable = {"answer": answers[6], "proof": history.prove(archive, 6)}
    require(historical(raw, pin, 6, portable) == answers[6], "historical verification")
    negative(lambda: historical(raw, pin, 6))
    negative(lambda: historical(raw, pin, 7, portable))
    lie = deepcopy(portable)
    lie["answer"]["value"] = "00" * 32
    negative(lambda: historical(raw, pin, 6, lie))

    # All ten producer processes are gone, with their working directories.
    cold = work/"replacement"
    executable = isolate(cold, cert)
    before = write(cold/"checkpoint", raw)
    next_input = write(cold/"next", items[10])
    proposal = cold/"new"
    common = ("--before", before, "--pin", pin)
    restored = worker(cold, "answer", *common, "--index", 0, executable=executable)
    require(restored == answers[0], "old answer lost")
    worker(cold, "answer", *common, "--index", 6, refuse=True, executable=executable)
    inputs = (*common, "--packet", next_input, "--proposal", proposal, "--cert", cold/"cert")
    produced = worker(cold, "propose", *inputs, executable=executable)
    require(not produced["cost"]["banks"] and produced["cost"]["packet_bytes"] == 0,
            "bank archive required after restart")
    require(len(produced["answers"]) == 5, "pending work lost")
    # A separate reader can check and adopt this successor without a
    # publisher, even if the ordering store is unavailable. This is a
    # local read guarantee, never a receipt for a global side effect.
    independent = worker(cold, "check", *inputs, executable=executable)
    require(independent["action"] == "verified" and independent["pin"] == produced["pin"],
            "independent adoption failed")
    # A stale parent and a damaged next certificate cannot publish.
    new = proposal.read_bytes()
    conflicting = json.loads(new)
    conflicting["fills"] += 1
    conflicting["expiries"] -= 1
    write(proposal, conflicting)
    worker(cold, "check", *inputs, executable=executable, refuse=True)
    write(proposal, new)
    invalid = deepcopy(items[10])
    invalid["signature"] = "00" * 96
    write(next_input, invalid)
    worker(cold, "apply", *inputs, "--db", db, refuse=True, executable=executable)
    require(publication.read(db, SCOPE) == (10, pin, raw), "failed update took effect")
    write(next_input, items[10])
    published = worker(cold, "apply", *inputs, "--db", db, executable=executable)
    require(published["action"] == "won", "replacement did not publish")
    new_pin = publication.digest(new)
    terminal = open_state(new, new_pin)
    require(publication.read(db,SCOPE) == (11,new_pin,new), "uncertain publication")
    require(not terminal["later"], "unneeded projected outputs retained")
    require(historical(new,new_pin,0) == restored, "retained record changed")
    negative(lambda: historical(new,new_pin,6,portable))
    negative(lambda: open_state(raw,new_pin))
    require(publication.publish(db,SCOPE,10,pin,raw) == "conflict", "rival head accepted")
    require(publication.read(db,SCOPE) == (11,new_pin,new), "rival changed head")
    refreshed = dict(answer=portable["answer"], proof=history.advance(
        history.root(state["history"]),10,6,archive[6],portable["proof"],
        map(encode,published["answers"])))
    require(historical(new,new_pin,6,refreshed) == answers[6], "old witness did not update")
    # Fully independent audit. The output of the isolated issuer must agree
    # with fresh replay of both banks and all eleven clock transitions.
    audit, replayed, _ = replay(items,source,cert,"omitted")
    require(audit == new and replayed == answers + published["answers"], "audit mismatch")
    require(len(replayed) == len(REQUESTS), "request coverage")
    # Independently selectable delivery for a reader who has no publication
    # pin. Package only the dependencies of the questions it actually asks.
    import query
    direct = {}
    for policy in ("public", "omitted"):
        reader = agent_reader(source, cert)
        direct[policy] = {}
        for ids in ([0], [4,5], [11,12], [10,11,12]):
            key = "-".join(map(str,ids))
            packet = work/("query-"+policy+"-"+key)
            query.issue(ids, reader, policy, packet)
            request = agent_reader(packet,cert,trusted=source/"proof/trusted")
            got, bill = query.resolve(ids, request, policy)
            require(got == [replayed[i] for i in ids], "cold direct answer changed")
            direct[policy][key] = dict(bytes=bill["total_bytes"], edges=bill["clock_edges"])
    report = dict(scope=SCOPE, direct=direct, accepted_slots=[p["slot"] for p in items],
                  input_header_bytes=sum(len(encode(p)) for p in items),
                  compressed_headers=chain.FIXTURE.stat().st_size,
                  proposed_and_checked_packet_bytes=costs, independent_replay_bytes=routes,
                  immediate_retries=retries, sizes=sizes+[len(new)], publication_db=db.stat().st_size,
                  handoff=dict(checkpoint=len(raw),pin=32,next_packet=len(encode(items[-1])),
                               restored=restored, unretained_opening=len(encode(portable)),
                               revision=10,first_pin=pin),
                  result=dict(answers=len(replayed),fill_requests=terminal["fills"],
                              expiry_requests=terminal["expiries"],distinct_orders=3,
                              final_pin=new_pin,root=history.root(terminal["history"])))
    write(work/"report.json", report)
    write(work/"archive.json", replayed)
    write(work/"renewed.json", refreshed)
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("evidence", type=Path)
    p.add_argument("--cert", type=Path, default=chain.CERT)
    p.add_argument("--save", type=Path, help="new directory for checkpoints, answers and report")
    args = p.parse_args()
    if args.save:
        args.save.mkdir(parents=True)
        result = demonstration(args.save.resolve(),args.evidence.resolve(),args.cert.resolve())
    else:
        with tempfile.TemporaryDirectory() as scratch:
            result = demonstration(Path(scratch),args.evidence.resolve(),args.cert.resolve())
    print(json.dumps(result,indent=2))
