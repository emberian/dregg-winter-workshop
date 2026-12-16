"""A public, clocked observer for the Run10 orders. No executor key.

The program, predecessor pin and ordering source belong to the receiver.
A proposed result is compared with an independently executed transition.
Route costs, witnesses and operator identities never enter the state.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
import sqlite3

if __package__:
    from . import chain, history, observations, publication
else:
    import chain
    import history
    import observations
    import publication


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def require(condition, message):
    if not condition:
        raise ValueError(message)


# A finite public subscription. Five different questions per real order.
# Eagerly answer only due requests. Retain just the fields needed by later
# requests, projected when their original evidence is available.
REQUESTS = (
    (10, "credit", "outcome"), (10, "credit", "payer"), (10, "credit", "recipient"),
    (11, "credit", "outcome_time"),
    (12, "expire", "outcome"), (12, "second", "outcome"),
    (12, "expire", "payer"), (12, "second", "payer"),
    (12, "expire", "outcome_time"), (12, "second", "outcome_time"),
    (13, "credit", "root"), (13, "expire", "root"), (13, "second", "root"),
    (13, "expire", "recipient"), (13, "second", "recipient"),
)
BOOKMARK = 0
VERSION = "PanZK/public-agent/watch/v1"
SCOPE = hashlib.sha256(encode([VERSION, chain.initial(), chain.GENESIS, chain.VOTER, chain.STAKE, chain.VERSION, observations.SCOPE,
                               observations.REG, observations.BLOCKS, REQUESTS, BOOKMARK])).hexdigest()


def initial():
    return encode(dict(scope=SCOPE, clock=chain.initial(), headers=history.initial(),
                       history=history.initial(), fills=0, expiries=0, later={}, saved=None))


def open_state(raw, pin):
    """A checkpoint authenticates to a *separate* pin, never its own digest."""
    require(publication.digest(raw) == pin, "wrong checkpoint")
    state = json.loads(raw)
    require(type(state) is dict and raw == encode(state) and state["scope"] == SCOPE,
            "wrong program or encoding")
    require(all(type(state[k]) is int and state[k] >= 0 for k in ("fills","expiries")),
            "invalid counters")
    require(type(state["clock"]["slot"]) is int and chain.START <= state["clock"]["slot"] <= chain.LAST,
            "clock outside profile")
    count = state["history"]["count"]
    require(count == state["fills"] + state["expiries"], "counter mismatch")
    require(state["headers"]["count"] == state["clock"]["slot"] - chain.initial()["slot"],
            "clock mismatch")
    slot = state["clock"]["slot"]
    require(count == sum(at <= slot for at, _, _ in REQUESTS), "unfinished observations")
    seen = {name for at, name, _ in REQUESTS if at <= slot}
    needed = {str(i) for i, (at, name, _) in enumerate(REQUESTS) if name in seen and at > slot}
    require(set(state["later"]) == needed, "missing or extra deferred answers")
    history.root(state["headers"])
    root = history.root(state["history"])
    if count > BOOKMARK:
        saved = state["saved"]
        validate_answer(BOOKMARK, saved["answer"])
        require(history.verify(root, count, BOOKMARK, encode(saved["answer"]), saved["proof"]),
                "damaged retained answer")
    else:
        require(state["saved"] is None, "premature answer")
    return state


def compile_plan(slot):
    """Walk from each due projection to its first admissible source read.

    A later release slot is a clock condition. It must never change which
    historical order or block is being queried.
    """
    # The earliest release for each name is also the pinned observation slot.
    due = [(i, name, field) for i, (at, name, field) in enumerate(REQUESTS) if at == slot]
    sources = {}
    for i, name, field in due:
        if any(n == name and at < slot for at, n, _ in REQUESTS):
            continue
        if name not in sources:
            sources[name] = [(j, f) for j, (_, n, f) in enumerate(REQUESTS) if n == name]
    return due, sources


def project(fact, field):
    body = bytes.fromhex(fact["record"])
    require(len(body) == 197 and body[136] in (1, 2), "invalid outcome")
    kind = "fill" if body[136] == 1 else "expiry"
    value = {"outcome": kind, "outcome_time": int.from_bytes(body[137:145], "big"),
             "payer": body[145:177].hex(), "recipient": body[177:].hex() if kind == "fill" else None,
             "root": fact["root"]}[field]
    return [kind, value]


def output(index, kind, value):
    slot, name, field = REQUESTS[index]
    return dict(scope=SCOPE, id=index, order=name, field=field, kind=kind,
                released=slot, value=value)


def validate_answer(i, answer):
    require(type(i) is int and 0 <= i < len(REQUESTS), "unknown question")
    require(answer["kind"] in ("fill","expiry") and
            encode(answer) == encode(output(i, answer["kind"], answer["value"])),
            "wrong question")


def drain(state):
    """Commit the maximal available prefix in pinned request order."""
    answers = []
    while (i := state["history"]["count"]) < len(REQUESTS):
        if REQUESTS[i][0] > state["clock"]["slot"] or str(i) not in state["later"]:
            break
        hist = state["history"]
        kind, value = state["later"].pop(str(i))
        answer = output(i, kind, value)
        record = encode(answer)
        if i == BOOKMARK:
            state["saved"] = dict(answer=answer, proof=history.new_witness(hist, record))
        elif i > BOOKMARK:
            saved = state["saved"]
            saved["proof"] = history.advance(history.root(hist), i, BOOKMARK, encode(saved["answer"]),
                                              saved["proof"], [record])
        state["history"] = history.append(hist, record)
        state["fills" if kind == "fill" else "expiries"] += 1
        answers.append(answer)
    return answers


def advance(raw, pin, packet, cert, *, reader=None, policy="public"):
    """Derive one successor from the checked predecessor. No persistence."""
    require(policy in ("public", "omitted"), "unknown evidence policy")
    state = open_state(raw, pin)
    clock, signal = chain.advance(state["clock"], packet, cert)
    require(clock["slot"] == state["clock"]["slot"] + 1, "clock jump")
    due, sources = compile_plan(clock["slot"])
    later = state["later"]
    meta = dict(packet_bytes=0, registration_bytes=0, policy_bytes=0, banks=[], policy=policy)
    if sources:
        require(reader is not None, "missing bank reader")
        facts, meta = reader.observe(list(sources), policy)
        for name, fact in zip(sources, facts, strict=True):
            require(fact["name"] == name and all(fact[k] == signal[k] for k in ("slot", "block", "bank")),
                    "observation on another chain")
            for i, field in sources[name]:
                require(str(i) not in later, "duplicate staging")
                later[str(i)] = project(fact, field)

    state["clock"] = clock
    state["headers"] = history.append(state["headers"], encode([SCOPE, signal]))
    answers = drain(state)
    require(len(answers) == len(due), "unavailable projection")
    candidate = encode(state)
    # Check the next reader's invariants before offering or publishing
    # anything. This structural check carries no authority of its own.
    open_state(candidate, publication.digest(candidate))
    return candidate, answers, meta


def transition(raw, pin, packet, cert, root=None, policy="public"):
    state = open_state(raw, pin)
    _, sources = compile_plan(state["clock"]["slot"] + 1)
    reader = observations.Reader(root, cert) if sources and root is not None else None
    return advance(raw, pin, packet, cert, reader=reader, policy=policy)


def historical(raw, pin, index, supplied=None):
    state = open_state(raw, pin)
    if supplied is None:
        require(index == BOOKMARK and state["saved"] is not None, "opening required")
        supplied = state["saved"]
    answer = supplied["answer"]
    h = state["history"]
    require(history.verify(history.root(h), h["count"], index, encode(answer), supplied["proof"]),
            "invalid historical answer")
    validate_answer(index, answer)
    return answer


def certify(raw, pin, packet, proposal, cert, root=None, policy="public"):
    candidate, answers, meta = transition(raw, pin, packet, cert, root, policy)
    require(candidate == proposal, "independent replay disagrees with proposed state")
    return answers, meta


def apply(db, raw, pin, packet, proposal, cert, root=None, policy="public"):
    """The checker is the only writer. The executor can only supply bytes."""
    answers, meta = certify(raw, pin, packet, proposal, cert, root, policy)
    rev = json.loads(raw)["headers"]["count"]
    result = publication.publish(db, SCOPE, rev, pin, proposal)
    require(result in ("won", "retry"), "stale predecessor")
    return result, answers, meta


def bounded(path, maximum):
    with path.open("rb") as file:
        raw = file.read(maximum + 1)
    require(len(raw) <= maximum, "oversized input")
    return raw


def reconstruct(slot, packets, cert, root, policy):
    """Derive a head at the reader's chosen slot without a previous state pin."""
    require(type(slot) is int and chain.START <= slot <= chain.LAST, "unknown target slot")
    raw = initial()
    used = 0
    for item in packets[:slot-chain.START]:
        raw, _, budget = transition(raw, publication.digest(raw), item, cert, root, policy)
        used += budget["packet_bytes"]
    require(json.loads(raw)["clock"]["slot"] == slot, "incomplete prefix")
    return raw, used


def issue_opening(raw, pin, archive, index):
    """An untrusted archive may build a proof but cannot select the root."""
    state = open_state(raw, pin)
    require(type(archive) is list and len(archive) == state["history"]["count"],
            "archive count mismatch")
    proof = history.prove(list(map(encode, archive)), index)
    packet = dict(answer=archive[index], proof=proof)
    historical(raw, pin, index, packet)
    return packet


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=("init", "propose", "check", "apply", "answer", "audit", "open"))
    p.add_argument("--db", type=Path)
    p.add_argument("--before", type=Path)
    p.add_argument("--pin")
    p.add_argument("--packet", type=Path)
    p.add_argument("--slot", type=int, help="independently chosen target for audit")
    p.add_argument("--headers", type=Path, default=chain.FIXTURE)
    p.add_argument("--proposal", type=Path)
    p.add_argument("--cert", type=Path, default=chain.CERT)
    p.add_argument("--evidence", type=Path)
    p.add_argument("--policy", choices=("public", "omitted"), default="public")
    p.add_argument("--index", type=int, default=BOOKMARK)
    p.add_argument("--opening", type=Path)
    p.add_argument("--archive", type=Path)
    a = p.parse_args()
    if a.action in ("init","apply") and a.db is None:
        p.error("choose the receiver's --db")
    if a.action == "audit":
        if a.before is None or a.slot is None:
            p.error("audit requires --before checkpoint and independent --slot")
        expected, traffic = reconstruct(a.slot, chain.packets(a.headers), a.cert, a.evidence, a.policy)
        require(bounded(a.before,32768) == expected, "unverified checkpoint")
        print(encode(dict(action="replayed",slot=a.slot,pin=publication.digest(expected),
                          packet_bytes=traffic)).decode())
        return
    if a.action == "init":
        publication.initialize(a.db, SCOPE, initial())
        revision, pin, raw = publication.read(a.db, SCOPE)
        open_state(raw, pin)
        print(encode(dict(action="enrolled", revision=revision, pin=pin)).decode())
        return
    if a.before is None or a.pin is None:
        p.error("choose --before and the independently trusted --pin")
    raw = bounded(a.before, 32768)
    if a.action == "open":
        if not a.archive:
            p.error("choose an untrusted --archive")
        print(encode(issue_opening(raw, a.pin, json.loads(bounded(a.archive, 65536)), a.index)).decode())
        return
    if a.action == "answer":
        opening = json.loads(bounded(a.opening,16384)) if a.opening else None
        print(encode(historical(raw, a.pin, a.index, opening)).decode())
        return
    if a.packet is None or a.proposal is None:
        p.error("choose --packet and --proposal")
    packet = json.loads(bounded(a.packet, 16384))
    if a.action == "propose":
        proposal, answers, cost = transition(raw, a.pin, packet, a.cert, a.evidence, a.policy)
        with a.proposal.open("xb") as f:
            f.write(proposal)
        action = "proposed"
    else:
        proposal = bounded(a.proposal, 32768)
        if a.action == "check":
            answers, cost = certify(raw, a.pin, packet, proposal, a.cert, a.evidence, a.policy)
            action = "verified"
        else:
            action, answers, cost = apply(a.db, raw, a.pin, packet, proposal, a.cert, a.evidence, a.policy)
    print(encode(dict(action=action, pin=publication.digest(proposal), answers=answers, cost=cost)).decode())


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError, RuntimeError, OverflowError, sqlite3.Error, IndexError) as exc:
        sys.exit(f"refused ({exc})")
