"""Permissionless historical observer with separately checked clock and evidence steps.

One clock event records every due bank commitment. A later resolution uses
the exact pinned source even after other slots and requests have completed.
The order of arrival affects availability but not the completed history.
"""

import argparse
import hashlib
import json
import sqlite3
import sys
from pathlib import Path

if __package__:
    from . import agent, chain, history, observations, publication
else:
    import agent
    import chain
    import history
    import observations
    import publication

encode, require = agent.encode, agent.require
REQUESTS = agent.REQUESTS
SCOPE = hashlib.sha256(encode(["PanZK/public-agent/delivery/v1", agent.SCOPE])).hexdigest()
SOURCES = {name: min(s for s, n, _ in REQUESTS if n == name) for _, name, _ in REQUESTS}
SLOTS = sorted(set(SOURCES.values()))


def initial():
    return encode({"scope": SCOPE, "state": json.loads(agent.initial()), "pending": {}})


def revision(snapshot):
    """One update per header plus one per resolved bank, even on late delivery."""
    state = snapshot["state"]
    due = sum(slot <= state["clock"]["slot"] for slot in SLOTS)
    return state["headers"]["count"] + due - len(snapshot["pending"])


def ready(state):
    """Ready to answer but waiting on earlier requests for ordered inclusion."""
    return {
        int(k): agent.output(int(k), *pair)
        for k, pair in state["later"].items()
        if REQUESTS[int(k)][0] <= state["clock"]["slot"]
    }


def restore(raw, pin):
    require(publication.digest(raw) == pin, "wrong delivery checkpoint")
    snap = json.loads(raw)
    require(
        encode(snap) == raw and set(snap) == {"scope", "state", "pending"} and snap["scope"] == SCOPE,
        "wrong delivery schema",
    )
    state, pending = snap["state"], snap["pending"]
    slot = state["clock"]["slot"]
    require(
        state["scope"] == agent.SCOPE and type(slot) is int and chain.START <= slot <= chain.LAST,
        "wrong observer or clock",
    )
    require(state["headers"]["count"] == slot - chain.START, "wrong header count")
    history.root(state["headers"])
    require(set(pending) <= {str(s) for s in SLOTS if s <= slot}, "unknown pending bank")
    for at, mark in pending.items():
        require(mark["slot"] == int(at) and set(mark) == {"slot", "block", "bank"}, "bad pending anchor")
        for field in ("bank", "block"):
            require(
                len(mark[field]) == 64 and bytes.fromhex(mark[field]).hex() == mark[field],
                "bad pending digest",
            )
    available = {
        i
        for i, (_, name, _) in enumerate(REQUESTS)
        if SOURCES[name] <= slot and str(SOURCES[name]) not in pending
    }
    count = next(
        (i for i, (at, _, _) in enumerate(REQUESTS) if at > slot or i not in available), len(REQUESTS)
    )
    require(
        state["history"]["count"] == count and state["fills"] + state["expiries"] == count,
        "wrong ordered prefix",
    )
    require(
        set(state["later"]) == {str(i) for i in available if i >= count},
        "missing or surplus projections",
    )
    root = history.root(state["history"])
    if count > agent.BOOKMARK:
        saved = state["saved"]
        agent.validate_answer(agent.BOOKMARK, saved["answer"])
        require(
            history.verify(root, count, agent.BOOKMARK, encode(saved["answer"]), saved["proof"]),
            "damaged bookmark",
        )
    else:
        require(state["saved"] is None, "premature bookmark")
    if not pending:
        # A completed snapshot is also a standard observer checkpoint.
        closed = encode(state)
        agent.open_state(closed, publication.digest(closed))
    return snap


def _finish(snap, before, budget):
    state = snap["state"]
    committed = agent.drain(state)
    # Do not emit a queued answer twice when it moves into the ordered log.
    visible = {r["id"]: r for r in committed}
    visible.update(ready(state))
    for i, old in before.items():
        require(visible[i] == old, "changed answer")
    released = [visible[i] for i in sorted(visible.keys() - before.keys())]
    raw = encode(snap)
    pin = publication.digest(raw)
    checked = restore(raw, pin)
    result = {
        "revision": revision(checked),
        "pin": pin,
        "slot": state["clock"]["slot"],
        "pending": sorted(map(int, snap["pending"])),
        "available": released,
        "committed": [r["id"] for r in committed],
        "prefix": state["history"]["count"],
        "packet_bytes": budget,
        "bytes": len(raw),
    }
    if not snap["pending"]:
        result["ordered_pin"] = publication.digest(encode(state))
    return raw, result


def tick(raw, pin, packet, cert):
    snap = restore(raw, pin)
    state = snap["state"]
    before = ready(state)
    clock, signal = chain.advance(state["clock"], packet, cert)
    require(clock["slot"] == state["clock"]["slot"] + 1, "clock jump")
    slot = clock["slot"]
    if slot in SLOTS:
        # A signed but unrelated fork must not create an unresolvable wait.
        for name in agent.compile_plan(slot)[1]:
            require(
                signal["block"] == observations.BLOCKS[observations.PACKET[name]],
                "unexpected source block",
            )
        snap["pending"][str(slot)] = {k: signal[k] for k in ("slot", "block", "bank")}
    state["clock"] = clock
    state["headers"] = history.append(state["headers"], encode([agent.SCOPE, signal]))
    return _finish(snap, before, len(encode(packet)))


def resolve(raw, pin, slot, reader, policy="public"):
    snap = restore(raw, pin)
    require(type(slot) is int and str(slot) in snap["pending"], "bank not pending")
    state = snap["state"]
    before = ready(state)
    mark = snap["pending"][str(slot)]
    sources = agent.compile_plan(slot)[1]
    facts, meta = reader.observe(list(sources), policy)
    for name, fact in zip(sources, facts, strict=True):
        require(
            fact["name"] == name and all(fact[k] == v for k, v in mark.items()), "wrong historical bank"
        )
        for i, field in sources[name]:
            require(str(i) not in state["later"], "duplicate answer")
            state["later"][str(i)] = agent.project(fact, field)
    del snap["pending"][str(slot)]
    return _finish(snap, before, meta["packet_bytes"])


def publish(db, raw, pin, action):
    """Only a receiver-owned checker chooses action. No raw candidate writes."""
    version = revision(restore(raw, pin))
    proposal, report = action(raw, pin)
    require(report["revision"] == version + 1, "wrong delivery revision")
    rows = {a["id"]: encode(a) for a in report["available"]}
    status = publication.publish(db, SCOPE, version, pin, proposal, replies_by_id=rows)
    require(status in ("won", "retry"), "stale delivery")
    # A retry recovers the head. It must not invite a second delivery.
    if status == "retry":
        report.update(available=[], committed=[])
    return proposal, dict(report, status=status)


def recover(db, raw, pin):
    """Validate *every* stored reply, including those ahead of a gap."""
    state = restore(raw, pin)["state"]
    rows = publication.replies(db, SCOPE, pin)
    count = state["history"]["count"]
    ahead = ready(state)
    require(set(rows) == set(range(count)) | set(ahead), "incomplete public archive")
    frontier = history.initial()
    fills = 0
    for i in range(count):
        answer = json.loads(rows[i])
        agent.validate_answer(i, answer)
        fills += int(answer["kind"] == "fill")
        frontier = history.append(frontier, rows[i])
    require(fills == state["fills"] and count - fills == state["expiries"], "archive count mismatch")
    require(frontier == state["history"], "archive disagrees with history")
    for i, answer in ahead.items():
        require(rows[i] == encode(answer), "archive disagrees with staged answer")
    return [json.loads(rows[i]) for i in sorted(rows)]


def audit(raw, target, resolved, packets, cert, reader, policy="public"):
    """Check a partial checkpoint with no prior trust in the submitting worker.

    Target slot and resolved banks are chosen independently. Matching a
    derivable state makes no claim about a publisher's latest revision.
    """
    require(type(target) is int and chain.START <= target <= chain.LAST, "bad target")
    require(
        len(set(resolved)) == len(resolved) and all(s in SLOTS and s <= target for s in resolved),
        "bad source set",
    )
    candidate = initial()
    for packet in packets[: target - chain.START]:
        candidate, _ = tick(candidate, publication.digest(candidate), packet, cert)
    require(json.loads(candidate)["state"]["clock"]["slot"] == target, "incomplete clock")
    # Intentionally take the opposite order from the late-delivery experiment.
    for slot in sorted(resolved):
        candidate, _ = resolve(candidate, publication.digest(candidate), slot, reader, policy)
    require(raw == candidate, "checkpoint disagrees with independent replay")
    return publication.digest(candidate)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=["init", "tick", "resolve", "inspect", "close", "recover", "audit"])
    p.add_argument("--before", type=Path)
    p.add_argument("--pin")
    p.add_argument("--packet", type=Path)
    p.add_argument("--slot", type=int)
    p.add_argument("--resolved", type=int, nargs="*", help="receiver-selected bank slots for audit")
    p.add_argument("--headers", type=Path, default=chain.FIXTURE)
    p.add_argument("--evidence", type=Path)
    p.add_argument("--trusted", type=Path)
    p.add_argument("--cert", type=Path, default=chain.CERT)
    p.add_argument("--policy", choices=["public", "omitted"], default="public")
    p.add_argument("--out", type=Path)
    p.add_argument("--db", type=Path, help="optional receiver-owned order store")
    a = p.parse_args()
    if a.action == "audit":
        if not a.before or a.slot is None or a.resolved is None:
            p.error("audit needs --before, --slot and --resolved")
        reader = None
        if a.resolved:
            if not a.evidence or not a.trusted:
                p.error("supply --evidence and receiver-owned --trusted")
            reader = observations.Reader(a.evidence, a.cert, trusted=a.trusted)
        pin = audit(
            agent.bounded(a.before, 32768),
            a.slot,
            a.resolved,
            chain.packets(a.headers),
            a.cert,
            reader,
            a.policy,
        )
        print(
            encode({"action": "verified", "slot": a.slot, "resolved": a.resolved, "pin": pin}).decode()
        )
        return
    if a.out is not None and (a.out.exists() or a.out.is_symlink()):
        p.error("choose a fresh output path")
    if a.action == "init":
        raw = initial()
        if a.db:
            publication.initialize(a.db, SCOPE, raw)
            _, _, raw = publication.read(a.db, SCOPE)
        report = {
            "pin": publication.digest(raw),
            "revision": revision(restore(raw, publication.digest(raw))),
        }
    else:
        if not a.before or not a.pin:
            p.error("supply --before and an independently authenticated --pin")
        raw = agent.bounded(a.before, 32768)
        snap = restore(raw, a.pin)
        if a.db and a.action in ("inspect", "close"):
            require(
                publication.read(a.db, SCOPE) == (revision(snap), a.pin, raw),
                "stale delivery checkpoint",
            )
        if a.action == "recover":
            if not a.db:
                p.error("choose the receiver's --db")
            print(encode(recover(a.db, raw, a.pin)).decode())
            return
        if a.action == "inspect":
            print(
                encode(
                    {
                        "revision": revision(snap),
                        "pending": snap["pending"],
                        "ready": ready(snap["state"]),
                        "prefix": snap["state"]["history"]["count"],
                    }
                ).decode()
            )
            return
        if a.action == "close":
            require(not snap["pending"], "incomplete delivery")
            raw = encode(snap["state"])
            report = {
                "ordered_pin": publication.digest(raw),
                "slot": snap["state"]["clock"]["slot"],
                "checked_against_store": bool(a.db),
            }
        else:
            if a.action == "tick":
                if not a.packet:
                    p.error("supply a signed --packet")
                item = json.loads(agent.bounded(a.packet, 16384))

                def action(old, pin):
                    return tick(old, pin, item, a.cert)
            else:
                if not (a.evidence and a.trusted and a.slot is not None):
                    p.error("supply --slot, --evidence and independent --trusted")
                reader = observations.Reader(a.evidence, a.cert, trusted=a.trusted)

                def action(old, pin):
                    return resolve(old, pin, a.slot, reader, a.policy)

            raw, report = publish(a.db, raw, a.pin, action) if a.db else action(raw, a.pin)
    if a.out:
        try:
            with a.out.open("xb") as f:
                f.write(raw)
        except OSError as exc:
            if a.db and a.action in ("tick", "resolve"):
                sys.exit(
                    f"Order store committed. Recover with init --db and a fresh output path ({exc})"
                )
            raise
    elif not a.db:
        p.error("a standalone reader needs a fresh --out path")
    print(encode(report).decode())


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, IndexError, RuntimeError, sqlite3.Error) as exc:
        sys.exit(f"refused ({exc})")
