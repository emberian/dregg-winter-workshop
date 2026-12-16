"""Local publication adapter for the bounded observer.

Only this checker may write the order store. A proposer names an action and
an independently known predecessor. The store is a shared ordering assumption.
It retains exactly the last reply for recovery after a lost acknowledgment.
"""

import argparse
import hashlib
import json
import sqlite3
import struct
import sys
from pathlib import Path

if __package__:
    from . import agent, chain, history, observations, publication
    from .ledger import BOUND, CAPACITY, SCOPE, Evidence, Ledger, Request
else:
    import agent
    import chain
    import history
    import observations
    import publication
    from ledger import BOUND, CAPACITY, SCOPE, Evidence, Ledger, Request

NAME = "public-demand/v2/" + SCOPE.hex()
REPLY_LIMIT = 16384


def _pack(state, token, last):
    checkpoint = state.checkpoint()
    body = agent.encode(last)
    agent.require(len(body) <= REPLY_LIMIT, "reply exceeds retention budget")
    return struct.pack(">H", len(checkpoint)) + checkpoint + token + body


def _unpack(raw):
    agent.require(len(raw) >= 34, "truncated service record")
    size = int.from_bytes(raw[:2], "big")
    token = raw[2 + size : 34 + size]
    reply = raw[34 + size :]
    agent.require(
        size <= BOUND and len(token) == 32 and 0 < len(reply) <= REPLY_LIMIT, "bad service record"
    )
    checkpoint = raw[2 : 2 + size]
    return Ledger.restore(checkpoint, Ledger.pin(checkpoint)), token, json.loads(reply)


def initialize(db):
    publication.initialize(db, NAME, _pack(Ledger(), bytes(32), None))
    return current(db)


def current(db):
    version, pin, raw = publication.read(db, NAME)
    state, _, last = _unpack(raw)
    return {
        "revision": version,
        "pin": pin,
        "root": state.root,
        "count": state.count,
        "waiting": list(state.waiting),
        "last": last,
        "live_bytes": len(raw),
    }


def answer_leaf(reply):
    """Take only the membership fields of a completed public reply."""
    text = reply["audience"]
    agent.require(type(text) is str and len(text) == 64, "invalid audience")
    request = Request(reply["question"], bytes.fromhex(text))
    return request.leaf(reply["answer"])


def renew_from_reply(old_root, old_count, receipt, root, count, donor):
    """Reopen the same answer using the retry slot or any forwarded opening.

    Use independent heads and a locally retained receipt. The donor conveys
    no authority over the service, the chosen question or the new root.
    Ignore all publication metadata. Return only a proof, or None if these
    valid openings do not suffice. Missing or malformed inputs interrupt.
    """
    return history.graft(
        old_root, old_count, receipt["index"], answer_leaf(receipt), receipt["proof"],
        root, count, donor["index"], answer_leaf(donor), donor["proof"],
    )


def admit(version, waiting, op):
    # A pending request reserves one future publication for its own fill.
    # Even at the u64 boundary, newer work cannot consume reserved turns.
    remaining = waiting + int(op == "reserve") - int(op == "fill")
    agent.require(0 <= remaining <= CAPACITY, "pending capacity exhausted")
    agent.require(version + 1 + remaining <= 2**64 - 1, "reserved publication capacity")


def submit(db, pin, op, index, request=None, *, reader=None, policy="public"):
    """Return the same response on exact immediate retry, independent of transport.

    A completed reply's proof opens its answer at root. For a fill the
    path also opens the pending request at before. Only its leaf changed.
    """
    agent.require(type(index) is int and 0 <= index < 2**64, "bad ordinal")
    agent.require(op in ("reserve", "answer", "fill"), "bad operation")
    agent.require((request is None) == (op == "fill"), "wrong request shape")
    # Resolve identity by the original pending request. Append binds audience
    # and question even when two audiences ask the same thing.
    identity = None if request is None else [request.question, request.audience.hex()]
    token = hashlib.sha256(agent.encode([NAME, pin, op, index, identity])).digest()
    version, head, raw = publication.read(db, NAME)
    state, previous, last = _unpack(raw)
    if previous == token and last is not None:
        return {"status": "retry", "pin": head, "reply": last}
    agent.require(pin == head, "stale service head")
    admit(version, len(state.waiting), op)
    base = state.root
    reply = {"index": index, "op": op, "before": base}
    if op == "reserve":
        state.append(index, request)
    else:
        if op == "fill":
            request = state.pending(index)
        else:
            agent.require(index == state.count, "wrong next ordinal")
        agent.require(reader is not None, "missing reader")
        inputs = Evidence(reader, [request.question], policy)
        if op == "answer":
            answer, proof = state.issue(index, request, inputs)
        else:
            _, answer, proof = state.fill(index, inputs)
        reply.update(answer=answer, proof=proof)
    reply.update(
        root=state.root, count=state.count, question=request.question, audience=request.audience.hex()
    )
    candidate = _pack(state, token, reply)
    _unpack(candidate)
    status = publication.publish(db, NAME, version, head, candidate)
    agent.require(status in ("won", "retry"), "competing update")
    return {"status": status, "pin": publication.digest(candidate), "reply": reply}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=["init", "head", "answer", "reserve", "fill"])
    p.add_argument("db", type=Path)
    p.add_argument("--pin")
    p.add_argument("--index", type=int)
    p.add_argument("--question", type=int)
    p.add_argument("--audience", help="public 32-byte request context in hex")
    p.add_argument("--cert", type=Path, default=chain.CERT)
    p.add_argument("--trusted", type=Path)
    p.add_argument("--evidence", type=Path)
    p.add_argument("--policy", choices=["public", "omitted"], default="public")
    a = p.parse_args()
    try:
        if a.action in ("init", "head"):
            result = initialize(a.db) if a.action == "init" else current(a.db)
        else:
            if a.pin is None or a.index is None:
                p.error("supply the predecessor pin and request index")
            if a.action == "fill":
                if a.question is not None or a.audience is not None:
                    p.error("the pending position already binds the question and audience")
                req = None
            else:
                if a.question is None or a.audience is None:
                    p.error("choose the question and public audience digest")
                req = Request(a.question, bytes.fromhex(a.audience))
            reader = None
            if a.evidence:
                if not a.trusted:
                    p.error("supply independent --trusted policy")
                reader = observations.Reader(a.evidence, a.cert, trusted=a.trusted)
            result = submit(a.db, a.pin, a.action, a.index, req, reader=reader, policy=a.policy)
        print(agent.encode(result).decode())
    except (ValueError, OSError, sqlite3.Error, TypeError, KeyError, RuntimeError, OverflowError) as e:
        sys.exit(f"refused ({e})")
