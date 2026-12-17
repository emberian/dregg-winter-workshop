"""Exercise two application decisions on the workshop's local publication store.

Only a trusted transition checker can call commit. Inputs below stand for
already authorized decisions. No assets, secrets, authentication or network.
"""
import json
import sys
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Barrier

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from panzk.research.public_agent import publication as pub


def encode(*fields):
    return json.dumps(fields, ensure_ascii=True, separators=(",", ":")).encode()


@dataclass(frozen=True)
class Offer:
    scope: str
    revision: int
    head: str


def current(db, scope):
    revision, head, _ = pub.read(db, scope)
    return Offer(scope, revision, head)


def commit(db, offer, record):
    # Bind the resulting head to the instruction even if both UIs say "closed".
    if json.loads(record)[:3] != [offer.scope, offer.revision, offer.head]:
        raise ValueError("decision belongs to another offer")
    state = encode("closed", pub.digest(record))
    return pub.publish(db, offer.scope, offer.revision, offer.head, state,
                       replies_by_id={offer.revision: record})


def lookup(db, offer):
    # Local trusted archive. A newer head does not erase an earlier decision.
    _, pin, _ = pub.read(db, offer.scope)
    record = pub.replies(db, offer.scope, pin)[offer.revision]
    assert json.loads(record)[:3] == [offer.scope, offer.revision, offer.head]
    return record


def interview(offer, which):
    # Replacing the draft closes this offer and requires new approval.
    kind = ("release", "withdraw", "supersede")[which]
    return encode(offer.scope, offer.revision, offer.head, kind,
                  None if which else "sealed-package-reference")


def dispatch(db, inbox, offer):
    # A fresh dispatcher uses only the archive. This second, independent
    # database models a library inbox, with one slot per approved edition.
    record = lookup(db, offer)
    _, _, _, kind, package = json.loads(record)
    if kind != "release":
        assert package is None
        return "withheld"
    slot = pub.digest(encode(offer.scope, offer.revision, offer.head))
    pub.initialize(inbox, slot, b"empty")
    return pub.publish(inbox, slot, 0, pub.digest(b"empty"), encode(package))


def delta(offer, which):
    # The offered parcel has seven drops. One downstream address wins all.
    return encode(offer.scope, offer.revision, offer.head, "route", "west" if which else "east", 7)


def experiment(db, scope, decide, schedule):
    draft = encode("open", scope, "edition-1")
    pub.initialize(db, scope, draft)
    offer = current(db, scope)
    records = [decide(offer, i) for i in range(3 if decide is interview else 2)]
    if schedule == "race":
        start = Barrier(len(records), timeout=10)

        def submit(record):
            start.wait()
            return commit(db, offer, record)

        with ThreadPoolExecutor(len(records)) as pool:
            outcomes = list(pool.map(submit, records))
    else:
        outcomes = [""] * len(records)
        for i in schedule:
            outcomes[i] = commit(db, offer, records[i])
    assert sorted(outcomes) == ["conflict"] * (len(records) - 1) + ["won"]

    # Simulate loss of both replies. The reader uses only the old offer
    # and the trusted store, never either proposer's result.
    winner = lookup(db, offer)
    assert winner == records[outcomes.index("won")]
    assert commit(db, offer, winner) == "retry"
    # Reopen with identical bytes. Old approval must not apply at revision 2.
    assert pub.publish(db, scope, 1, current(db, scope).head, draft) == "won"
    fresh = current(db, scope)
    assert fresh.head == offer.head and fresh.revision == 2
    assert all(commit(db, offer, record) == "conflict" for record in records)
    try:
        commit(db, fresh, winner)
    except ValueError as exc:
        assert str(exc) == "decision belongs to another offer"
    else:
        raise AssertionError("old decision accepted for new revision")
    assert lookup(db, offer) == winner
    assert len(pub.replies(db, scope, fresh.head)) == 1
    if decide is interview:
        inbox = db.with_suffix(".inbox")
        deliveries = [dispatch(db, inbox, offer) for _ in range(2)]
        if json.loads(winner)[3] == "release":
            assert deliveries == ["won", "retry"]
        else:
            assert deliveries == ["withheld", "withheld"] and not inbox.exists()
    return json.loads(winner)[3:]


def main():
    with TemporaryDirectory() as tmp:
        for scope, decide, n in [("interview", interview, 3), ("reach", delta, 2)]:
            for order in [*permutations(range(n)), "race"]:
                db = Path(tmp) / (scope + str(order))
                print(scope, order, experiment(db, scope, decide, order))
        # Counterexample to treating a second writer's private copy as failover.
        for i in (0, 1):
            db = Path(tmp) / f"isolated-{i}"
            pub.initialize(db, "reach", b"same parcel")
            offer = current(db, "reach")
            assert commit(db, offer, delta(offer, i)) == "won"
        print("Independent ordering stores accepted both routes for one parcel.")


if __name__ == "__main__":
    main()
