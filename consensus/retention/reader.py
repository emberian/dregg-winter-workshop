"""One receipt holder. No archive, predecessor retry slot or sibling receipts."""
import json
from itertools import permutations
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from panzk.research.public_agent import agent, history, publication, receipt_activity as activity, service


def renew(old, receipt, head, payload, forwarded):
    """Try the current retry slot, forwarded openings, then a single changed sibling.

    For this experiment one fill changes each half of a 16-leaf tree.
    The last reply supplies the upper suffix. A missing lower sibling may
    be anywhere in the original path. Try each location and authenticate
    the complete opening before passing advice to the compiled reader.
    """
    index = receipt["index"]
    leaf = service.answer_leaf(receipt)
    donor = head["last"]
    prefix = None
    for candidate in [donor, *forwarded]:
        if service.renew_from_reply(old["root"], old["count"], receipt,
                                    head["root"], head["count"], candidate) is not None:
            donor = candidate
            break
    else:
        raw = bytes.fromhex(payload)
        agent.require(len(raw) % 32 == 0 and len(raw) <= 128, "invalid fragment bundle")
        upper = activity.upper(head, index, donor)
        path = receipt["proof"]["path"]
        # Once leaf 16 is appended, its proof supplies only the new peak.
        # The old right half then has to come from retained evidence too.
        hashes = [raw[i:i+32] for i in range(0, len(raw), 32)]
        for changed, *right in permutations(hashes, 2 if head["count"] == 17 else 1):
            for level in range(len(path)):
                trial = changed + bytes.fromhex("".join(path[level+1:])) + b"".join(right)
                if history.try_graft(old["root"], old["count"], index, leaf, receipt["proof"],
                                     head["root"], head["count"], trial + upper) is not None:
                    prefix = trial
                    break
            if prefix is not None:
                break
    with TemporaryDirectory() as tmp:
        dest = Path(tmp) / "opening"
        state, _ = activity.execute(activity.TABLE.read_text(), receipt, old, head, donor,
                                    dest, prefix=prefix)
        if state == "waiting":
            return None
        proof = json.loads(dest.read_bytes())
        agent.require(state == "done" and history.verify(head["root"], head["count"],
                                                        index, leaf, proof), "bad readback")
        return dict(receipt, proof=proof)


def reopen(db, pin, old, receipt):
    """The old opening and the expected service pin come from the subscriber."""
    head = service.current(db)
    agent.require(head["pin"] == pin, "unexpected service head")
    archive = publication.replies(db, service.NAME, pin)
    raw = b"".join(archive[k] for k in sorted(archive))
    return renew(old, receipt, head, raw.hex(), [])


if __name__ == "__main__":
    inputs = json.load(sys.stdin)
    print(json.dumps((reopen if "db" in inputs else renew)(**inputs)))
