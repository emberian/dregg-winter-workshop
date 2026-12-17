"""Broadcast a receipt repair without a subscriber list. Run with python3 -B.

Tree experiment only. Random audiences, assumed answers, independently pinned
heads. No bank verification, persistence, private payloads or payment.
"""
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from panzk.research.public_agent import agent, history, ledger, test_history


class AssumedFacts:
    def answer(self, request):
        return agent.output(request.question, "fill", "fill")


def collect(bundle, count, index, request, answer, proof):
    """Observe one fill. Save branches bordering the original eight leaves.

    Both fills occur at count 16. The high sibling of the original peak
    comes from fill 15. Fill 1 contributes one branch at each lower level.
    No access to any subscriber's receipt, identity or audience registry.
    """
    assert count == 16
    path = [bytes.fromhex(v) for v in proof["path"]]
    for height, digest in enumerate(history._branch(index, request.leaf(answer), path)):
        sibling_start = ((index >> height) ^ 1) << height
        if sibling_start < 8:
            bundle[height] = digest


def renew(old_root, index, leaf, proof, final, bundle, cache=()):
    """One holder's inputs only. No forwarding, log, other receipts or retry."""
    if not history.verify(old_root, 8, index, leaf, proof):
        return None
    advice = dict(bundle)
    # With unchanged leaf 0 and subtree 2–3, the two intermediate hashes
    # can be reconstructed from the new leaf. These inputs cost 64 B.
    if cache and 0 in advice:
        advice[1] = history._node(1, cache[0], advice[0])
        advice[2] = history._node(2, advice[1], cache[1])
    fork = (index ^ 1).bit_length() - 1
    if fork not in advice or 3 not in advice:
        return None
    suffix = [advice[fork], *map(bytes.fromhex, proof["path"][fork+1:]), advice[3]]
    # Leaf 16 is the separate peak, already present in the final checkpoint.
    wire = b"".join(suffix + [final._peaks[1]])
    return history.try_graft(old_root, 8, index, leaf, proof, final.root, 17, wire)


def exercise(requests, order):
    tree = ledger.Ledger()
    facts = AssumedFacts()
    records = []
    for i, req in enumerate(requests[:16]):
        records.append(req.leaf(tree.append(i, req, None if i in (1, 15) else facts)))
        if i == 7:
            old_root = tree.root
            old = records.copy()
            # Optional proactive broadcast from the pending path at count 8.
            cache = tuple(tree._paths[1][:2])
    bundle = {}
    for i in order:
        req, answer, proof = tree.fill(i, facts)
        records[i] = req.leaf(answer)
        collect(bundle, tree.count, i, req, answer, proof)
    records.append(requests[16].leaf(tree.append(16, requests[16], facts)))
    raw = tree.checkpoint()
    final = ledger.Ledger.restore(raw, ledger.Ledger.pin(raw))
    assert final.root == test_history.reference(records)
    assert set(bundle) == {0, 1, 2, 3}

    def stalled(advice, warm=()):
        missing = set()
        for i, leaf in enumerate(old):
            if i == 1:  # A pending reservation has no original answer to renew.
                continue
            got = renew(old_root, i, leaf, history.prove(old, i), final, advice, warm)
            if got is None:
                missing.add(i)
            else:
                assert got == history.prove(records, i)
        return missing

    expected = [{0}, {2, 3}, {4, 5, 6, 7}, {0, 2, 3, 4, 5, 6, 7}]
    for mask in range(16):
        chosen = {h: v for h, v in bundle.items() if mask & (1 << h)}
        assert stalled(chosen) == set().union(*(expected[h] for h in bundle if h not in chosen))
    for h, v in bundle.items():
        damaged = {**bundle, h: bytes([v[0] ^ 1]) + v[1:]}
        assert stalled(damaged) == expected[h]
    small = {h: bundle[h] for h in (0, 3)}
    assert not stalled(small, cache)
    size = lambda values: sum(map(len, values))
    print(f"fills {order}: 7/7 renewed, 16 subsets + 4 bit flips checked, "
          f"cold {size(bundle.values())} B, warm {size(small.values())} B "
          f"+ {size(cache)} B cached, final checkpoint {len(raw)} B")
    return bundle, final.root


if __name__ == "__main__":
    requests = [ledger.Request(0, os.urandom(32)) for _ in range(17)]
    first = exercise(requests, (1, 15))
    second = exercise(requests, (15, 1))
    assert first == second
