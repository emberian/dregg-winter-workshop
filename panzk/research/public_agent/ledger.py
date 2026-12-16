"""Bounded public obligations over the agent's historical observations.

The ordered request stream assigns unique positions. A completed leaf is
permanent. Its optional waiting predecessor can change exactly once. This
is a different protocol from the ordinary append-only observer history.
"""

from __future__ import annotations

import hashlib
import struct
from dataclasses import dataclass

if __package__:
    from . import agent, history, query
else:
    import agent
    import history
    import query

require = agent.require
# Scope includes the query vocabulary, voter, anchors and release schedule.
CAPACITY = 4
SCOPE = hashlib.sha256(agent.encode(["PanZK/public-demand/v2", agent.SCOPE, CAPACITY])).digest()
MAX = (1 << 64) - 1
HEAD = struct.Struct(">32sQB")
WAIT = struct.Struct(">QB32s")
# At most 64 peaks; each pending leaf belongs to a peak of height <=63.
BOUND = HEAD.size + 64 * 32 + CAPACITY * (WAIT.size + 63 * 32)


@dataclass(frozen=True)
class Request:
    question: int
    audience: bytes

    def __post_init__(self):
        require(
            type(self.question) is int and 0 <= self.question < len(agent.REQUESTS),
            "unknown observation",
        )
        require(type(self.audience) is bytes and len(self.audience) == 32, "expected audience digest")

    def leaf(self, answer=None):
        # Index is in history._leaf. Audience binds this reply to a public
        # request and has no payment or signer authority.
        payload = SCOPE + bytes([self.question]) + self.audience
        if answer is None:
            return payload + b"\0"
        agent.validate_answer(self.question, answer)
        return payload + b"\1" + hashlib.sha256(agent.encode(answer)).digest()


class Evidence:
    """Process-local memo of facts checked under the fixed public policy."""

    def __init__(self, reader, ids, policy):
        require(
            type(ids) in (list, tuple) and 0 < len(ids) <= len(agent.REQUESTS), "resolver work budget"
        )
        answers, self.cost = query.resolve(list(dict.fromkeys(ids)), reader, policy)
        self._facts = {row["id"]: agent.encode(row) for row in answers}

    def answer(self, request):
        import json

        require(request.question in self._facts, "missing certified observation")
        return json.loads(self._facts[request.question])


def _branch(index, leaf, path):
    return list(history._branch(index, leaf, path))


def _owners(count, indices):
    """At each height, choose one representative per occupied subtree.

    An external sibling is needed only if it contains no pending request.
    Addresses and order are determined by count and the sorted indices.
    """
    heights = {i: history._locate(count, i)[1] for i in indices}
    for h in range(max(heights.values(), default=0)):
        occupied = {}
        for i in indices:
            if heights[i] > h:
                occupied.setdefault(i >> h, i)
        yield h, occupied


class Ledger:
    """Hold only current peaks plus the request and path for each open leaf.

    Trust flows from initial() or an independently accepted checkpoint pin.
    Serialise and publish the complete transition before emitting a reply.
    """

    def __init__(self):
        self.count = 0
        self._peaks = []
        self._requests = {}
        self._paths = {}

    @property
    def waiting(self):
        return tuple(sorted(self._requests))

    def pending(self, index):
        require(type(index) is int and index in self._requests, "request is not pending")
        return self._requests[index]

    @property
    def root(self):
        return history._bag(self.count, self._peaks).hex()

    def checkpoint(self):
        chunks = [HEAD.pack(SCOPE, self.count, len(self._requests)), *self._peaks]
        for i in self.waiting:
            req = self._requests[i]
            chunks.append(WAIT.pack(i, req.question, req.audience))
        for h, occupied in _owners(self.count, self.waiting):
            for node, i in occupied.items():
                if node ^ 1 not in occupied:
                    chunks.append(self._paths[i][h])
        raw = b"".join(chunks)
        require(len(raw) <= BOUND, "checkpoint exceeds capacity")
        return raw

    @staticmethod
    def pin(raw):
        return hashlib.sha256(b"PanZK/demand-state/v2\0" + raw).hexdigest()

    @classmethod
    def restore(cls, raw, pin):
        require(type(raw) is bytes and HEAD.size <= len(raw) <= BOUND, "invalid checkpoint length")
        require(cls.pin(raw) == pin, "wrong checkpoint pin")
        scope, count, active = HEAD.unpack_from(raw)
        require(scope == SCOPE and active <= CAPACITY, "wrong checkpoint scope or capacity")
        ledger = cls()
        ledger.count = count
        cursor = HEAD.size

        def take(n):
            nonlocal cursor
            end = cursor + n
            require(end <= len(raw), "truncated checkpoint")
            out = raw[cursor:end]
            cursor = end
            return out

        ledger._peaks = [take(32) for _ in range(count.bit_count())]
        require(len(set(ledger._peaks)) == len(ledger._peaks), "duplicate peaks")
        prior = -1
        for _ in range(active):
            i, q, who = WAIT.unpack(take(WAIT.size))
            require(prior < i < count, "invalid waiting order")
            prior = i
            ledger._requests[i] = Request(q, who)
            ledger._paths[i] = []
        # Rebuild every occupied subtree bottom-up. Two pending siblings
        # supply one another's hashes. The wire never chooses a direction.
        hashes = {i: history._leaf(i, req.leaf()) for i, req in ledger._requests.items()}
        for h, occupied in _owners(count, ledger.waiting):
            siblings = {}
            for node in occupied:
                siblings[node] = hashes[node ^ 1] if node ^ 1 in occupied else take(32)
            for i, path in ledger._paths.items():
                if i >> h in occupied and len(path) == h:
                    path.append(siblings[i >> h])
            parents = {}
            for node in occupied:
                a, b = hashes[node], siblings[node]
                left, right = (b, a) if node & 1 else (a, b)
                parents[node >> 1] = history._node(h + 1, left, right)
            hashes = parents
        for i, req in ledger._requests.items():
            rank, height = history._locate(count, i)
            path = ledger._paths[i]
            require(
                len(path) == height and _branch(i, req.leaf(), path)[-1] == ledger._peaks[rank],
                "wrong pending witness",
            )
        require(cursor == len(raw), "trailing checkpoint material")
        return ledger

    def bridge(self, old_count, index):
        """Supply just the membership extension above an old complete peak.

        An open position in the same old peak knows the shared path above it.
        Without one, an archive may be needed to supply those siblings.
        """
        require(old_count <= self.count, "future receipt")
        old_rank, old_height = history._locate(old_count, index)
        new_rank, new_height = history._locate(self.count, index)
        if old_height == new_height:
            suffix = []
        else:
            neighbor = next(
                (
                    i
                    for i in self.waiting
                    if i < old_count and history._locate(old_count, i)[0] == old_rank
                ),
                None,
            )
            require(neighbor is not None, "missing bridge: supply archived siblings")
            suffix = self._paths[neighbor][old_height:new_height]
        return b"".join(suffix + [v for i, v in enumerate(self._peaks) if i != new_rank])

    def append(self, expected, request, evidence=None):
        require(
            type(expected) is int and expected == self.count < MAX, "wrong next ordinal or exhausted"
        )
        if evidence is None:
            require(len(self._requests) < CAPACITY, "pending capacity exhausted")
            answer = None
        else:
            answer = evidence.answer(request)
        leaf = request.leaf(answer)
        if answer is None:
            self._requests[expected] = request
            self._paths[expected] = []
        self.count = history._push(self.count, self._peaks, leaf, tracked=self._paths)
        return answer

    def issue(self, expected, request, evidence):
        """Issue an answer with its inclusion witness at this revision."""
        require(evidence is not None, "missing evidence")
        prior = {"count": self.count, "peaks": [p.hex() for p in self._peaks]}
        answer = self.append(expected, request, evidence)
        proof = history.new_witness(prior, request.leaf(answer))
        return answer, proof

    def fill(self, index, evidence):
        """Return the response and a public witness for updating older receipts."""
        request = self.pending(index)
        answer = evidence.answer(request)
        rank, height = history._locate(self.count, index)
        path = self._paths[index]
        require(len(path) == height, "invalid pending height")
        require(_branch(index, request.leaf(), path)[-1] == self._peaks[rank], "wrong pending witness")
        new = _branch(index, request.leaf(answer), path)
        proof = history._proof(self.count, index, path, self._peaks)
        # Within one peak, exactly one sibling on any other path changes.
        # The highest differing bit gives the height of that sibling.
        for j, siblings in self._paths.items():
            if j != index and history._locate(self.count, j)[0] == rank:
                h = (index ^ j).bit_length() - 1
                siblings[h] = new[h]
        self._peaks[rank] = new[-1]
        del self._paths[index], self._requests[index]
        return request, answer, proof


def renew(old_root, new_root, count, changed, request, answer, change_proof, index, leaf, proof):
    """A reader with its own opening can follow a late resolution without the log.

    The two roots are independently authenticated by the reader. A patch
    demonstrates the change in position, never the authority for the answer.
    """
    require(index != changed, "changed leaf needs a new answer")
    peaks, path = history._open(old_root, count, index, leaf, proof)
    other, siblings = history._open(old_root, count, changed, request.leaf(), change_proof)
    require(peaks == other, "inconsistent base")
    rank = history._locate(count, changed)[0]
    new = _branch(changed, request.leaf(answer), siblings)
    if history._locate(count, index)[0] == rank:
        h = (index ^ changed).bit_length() - 1
        path[h] = new[h]
    peaks[rank] = new[-1]
    candidate = history._proof(count, index, path, peaks)
    require(history.verify(new_root, count, index, leaf, candidate), "different successor")
    return candidate


def extend_receipt(old_root, new_root, old_count, count, index, leaf, proof, wire):
    """Check a taller opening. The receipt's original peak must still be intact."""
    require(old_count <= count, "count rollback")
    _, path = history._open(old_root, old_count, index, leaf, proof)
    _, height = history._locate(count, index)
    suffix = height - len(path)
    require(
        type(wire) is bytes and len(wire) == 32 * (suffix + count.bit_count() - 1),
        "wrong bridge length",
    )
    hashes = [wire[i : i + 32].hex() for i in range(0, len(wire), 32)]
    new = {"path": proof["path"] + hashes[:suffix], "peaks": hashes[suffix:]}
    require(history.verify(new_root, count, index, leaf, new), "invalid bridge or changed old peak")
    return new


def project_updates(count, subscriber, updates):
    """Send only the sibling hashes a specific existing receipt needs.

    Updates are in execution order, each is (ordinal, request, answer,
    change_proof). The producer does not need the subscriber's opening.
    Fixed-count only. This is untrusted advice checked by apply_updates.
    """
    target, height = history._locate(count, subscriber)
    replacements = {}
    for changed, req, answer, proof in updates:
        require(subscriber != changed, "changed request")
        rank, h = history._locate(count, changed)
        path = history._digests(proof["path"], h)
        branch = _branch(changed, req.leaf(answer), path)
        if rank == target:
            level = (changed ^ subscriber).bit_length() - 1
            replacements[level] = branch[level]
        else:
            # Peak list excludes the subscriber's own peak.
            replacements[height + rank - int(rank > target)] = branch[-1]
    return b"".join(bytes([pos]) + value for pos, value in sorted(replacements.items()))


def apply_updates(old_root, new_root, count, index, leaf, proof, wire):
    """Check the unchanged reply against independently accepted old and new heads."""
    require(
        type(wire) is bytes and len(wire) % 33 == 0 and len(wire) <= 126 * 33, "invalid update size"
    )
    history._open(old_root, count, index, leaf, proof)
    values = proof["path"] + proof["peaks"]
    last = -1
    for start in range(0, len(wire), 33):
        pos = wire[start]
        require(last < pos < len(values), "invalid update position")
        new = wire[start + 1 : start + 33].hex()
        require(new != values[pos], "redundant update")
        values[pos] = new
        last = pos
    height = len(proof["path"])
    renewed = {"path": values[:height], "peaks": values[height:]}
    require(history.verify(new_root, count, index, leaf, renewed), "unverified renewal")
    return renewed
