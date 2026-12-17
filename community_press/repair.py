"""One repair file per pair of externally pinned press checkpoints.

The public agent's Ledger supplies the tree, pending path maintenance and
checkpoint codec. Completed leaves use a press-specific encoding. There is
no claim about a bank observation, chain finality or history continuity.
This small publisher keeps an in-memory subtree index. Readers need only
their own opening, trusted pins and one public file.
"""
import os
import tempfile
from hashlib import sha256
from pathlib import Path

from panzk.research.public_agent import history, ledger


MAGIC = b"PRESS01\0"
LIMIT = 65536
MAX_FILE = 8 << 20


class _Issue(ledger.Request):
    """Use the ledger's pending codec so a cold Ledger.restore can verify it."""

    def leaf(self, answer=None):
        if answer is None:
            return super().leaf()
        return b"community-press/issue/v1\0" + self.audience


def _request(digest):
    return _Issue(0, sha256(b"community-press/digest/v1\0" + history._digest(digest)).digest())


def _coordinates(before, after):
    """Ordered sibling intervals needed by ANY already completed position."""
    if not 0 <= before.count <= after.count <= LIMIT:
        raise ValueError("invalid repair horizon")
    changed = set(before.waiting) - set(after.waiting)
    pending = set(before.waiting)
    needed = set()
    for i in range(before.count):
        if i in pending:
            continue
        old_height = history._locate(before.count, i)[1]
        height = history._locate(after.count, i)[1]
        for h in range(height):
            sibling = (i >> h) ^ 1
            if h >= old_height or any(j >> h == sibling for j in changed):
                needed.add((h, sibling))
    return sorted(needed)


class Book:
    def __init__(self):
        self.tree = ledger.Ledger()
        self._nodes = {}
        self._heads = {}
        self._remember()

    def _remember(self):
        raw = self.tree.checkpoint()
        self.pin = ledger.Ledger.pin(raw)
        self._heads[self.pin] = raw

    def _record(self, index, digest, proof):
        path = [bytes.fromhex(v) for v in proof["path"]]
        leaf = _request(digest).leaf(True)
        for h, node in enumerate(history._branch(index, leaf, path)):
            self._nodes[h, index >> h] = node
        self._remember()
        return self.receipt(index, digest)

    @staticmethod
    def answer(request):
        # Ledger's evidence hook. The application caller authorizes inclusion.
        return True

    def issue(self, digest):
        i = self.tree.count
        if i >= LIMIT:
            raise ValueError("epoch capacity")
        _, proof = self.tree.issue(i, _request(digest), self)
        return self._record(i, digest, proof)

    def reserve(self, digest):
        """Commit to a digest now. Its receipt becomes valid only after fill."""
        i = self.tree.count
        if i >= LIMIT:
            raise ValueError("epoch capacity")
        req = _request(digest)
        self.tree.append(i, req)
        self._remember()
        pending = self.tree._paths[i]
        for h, node in enumerate(history._branch(i, req.leaf(), pending)):
            self._nodes[h, i >> h] = node
        return i

    def fill(self, index, digest):
        if self.tree.pending(index) != _request(digest):
            raise ValueError("different reserved issue")
        _, _, proof = self.tree.fill(index, self)
        return self._record(index, digest, proof)

    def receipt(self, index, digest):
        height = history._locate(self.tree.count, index)[1]
        path = [self._nodes[h, (index >> h) ^ 1] for h in range(height)]
        proof = history._proof(self.tree.count, index, path, self.tree._peaks)
        result = dict(index=index, digest=digest, proof=proof,
                      checkpoint=self._heads[self.pin].hex())
        verify(result, self.pin)
        return result

    def packet(self, old_pin):
        """Common maintenance payload, also suitable for archive.pack."""
        if old_pin not in self._heads:
            raise ValueError("unknown checkpoint")
        old = ledger.Ledger.restore(self._heads[old_pin], old_pin)
        raw = self._heads[self.pin]
        repairs = b"".join(self._nodes[k] for k in _coordinates(old, self.tree))
        body = MAGIC + bytes.fromhex(old_pin) + len(raw).to_bytes(2, "big") + raw + repairs
        packet = body + sha256(body).digest()
        if len(packet) > MAX_FILE:
            raise ValueError("invalid archive size")
        return packet

    def publish(self, old_pin, paths):
        """Link complete replicas individually. Retry accepts an exact copy."""
        packet = self.packet(old_pin)
        if not paths:
            raise ValueError("missing archive destination")
        for name in paths:
            path = Path(name)
            with tempfile.NamedTemporaryFile(dir=path.parent) as f:
                f.write(packet)
                f.flush()
                os.fsync(f.fileno())
                try:
                    os.link(f.name, path)
                except FileExistsError:
                    if _read(path) != packet:
                        raise ValueError("archive occupied")
            directory = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
            try:
                os.fsync(directory)
            finally:
                os.close(directory)
        return len(packet)


def _read(path):
    with Path(path).open("rb") as f:
        return f.read(MAX_FILE + 1)


def _open(receipt, pin):
    if type(receipt) is not dict or receipt.keys() != {"index", "digest", "proof", "checkpoint"}:
        raise ValueError("wrong receipt")
    raw = receipt["checkpoint"]
    if type(raw) is not str or len(raw) > 2 * ledger.BOUND:
        raise ValueError("invalid checkpoint")
    tree = ledger.Ledger.restore(bytes.fromhex(raw), pin)
    leaf = _request(receipt["digest"]).leaf(True)
    if not history.verify(tree.root, tree.count, receipt["index"], leaf, receipt["proof"]):
        raise ValueError("unverified issue")
    return tree


def verify(receipt, pin):
    _open(receipt, pin)
    return receipt["digest"]


def _restore(packet, before, receipt, old_pin, new_pin):
    header = MAGIC + history._digest(old_pin)
    body = packet[:-32]
    if (len(packet) > MAX_FILE or not body.startswith(header)
            or sha256(body).digest() != packet[-32:]):
        raise ValueError("wrong or damaged archive")
    pos = len(header) + 2
    size = int.from_bytes(body[pos-2:pos], "big")
    raw = body[pos:pos+size]
    after = ledger.Ledger.restore(raw, new_pin)
    keys = _coordinates(before, after)
    hashes = body[pos+size:]
    if len(hashes) != 32 * len(keys):
        raise ValueError("incomplete repair")
    nodes = {k: hashes[32*j:32*j+32] for j, k in enumerate(keys)}
    i = receipt["index"]
    old = receipt["proof"]["path"]
    path = []
    for h in range(history._locate(after.count, i)[1]):
        key = (h, (i >> h) ^ 1)
        path.append(nodes[key] if key in nodes else bytes.fromhex(old[h]))
    proof = history._proof(after.count, i, path, after._peaks)
    renewed = dict(receipt, checkpoint=raw.hex(), proof=proof)
    verify(renewed, new_pin)
    return renewed


def renew(receipt, old_pin, new_pin, paths):
    before = _open(receipt, old_pin)
    for path in paths:
        try:
            return _restore(_read(path), before, receipt, old_pin, new_pin)
        except (OSError, ValueError):
            continue
    raise ValueError("no archive could renew this receipt")


def renew_packet(receipt, old_pin, new_pin, packet):
    """Use the same checks when the repair arrived in an encrypted slot."""
    if type(packet) is not bytes or len(packet) > MAX_FILE:
        raise ValueError("invalid packet")
    return _restore(packet, _open(receipt, old_pin), receipt, old_pin, new_pin)
