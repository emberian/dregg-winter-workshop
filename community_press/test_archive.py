"""Run from the workshop root with python3 -B -m unittest community_press.test_archive."""
import hashlib
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

from . import archive
from .kernel import Node, key_id


class ArchiveTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.providers = sorted(key_id(Ed25519PrivateKey.generate()) for _ in range(2))
        self.stores = {p: self.root / p for p in self.providers}
        self.editor = Ed25519PrivateKey.generate()
        self.eid = key_id(self.editor)
        self.key = b"r" * 32
        self.council = [key_id(Ed25519PrivateKey.generate()) for _ in range(3)]

    def node(self, units):
        node = Node(self.root / "node", {"archive": archive})
        node.create("weekly", self.eid, self.council, {self.eid: units, **dict.fromkeys(self.providers, 0)})
        return node

    def pack(self, votes):
        return archive.pack("weekly", len(votes) + 1, self.providers, votes, self.key,
                            b"private issue\0", b"maintenance")

    def test_joint_invoices_and_fetches(self):
        views = set()
        labelled = set()
        for votes in product((True, False), repeat=3):
            state = {"name": "weekly", "apps": {}, "editor": self.eid}
            trace, labels = [], []
            for i in range(4):
                command, blocks = self.pack(list(votes[:i]))
                result, effects, debits = archive.decide(state, command, {self.eid})
                receipt = {"app": "archive", "result": result, "effects": effects}
                trace.extend(tuple(d) for d in debits)
                archive.deliver(self.stores, receipt, blocks, trace=trace)
                self.assertEqual(archive.read_pair(self.stores, receipt, self.key, trace=trace),
                                 (b"private issue\0", b"maintenance" if i else None))
                # Negative control. A leaked role label suffices to reconstruct all votes.
                for who, block in blocks.items():
                    frame = archive._cipher(self.key).decrypt(
                        block[:12], block[12:], archive._aad(command, who))
                    if frame[0] == 0:
                        labels.append(who)
            self.assertEqual(len(trace), 7 * 3)
            self.assertEqual(tuple(a != b for a, b in zip(labels, labels[1:])), votes)
            views.add(tuple(trace))
            labelled.add(tuple(labels))
        self.assertEqual((len(views), len(labelled)), (1, 8))

    def test_receipt_retry_and_partial_delivery(self):
        node = self.node(3)
        a, b = self.providers
        for votes in ([], [True]):
            command, blocks = self.pack(votes)
            archive.stage(self.root / "outbox", command, blocks)
            action = node.prepare("archive", command, [self.editor])
            receipt = node.submit(action)
            self.assertEqual(node.submit(action), receipt)
        # Stop dispatch after only the first store has recorded its block.
        first = self.stores[a] / command["hashes"][0]
        archive._store(first, blocks[a])
        trace = []
        with self.assertRaises(ValueError):
            archive.read(self.stores, receipt, self.key, trace=trace)
        self.assertEqual(len(trace), 2)
        archive.resume(self.stores, node.receipt(2), self.root / "outbox")
        archive.deliver(self.stores, receipt, blocks)
        self.assertEqual(archive.read(self.stores, node.receipt(2), self.key), b"private issue\0")
        self.assertEqual(node.replay()["balances"], {self.eid: 0, a: 2, b: 1})
        with self.assertRaises(ValueError):
            archive.read(self.stores, receipt, b"w" * 32)
        with self.assertRaises(ValueError):
            archive.deliver(self.stores, receipt, {a: blocks[b], b: blocks[a]})
        first.write_bytes(b"corrupt")
        with self.assertRaises(ValueError):
            archive.read(self.stores, receipt, self.key)

    def test_refusals(self):
        state = {"name": "weekly", "apps": {}, "editor": self.eid}
        one, _ = self.pack([])
        two, _ = self.pack([False])
        with self.assertRaises(ValueError):
            archive.decide(state, one, set())
        with self.assertRaises(ValueError):
            archive.decide(state, two, {self.eid})
        archive.decide(state, one, {self.eid})
        for invalid in (one, dict(two, votes=[]), dict(two, issue=True),
                        dict(two, hashes=two["hashes"][:1]), dict(two, name="another")):
            with self.assertRaises(ValueError):
                archive.decide(state, invalid, {self.eid})
        # Reusing authentic blocks at a different issue fails associated-data validation.
        _, blocks = self.pack([True, True])
        two["hashes"] = [hashlib.sha256(b).hexdigest() for b in blocks.values()]
        result, effects, _ = archive.decide(state, two, {self.eid})
        receipt = {"app": "archive", "result": result, "effects": effects}
        archive.deliver(self.stores, receipt, blocks)
        with self.assertRaises(ValueError):
            archive.read(self.stores, receipt, self.key)
