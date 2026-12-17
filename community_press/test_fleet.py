import tempfile
import unittest
from pathlib import Path

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

from . import fleet
from .kernel import Node, key_id


class FleetTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "press"
        self.node = Node(self.path, {"fleet": fleet})
        self.editor, self.primary, self.spare = [Ed25519PrivateKey.generate() for _ in range(3)]
        self.council = [Ed25519PrivateKey.generate() for _ in range(3)]
        self.node.create("school", key_id(self.editor), list(map(key_id, self.council)),
                         {key_id(self.editor): 12, key_id(self.primary): 0, key_id(self.spare): 0})
        self.rows = [2, 3, 4, fleet.P - 1]
        self.both = [self.editor, self.spare]
        self.offer = fleet.assign("page", "A", key_id(self.spare), "lab", self.rows, fee=5)

    def send(self, cmd, keys):
        return self.node.submit(self.node.prepare("fleet", cmd, keys))

    def refuse(self, cmd, keys):
        before = self.node.state()
        with self.assertRaises(ValueError):
            self.send(cmd, keys)
        self.assertEqual(before, self.node.state())

    def test_dispatched_once_despite_lost_ack_and_rotation(self):
        self.refuse(self.offer, [self.editor])
        self.refuse(self.offer, [self.spare])
        envelope = self.node.prepare("fleet", self.offer, self.both)
        receipt = self.node.submit(envelope)
        self.node = Node(self.path, {"fleet": fleet})
        self.assertEqual(receipt, self.node.submit(envelope))
        terms = receipt["result"]["assignment"]
        self.assertEqual(terms, receipt["effects"][0]["assignment"])
        self.refuse(fleet.assign("page", "B", key_id(self.spare), "lab", [9]), self.both)
        self.assertEqual(self.node.state()["balances"][key_id(self.editor)], 7)
        self.node.submit(self.node.prepare("system", {"editor": key_id(self.primary)}, self.council[:2]))
        with self.assertRaises(ValueError):
            fleet.finish(terms, [1])
        done = fleet.finish(terms, self.rows)
        self.refuse(done, [self.primary])
        self.refuse(dict(done, answer="0"*64), [self.spare])
        complete = self.node.prepare("fleet", done, [self.spare])
        paid = self.node.submit(complete)
        self.node = Node(self.path, {"fleet": fleet})
        self.assertEqual(paid, self.node.submit(complete))
        self.refuse(done, [self.spare])
        self.refuse(fleet.cancel(terms), self.both)
        self.assertEqual(self.node.replay()["balances"][key_id(self.spare)], 5)

    def test_one_observer_two_keys_and_refund(self):
        self.send(fleet.primary("page", "B", key_id(self.primary), "lab", [7]),
                  [self.editor, self.primary])
        self.refuse(self.offer, self.both)
        same = fleet.assign("page", "B", key_id(self.spare), "lab", [7], fee=3)
        terms = self.send(same, self.both)["result"]["assignment"]
        other = fleet.assign("map", "B", key_id(self.spare), "lab", [7], fee=9)
        active = self.send(other, self.both)["result"]["assignment"]
        self.refuse(fleet.cancel(terms), [self.editor])
        self.send(fleet.cancel(terms), self.both)
        self.refuse(self.offer, self.both)
        # A fresh spare and observer would pass both exposure checks.
        # A refund must still leave the one activation spent.
        fresh = Ed25519PrivateKey.generate()
        self.refuse(fleet.assign("page", "B", key_id(fresh), "library", [7]),
                    [self.editor, fresh])
        self.refuse(fleet.finish(terms, [7]), [self.spare])
        self.refuse(dict(fleet.finish(terms, [7]), job="map"), [self.spare])
        self.send(fleet.finish(active, [7]), [self.spare])
        state = self.node.replay()
        self.assertEqual(state["apps"]["fleet"]["page"]["observers"]["lab"], terms["query"])
        self.assertEqual(state["balances"][key_id(self.editor)], 3)
        self.assertEqual(state["balances"][key_id(self.spare)], 9)

    def test_field_strip_matches_dense_product(self):
        clear = [sum(x * i**k for i, x in enumerate(self.rows, 1))
                 for k in range(1, 9)]
        self.assertEqual(fleet.strip(self.rows),
                         [(a + 9*b + 81*c + 729*d) % fleet.P
                          for a, b, c, d in (clear[::2], clear[1::2])])
        for bad in ([], [True], [-1], [fleet.P]):
            with self.assertRaises(ValueError):
                fleet.strip(bad)
