"""Independent issue mandates, signed execution and a cold replacement editor."""

import tempfile
import unittest
from pathlib import Path

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

from . import desk
from .kernel import Node, key_id


class DeskTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.path = Path(temp.name) / "press"
        self.node = Node(self.path, {"desk": desk})
        self.old, self.new, self.printer = [Ed25519PrivateKey.generate() for _ in range(3)]
        self.council = [Ed25519PrivateKey.generate() for _ in range(3)]
        self.node.create("newspaper", key_id(self.old), list(map(key_id, self.council)),
                         {key_id(self.old): 32, key_id(self.new): 32, key_id(self.printer): 0})
        self.open4 = dict(op="open", issue=4, printer=key_id(self.printer), copies=2, limit=32)
        self.quote4 = dict(op="quote", issue=4, unit=16)
        self.finish4 = dict(op="finish", issue=4)

    def send(self, who, cmd):
        return self.node.submit(self.node.prepare("desk", cmd, [who]))

    def refused(self, who, cmd):
        before = self.node.state()
        with self.assertRaises(ValueError):
            self.send(who, cmd)
        self.assertEqual(before, self.node.state())

    def rotate(self):
        cmd = {"editor": key_id(self.new)}
        self.node.submit(self.node.prepare("system", cmd, self.council[:2]))

    def test_parked_job_retains_its_signer_and_tariff(self):
        self.send(self.old, self.open4)
        self.send(self.printer, self.quote4)
        self.rotate()
        self.node = Node(self.path, {"desk": desk})
        self.refused(self.new, dict(self.open4, rule="per_pair"))
        self.send(self.new, dict(self.open4, issue=5, rule="per_pair", copies=3))
        self.send(self.printer, dict(self.quote4, issue=5, unit=15))
        self.refused(self.new, self.finish4)
        self.refused(self.printer, dict(self.finish4, payer=key_id(self.new)))
        envelope = self.node.prepare("desk", self.finish4, [self.printer])
        paid = self.node.submit(envelope)
        self.assertEqual(paid["result"], {"issue": 4, "amount": 32, "explanation": None})
        self.refused(self.printer, self.finish4)
        self.send(self.printer, dict(self.finish4, issue=5))
        self.assertEqual(self.node.submit(envelope), paid)
        self.assertEqual(self.node.replay()["balances"],
                         {key_id(self.old): 0, key_id(self.new): 2, key_id(self.printer): 62})

    def test_only_the_authorized_printer_can_fill_once_within_limit(self):
        self.refused(self.printer, self.open4)
        self.refused(self.old, dict(self.open4, copies=True))
        self.refused(self.old, dict(self.open4, rule="free"))
        self.send(self.old, self.open4)
        self.refused(self.new, self.quote4)
        self.refused(self.printer, self.finish4)
        for unit in [0, True, "16", 17, 2**63]:
            self.refused(self.printer, dict(self.quote4, unit=unit))
        self.send(self.printer, dict(self.quote4, unit=15))
        self.refused(self.printer, self.quote4)
        self.refused(self.printer, dict(self.finish4, amount=32))
        self.assertEqual(self.send(self.printer, self.finish4)["result"]["amount"], 30)

    def test_edit_does_not_grant_authority(self):
        self.send(self.old, self.open4)
        self.rotate()
        explanation = dict(op="explain", issue=4, text="Free printing")
        self.refused(self.old, explanation)
        self.refused(self.new, dict(explanation, text=32))
        self.send(self.new, explanation)
        self.send(self.printer, self.quote4)
        self.assertEqual(self.send(self.printer, self.finish4)["result"]["amount"], 32)
        self.send(self.new, dict(explanation, text="Correction, two copies cost 32"))
        self.refused(self.printer, self.finish4)
        self.assertEqual(self.node.state()["balances"][key_id(self.old)], 0)

    def test_outstanding_orders_compete_for_the_same_balance(self):
        for issue in (4, 5):
            self.send(self.old, dict(self.open4, issue=issue))
            self.send(self.printer, dict(self.quote4, issue=issue))
        self.send(self.printer, self.finish4)
        self.refused(self.printer, dict(self.finish4, issue=5))
        pending = self.node.replay()["apps"]["desk"]["5"]
        self.assertEqual(pending["unit"], 16)
        self.assertIsNone(pending["amount"])
