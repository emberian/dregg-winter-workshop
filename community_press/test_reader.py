"""A reader has no issuing database, only an application set and pinned head."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

from . import desk, interview, treasury
from .kernel import Node, canonical, key_id


class ReaderTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.apps = {"treasury": treasury}
        self.node = Node(Path(tmp.name) / "db", self.apps)
        self.owner, self.recipient, *self.council = [Ed25519PrivateKey.generate() for _ in range(5)]
        self.node.create("coop", key_id(self.owner), list(map(key_id, self.council)),
                         {key_id(self.owner): 10})
        self.deposit = self.node.prepare("treasury", {"deposit": key_id(self.owner), "amount": 9},
                                         [self.owner])
        self.node.submit(self.deposit)
        self.invoice = dict(invoice="ink", payee=key_id(self.recipient), amount=8)
        self.pay = self.node.prepare("treasury", self.invoice, self.council[:2])
        self.node.submit(self.pay)

    def test_after_issuer_gone(self):
        packet = self.node.packet()
        end = self.node.state()
        state, receipts = Node.verify_packet(self.apps, packet, end["head"])
        self.assertEqual(state, end)
        self.assertEqual(receipts[1], self.node.receipt(2))
        for apps, pin in ((self.apps, "0"*64), ({"treasury": desk}, end["head"])):
            with self.assertRaises(ValueError):
                Node.verify_packet(apps, packet, pin)
        genesis, actions = json.loads(packet)
        altered = deepcopy(actions)
        altered[1]["action"]["command"]["amount"] = 9
        for bad in (altered, actions[:1], actions[::-1], actions + actions):
            with self.assertRaises(ValueError):
                Node.verify_packet(self.apps, canonical([genesis, bad]), end["head"])

    def test_one_councillor_cannot_pay_again_or_mint(self):
        before = self.node.state()
        for request, keys in ((self.invoice, self.council),
                              (dict(self.invoice, invoice="ink2", amount=1), self.council[:1]),
                              (dict(self.invoice, invoice="ink2"), self.council)):
            with self.assertRaises(ValueError):
                self.node.submit(self.node.prepare("treasury", request, keys))
        self.assertEqual(self.node.replay(), before)
        self.assertEqual(self.node.submit(self.pay), self.node.receipt(2))

    def test_issue_types_do_not_alias(self):
        for issue in ("1", True, 1.0):
            with self.assertRaisesRegex(ValueError, "invalid issue"):
                interview.decide({}, {"issue": issue}, frozenset())

    def test_signature_order_is_irrelevant(self):
        retry = deepcopy(self.pay)
        retry["signatures"] = dict(reversed(list(retry["signatures"].items())))
        self.assertEqual(self.node.submit(retry), self.node.receipt(2))
