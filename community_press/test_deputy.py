"""Separate offline predictions, live authority and actual value transfer."""

import json
import shutil
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

from . import deputy
from .kernel import Node, key_id


class DeputyTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "news"
        self.apps = {"deputy": deputy}
        self.editor, self.holder, self.writer, self.next = [
            Ed25519PrivateKey.generate() for _ in range(4)
        ]
        self.council = [Ed25519PrivateKey.generate() for _ in range(3)]
        self.node = Node(self.path, self.apps)
        self.node.create("press", key_id(self.editor), list(map(key_id, self.council)),
                         {key_id(self.editor): 5, key_id(self.writer): 0,
                          key_id(self.next): 1})
        self.terms = dict(op="grant", slot="lead", holder=key_id(self.holder),
                          payee=key_id(self.writer), amount=4, until=20)

    def act(self, command, signer):
        return self.node.submit(self.node.prepare("deputy", command, [signer]))

    def grant(self, **changes):
        command = dict(self.terms, **changes)
        grant = self.act(command, self.editor)["result"]["grant"]
        return dict(op="finish", slot=command["slot"], grant=grant)

    def test_same_backup_different_authority(self):
        old = self.grant()
        backup = deputy.snapshot(self.node.state(), "lead")
        self.assertNotIn(key_id(self.writer), json.dumps(backup))
        self.assertNotIn("amount", backup)
        self.assertNotIn("balances", backup)
        offline = [key_id(self.editor)]

        def forecast():
            with patch("socket.socket", side_effect=AssertionError), \
                 patch("builtins.open", side_effect=AssertionError), \
                 patch.object(Node, "state", side_effect=AssertionError):
                return deputy.rehearse(json.loads(json.dumps(backup)), absent=offline)

        first = forecast()
        self.assertEqual(first["forecast"], "possible")
        self.assertEqual(deputy.rehearse(backup, [key_id(self.holder)])["forecast"], "blocked")
        # Two isolated local histories diverge after the last owner snapshot.
        copy = self.path.with_name("unrevoked")
        if self.path.is_dir():
            shutil.copytree(self.path, copy)
        else:
            shutil.copyfile(self.path, copy)
        unrevoked = Node(copy, self.apps)
        self.assertEqual(deputy.snapshot(unrevoked.state(), "lead"), backup)
        unrevoked.submit(unrevoked.prepare("deputy", old, [self.holder]))
        self.assertEqual(unrevoked.replay()["balances"][key_id(self.writer)], 4)
        self.act(dict(old, op="revoke"), self.editor)
        self.assertEqual(deputy.snapshot(self.node.state(), "lead")["status"], "revoked")
        new = self.grant()
        self.assertNotEqual(old["grant"], new["grant"])
        self.assertEqual(forecast(), first)
        self.assertEqual(deputy.rehearse(backup, known_revision=3)["forecast"], "unknown")
        # Even re-signing at the live head cannot revive the previous mandate.
        with self.assertRaises(ValueError):
            self.act(old, self.holder)
        self.act(new, self.holder)
        self.assertEqual(self.node.replay()["balances"][key_id(self.writer)], 4)

    def test_offline_editor_and_lost_receipt(self):
        pay = self.grant(until=2)
        with self.assertRaises(ValueError):
            self.act(pay, self.writer)
        for extension in ({"amount": 5}, {"payee": key_id(self.holder)}):
            with self.assertRaises(ValueError):
                self.act(dict(pay, **extension), self.holder)
        del self.editor
        fresh = Node(self.path, self.apps)
        signed = fresh.prepare("deputy", pay, [self.holder])
        receipt = fresh.submit(signed)
        self.assertEqual(self.node.submit(signed), receipt)
        self.assertEqual(self.node.replay()["balances"][key_id(self.writer)], 4)
        with self.assertRaises(ValueError):
            self.act(pay, self.holder)

    def test_succession_cannot_charge_previous_editor(self):
        pay = self.grant()
        self.node.submit(self.node.prepare("system", {"editor": key_id(self.next)},
                                           self.council[:2]))
        self.assertEqual(deputy.snapshot(self.node.state(), "lead")["status"], "superseded")
        with self.assertRaises(ValueError):
            self.act(pay, self.holder)
        self.assertEqual(self.node.replay()["balances"][key_id(self.editor)], 5)

    def test_two_grants_compete_for_five_units(self):
        first = self.grant()
        second = self.grant(slot="art")
        self.act(first, self.holder)
        with self.assertRaises(ValueError):
            self.grant()
        backup = deputy.snapshot(self.node.state(), "art")
        self.assertEqual(deputy.rehearse(backup)["forecast"], "blocked")
        with self.assertRaises(ValueError):
            self.act(second, self.holder)
        self.assertEqual(deputy.snapshot(self.node.replay(), "art")["status"], "open")

    def test_expiry_and_invalid_grants(self):
        for bad in ({"until": 1}, {"amount": True}, {"amount": -1}, {"holder": "x"}):
            with self.assertRaises(ValueError):
                self.grant(**bad)
        with self.assertRaises(ValueError):
            self.act(self.terms, self.writer)
        pay = self.grant(until=2)
        self.grant(slot="art")
        self.assertEqual(deputy.snapshot(self.node.state(), "lead")["status"], "expired")
        with self.assertRaises(ValueError):
            self.act(pay, self.holder)
