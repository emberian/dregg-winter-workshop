"""Predict a fork, then ask the actual press what became durable."""

import tempfile
import unittest
from pathlib import Path

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

from . import delta, desk, interview
from .debugger import compare, observe
from .kernel import Node, key_id


class DebuggerTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.node = Node(Path(temp.name) / "press",
                         {"desk": desk, "delta": delta, "interview": interview})
        self.editor, self.artist = [Ed25519PrivateKey.generate() for _ in range(2)]
        self.e, self.a = map(key_id, (self.editor, self.artist))
        self.council = [key_id(Ed25519PrivateKey.generate()) for _ in range(3)]
        self.node.create("demo", self.e, self.council, {self.e: 4, self.a: 0})

    def play(self, issue, bank, fee):
        return "delta", delta.play(issue, self.a, bank, [1, 2, 3], fee), [self.e, self.a]

    def test_different_music_before_different_cost(self):
        left = [self.play(1, "east", 1), self.play(2, "east", 3)]
        right = [self.play(1, "west", 1), self.play(2, "east", 4)]
        report = compare(self.node, left, right)
        self.assertEqual(report["first_difference"], 1)
        self.assertEqual(report["first_effect_or_authority"], {"at": 2, "reasons": ["transfers"]})
        self.assertEqual(report["left"]["costs"], {self.e: 4})
        self.assertEqual(report["right"]["costs"], {self.e: 1})
        self.assertEqual(report["right"]["stop"]["kind"], "refusal")
        self.assertEqual(self.node.state()["revision"], 0)
        for app, cmd, _ in left:
            self.node.submit(self.node.prepare(app, cmd, [self.editor, self.artist]))
        self.assertEqual(self.node.replay()["balances"], {self.e: 0, self.a: 4})

    def test_stop_before_price_even_if_script_supplies_one(self):
        job = dict(op="open", issue=1, printer=self.a, copies=2, limit=4)
        quote = dict(op="quote", issue=1, unit=2)
        finish = ("desk", dict(op="finish", issue=1), [self.a])
        left = [("desk", job, [self.e]), ("desk", quote, [self.a]), finish]
        right = [left[0], observe("printer unit price"), self.play(1, "east", 2)]
        report = compare(self.node, left, right)
        self.assertIsNone(report["first_difference"])
        self.assertEqual(report["left"]["stop"]["at"], 2)
        self.assertEqual(report["right"]["stop"]["kind"], "observation")
        self.assertEqual(report["left"]["costs"], {})
        for cmd, who in ((job, self.editor), (quote, self.artist)):
            self.node.submit(self.node.prepare("desk", cmd, [who]))
        later = compare(self.node, [finish], [("desk", finish[1], [self.e])])
        self.assertIn("authority", later["reasons"])
        self.assertEqual(later["left"]["costs"], {self.e: 4})
        self.assertEqual(later["right"]["stop"]["kind"], "refusal")
        self.assertEqual(self.node.state()["revision"], 2)

    def test_projected_release_cannot_dispatch(self):
        draft = ("interview", dict(op="draft", issue=1, narrator=self.a,
                                   library=self.council[0], cut="ab" * 32), [self.e])
        release = ("interview", dict(op="release", issue=1), [self.e, self.a])
        withdraw = ("interview", dict(op="withdraw", issue=1), [self.a, self.e])
        report = compare(self.node, [draft, release], [draft, withdraw])
        self.assertEqual(report["first_effect_or_authority"], {"at": 2, "reasons": ["effects"]})
        self.assertEqual(report["left"]["steps"][1]["effect_count"], 1)
        self.assertNotIn("ab" * 32, str(report))
        with self.assertRaises(ValueError):
            self.node.submit(report)
        with self.assertRaises(ValueError):
            interview._committed(self.node, 2)
        self.assertEqual(self.node.replay()["revision"], 0)
