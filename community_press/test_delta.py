"""A phrase can be replayed freely. Its parcel and commission move once."""

import io
import tempfile
import unittest
import wave
from copy import deepcopy
from pathlib import Path

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

from . import delta
from .kernel import Node, key_id


class RiverTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.path = Path(temp.name) / "delta"
        self.editor, self.player = [Ed25519PrivateKey.generate() for _ in range(2)]
        self.pair = [self.editor, self.player]
        self.payer, self.musician = map(key_id, self.pair)
        council = [key_id(Ed25519PrivateKey.generate()) for _ in range(3)]
        self.node = Node(self.path, {"delta": delta})
        self.node.create("town", self.payer, council, {self.payer: 5, self.musician: 0})
        self.play = delta.play(1, self.musician, "east", [0, 24, 60, 479], fee=2)

    def refuse(self, cmd, keys):
        before = self.node.state()
        with self.assertRaises(ValueError):
            self.node.submit(self.node.prepare("delta", cmd, keys))
        self.assertEqual(before, self.node.state())

    def test_one_tide_two_conductors(self):
        east = self.node.prepare("delta", self.play, self.pair)
        other = dict(self.play, branch="west")
        west = self.node.prepare("delta", other, self.pair)
        self.node.submit(east)  # acknowledgment lost
        self.node = Node(self.path, {"delta": delta})
        with self.assertRaises(ValueError):
            self.node.submit(west)
        self.refuse(other, self.pair)  # signing again on a new head cannot mint water
        receipt = self.node.receipt(1)
        cmd = delta.land(receipt["result"]["parcel"])
        self.refuse(cmd, [self.editor])
        self.refuse(dict(cmd, branch="west"), [self.player])
        landing = self.node.prepare("delta", cmd, [self.player])
        landed = self.node.submit(landing)
        self.refuse(cmd, [self.player])
        self.assertEqual(receipt, self.node.submit(east))
        self.assertEqual(landed, self.node.submit(landing))
        final = self.node.replay()
        self.assertEqual(final["balances"], {self.payer: 3, self.musician: 2})
        self.assertEqual(final["apps"]["delta"],
                         {"issue": 1, "pending": {}, "ponds": {"east": 7, "west": 0}})
        next_song = self.node.submit(self.node.prepare("delta", dict(self.play, issue=2), self.pair))
        self.assertEqual(delta.replay(next_song)[0], [0, 330, 4])
        self.assertEqual(delta.replay(receipt)[0], [0, 294, 4])

    def test_portable_score(self):
        song = self.node.submit(self.node.prepare("delta", self.play, self.pair))
        self.assertEqual(delta.replay(song),
                         [[0, 294, 4], [24, 370, 3], [60, 494, 4], [479, 294, 3]])
        for field, value in (("branch", "west"), ("taps", [0]), ("score", [])):
            altered = deepcopy(song)
            altered["result"][field] = value
            with self.assertRaises(ValueError):
                delta.replay(altered)
        raw = delta.wav(song)
        self.assertEqual(raw, delta.wav(self.node.receipt(1)))
        with wave.open(io.BytesIO(raw)) as track:
            self.assertEqual(track.getnframes(), 8 * track.getframerate())
            self.assertTrue(any(track.readframes(400)))

    def test_bad_performances_do_not_move_water_or_money(self):
        self.refuse(self.play, [self.player])
        self.refuse(self.play, [self.editor])
        for taps in ([], [3, 2], [5, 5], [480], [-1], [False], list(range(65))):
            self.refuse(dict(self.play, taps=taps), self.pair)
        for changed in (dict(issue=True), dict(issue=2), dict(fee=True), dict(fee=0),
                        dict(fee=6), dict(musician=self.payer), dict(branch="south")):
            self.refuse(dict(self.play, **changed), self.pair)
