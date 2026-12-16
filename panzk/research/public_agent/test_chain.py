"""Offline controls. Set PUBLIC_AGENT_CERT or build consensus/agave/frozen-cert."""

from copy import deepcopy
import gzip
import json
import os
from pathlib import Path
import tempfile
import unittest

if __package__:
    from . import chain
else:
    import chain


class ClockTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.packets = chain.packets()
        cls.cert = Path(os.getenv("PUBLIC_AGENT_CERT", str(chain.CERT)))
        if not cls.cert.is_file():
            raise unittest.SkipTest("build frozen-cert or set PUBLIC_AGENT_CERT")

    def test_replacement_after_ten_updates(self):
        state = chain.initial()
        results = {}
        for packet in self.packets[:10]:
            state, signal = chain.advance(state, packet, self.cert)
            results[signal["slot"]] = signal
        self.assertEqual(state["slot"], 12)
        # Replacement needs just the checkpoint and one new packet.
        saved = json.dumps(state, sort_keys=True, separators=(",", ":")).encode()
        self.assertEqual(len(saved), 86)
        tip, final = chain.advance(json.loads(saved), self.packets[10], self.cert)
        self.assertEqual(set(tip), {"slot", "block"})
        self.assertEqual(final["slot"], 13)
        self.assertEqual(final["time_ns"], 1797380937202617963)
        self.assertEqual(final["bank"], "b56f55e6ddcb8205b5e31fba8fac62117fbf8a993eb7ab64350e72fb283239fa")
        # Slot 9 is also the externally enrolled Lean reader prior. The two
        # order observations are checked against Agave's code-opening run.
        prior = (chain.ROOT / "consensus/research/lean-client/capture/prior.bin").read_bytes()
        self.assertEqual(results[9]["block"], prior[10:42].hex())
        self.assertEqual(results[9]["tick"], prior[42:74].hex())
        with gzip.open(chain.ROOT / "consensus/agave/code-opening.json.gz") as file:
            capture = json.load(file)
        for slot, name in [(10, "credit"), (12, "expire")]:
            signal, expected = results[slot], capture[name]
            self.assertEqual((signal["block"], signal["bank"], signal["tick"]),
                             (expected["block"], expected["bank"], expected["last"]))
            self.assertNotIn("outcome", signal)

    def test_refuse_replay_jump_and_false_parent(self):
        first, second = self.packets[:2]
        genesis = chain.initial()
        prior, _ = chain.advance(genesis, first, self.cert)
        self.assertEqual(genesis, chain.initial())
        for state, packet in [(prior, first), (genesis, second), (prior, self.packets[2]),
                              (dict(prior, block=genesis["block"]), second)]:
            with self.assertRaises(ValueError):
                chain.advance(state, packet, self.cert)
        # A sender's predecessor agreeing with the supplied checkpoint is
        # insufficient if that parent was not in the signed target.
        lie = deepcopy(second)
        lie["footer"]["parent"][1] = "00"*32
        with self.assertRaisesRegex(ValueError, "block ID"):
            chain.advance(dict(prior, block="00"*32), lie, self.cert)

    def test_refuse_signature_bitmap_and_footer_substitutions(self):
        first, second = self.packets[:2]
        with self.assertRaisesRegex(ValueError, "certificate"):
            chain.advance(chain.initial(), dict(first, signature=second["signature"]), self.cert)
        with self.assertRaisesRegex(ValueError, "certificate"):
            chain.advance(chain.initial(), dict(first, bitmap="00"*4), self.cert)
        bad = deepcopy(first)
        raw = bytearray.fromhex(bad["footer"]["shreds"][1][1])
        raw[46] ^= 1
        bad["footer"]["shreds"][1][1] = raw.hex()
        with self.assertRaises(ValueError):
            chain.advance(chain.initial(), bad, self.cert)
        with self.assertRaises(ValueError):
            chain.advance(chain.initial(), dict(first, signal={"time_ns": 123}), self.cert)

    def test_fixture_limits(self):
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp)/"bad.gz"
            for raw in (b" "*65537, b"[]", json.dumps(self.packets[:-1]).encode()):
                file.write_bytes(gzip.compress(raw))
                with self.assertRaises(ValueError):
                    chain.packets(file)


if __name__ == "__main__":
    unittest.main()
