"""Structural controls for the observer. No money, node or real identity."""
from pathlib import Path
import os
import struct
import shutil
import tempfile
import unittest
from unittest.mock import patch

from compute_service import observer as w


def u32(n):
    return struct.pack("<I", n)


def word(n):
    return bytes([n]) * 32


def vector(rows):
    return u32(len(rows)) + b"".join(rows)


def order(directory, *pins):
    wire = b"".join(pins)
    (directory / "market-head").write_bytes(wire + w.digest(b"DREGGFI/LOCAL-MARKET/HEAD/v1", wire))


def publish(directory, leaves, spent=(), due=0, nf=None, suffix=b""):
    refund = [] if nf is None else [nf + b"\xff"*8]
    memos = [u32(2) + b"{}"] * len(refund)
    data = b"DRGPLD01" + w.CHAIN + word(6) + word(7)
    data += vector(leaves) + vector(spent) + vector([])
    data += vector([w.ASSET + struct.pack("<Q", 250 - due)]) + vector(refund) + vector(memos) + suffix
    pin = w.digest(b"DREGGFI/SOLANA-D12/LEDGER/v1", data)
    (directory / ("market-ledger-" + w._address(pin))).write_bytes(data)
    return pin


class Observer(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.priv, self.pub = root / "key", root / "verifier"
        w.generate(self.priv, self.pub)
        self.ledger, self.state = root / "ledger", root / "state"
        self.ledger.mkdir()
        self.nf = word(8)
        self.leaf = word(3)
        self.leaves = [word(1), word(2), self.leaf, word(4), word(5)]
        self.pin = publish(self.ledger, self.leaves)
        order(self.ledger, self.pin)
        self.job = root / self.leaf.hex()
        self.job.mkdir()
        key = bytes([12])*89
        reservation = bytearray(4199)
        reservation[:11] = b"DRGHLD01\1\0\0"
        reservation[11:43] = w.digest(b"private-suffix-operator/v1", key)
        reservation[43:75] = self.leaf
        reservation[115:123] = b"DRGASK01"
        reservation[251:283] = w.ASSET
        reservation[-84:-52] = key[57:]
        reservation[-20:-8] = struct.pack("<IQ", 3, 2)
        acceptance = bytes([9])*2420
        self.channel = bytes([13])*56 + self.pin + u32(2)
        for name, data in (("channel", self.channel), ("activation.pin", self.pin),
                           ("reservation", reservation), ("acceptance", acceptance),
                           ("credit", self.leaf + b"\0")):
            (self.job / name).write_bytes(data)
        self.grant = b"DRGR1G01\1" + self.channel[56:] + self.nf + key + acceptance + bytes(1696) + reservation
        self.grant_file = self.ledger / ("r1-grant-" + w._address(self.leaf))
        self.grant_file.write_bytes(self.grant)
        self.seal_file = self.ledger / ("r1-final-" + w._address(self.leaf))
        self.voucher = b"DTIK0001" + bytes([11])*64 + u32(3) + word(10)

    def observe(self, query):
        return w.respond(self.ledger, self.state, self.priv, query)

    def pay(self):
        (self.job / "credit").write_bytes(self.leaf + b"\3")
        (self.job / "earned").write_bytes(self.voucher)
        return w.request(self.job, "payout")

    def finalize(self):
        self.seal_file.write_bytes(w.digest(w.FINAL, w.digest(self.grant), self.voucher) + bytes([19])*2420)

    def terminal(self, due=6):
        return publish(self.ledger, self.leaves + [word(x) for x in range(31,35)],
                       spent=[self.nf, word(20), word(21)], due=due, nf=self.nf)

    def test_activation_and_lost_reply(self):
        # Funding authorizes exactly this opening. A voucher by itself does
        # not settle it. A confirmed first spend survives a later append.
        a = w.request(self.job, "activate")
        self.assertEqual(w.funding(a), self.pin.hex())
        ar = self.observe(a)
        self.assertEqual(w.verify(self.pub, a, ar)["height"], 1)
        q = self.pay()
        with self.assertRaises(FileNotFoundError):
            self.observe(q)
        self.finalize()
        with self.assertRaises(ValueError):
            self.observe(a)
        self.assertFalse(w.verify(self.pub, q, self.observe(q), self.job)["spent"])
        paid = self.terminal()
        order(self.ledger, self.pin, paid)
        q2 = self.pay()
        result = w.verify(self.pub.read_bytes(), q2, self.observe(q2), self.job)
        self.assertEqual(result["terminal"], paid.hex())
        for secret in (self.channel[:56], self.voucher, self.grant):
            self.assertNotIn(secret, a + ar + q + self.observe(q))
        order(self.ledger, self.pin)
        with self.assertRaisesRegex(ValueError, "rollback"):
            self.observe(q)

    def test_freshness_and_key_binding(self):
        q = w.request(self.job, "activate")
        r = self.observe(q)
        q2 = w.request(self.job, "activate")
        self.assertNotEqual(q, q2)
        with self.assertRaises(ValueError):
            w.verify(self.pub, q2, r)
        with patch.object(w.time, "time", return_value=w.time.time() + 60):
            with self.assertRaises(ValueError):
                w.verify(self.pub, q, r)
        other = self.pub.parent / "other"
        w.generate(self.pub.parent / "another-key", other)
        with self.assertRaises(ValueError):
            w.verify(other, q, r)
        for fragment in (r[:-1], r+b"!", bytes([r[0]^1])+r[1:]):
            with self.assertRaises(ValueError):
                w.verify(self.pub, q, fragment)
        for fragment in (q[:-1], q+b"!"):
            with self.assertRaises(ValueError):
                w.funding(fragment)

    def test_orphan_fork_and_invalid_extension(self):
        q = w.request(self.job, "activate")
        other = publish(self.ledger, [word(38)])
        order(self.ledger, other)
        with self.assertRaisesRegex(ValueError, "not ordered"):
            self.observe(q)
        order(self.ledger, self.pin)
        self.observe(q)
        for branch in ((other, self.pin), (self.pin, self.pin),
                       (self.pin, publish(self.ledger, self.leaves[1:]+[word(72),word(73)])),
                       (self.pin, publish(self.ledger, self.leaves+[word(72)], suffix=b"!"))):
            order(self.ledger, *branch)
            with self.assertRaises(ValueError):
                self.observe(q)
        order(self.ledger, self.pin, publish(self.ledger, self.leaves+[word(72)]))
        self.assertEqual(w.verify(self.pub, q, self.observe(q))["height"], 2)

    def test_seal_cannot_authorize_a_lower_voucher(self):
        self.finalize()
        self.pay()
        (self.job/"earned").write_bytes(self.voucher[:72] + u32(2) + word(29))
        (self.job/"credit").write_bytes(self.leaf+b"\2")
        q = w.request(self.job, "payout")
        with self.assertRaisesRegex(ValueError, "different|match"):
            w.verify(self.pub, q, self.observe(q), self.job)
        (self.job/"credit").write_bytes(self.leaf+b"\0")
        self.seal_file.unlink()
        with self.assertRaisesRegex(ValueError, "decision changed"):
            self.observe(w.request(self.job,"activate"))

    def test_lost_anchor_cannot_reinitialize_seen_market(self):
        q = w.request(self.job, "activate")
        self.observe(q)
        (self.state/"anchor").unlink()
        with self.assertRaisesRegex(ValueError, "lost observer checkpoint"):
            self.observe(q)

    def test_changed_grant_and_spend_effect(self):
        q = w.request(self.job, "activate")
        self.observe(q)
        original = bytes(self.grant)
        for pos in (42, 45, 80, 184, 4528):
            damaged = bytearray(original)
            damaged[pos] ^= 1
            self.grant_file.write_bytes(damaged)
            with self.assertRaises(ValueError):
                self.observe(q)
        self.grant_file.write_bytes(original)
        self.finalize()
        order(self.ledger, self.pin, self.terminal(due=2))
        with self.assertRaisesRegex(ValueError, "wrong first spend"):
            self.observe(self.pay())


@unittest.skipUnless(os.environ.get("DREGG_OBSERVER_FIXTURE"), "requires a completed compact order")
class RealOrder(unittest.TestCase):
    def test_each_prefix_of_actual_history(self):
        # Only the test copies are mutated. Never export a raw ledger,
        # voucher or private key from the owning machine.
        src = Path(os.environ["DREGG_OBSERVER_FIXTURE"])
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            priv, pub = base / "priv", base / "pub"
            w.generate(priv, pub)
            ledger = shutil.copytree(src / "order/market", base / "market")
            head = w._read(ledger / "market-head", 160)
            pins = [head[i:i+32] for i in range(0, 128, 32)]
            self.assertEqual(head[-32:], w.digest(b"DREGGFI/LOCAL-MARKET/HEAD/v1", head[:-32]))
            positions = []
            for worker in ("43", "45"):
                (original,) = (f.parent for f in (src / worker).glob("*/earned"))
                job = base / original.name
                job.mkdir()
                for name in ("reservation", "acceptance", "activation.pin", "channel", "earned"):
                    shutil.copyfile(original / name, job / name)
                state = base / worker
                leaf = bytes.fromhex(job.name)
                (job / "credit").write_bytes(leaf + b"\0")
                issued = pins.index((job / "activation.pin").read_bytes()) + 1
                seal = ledger / ("r1-final-" + w._address(leaf))
                saved = seal.read_bytes()
                seal.unlink()
                order(ledger, *pins[:issued])
                def inspect(phase):
                    query = w.request(job, phase)
                    receipt = w.respond(ledger, state, priv, query)
                    return w.verify(pub, query, receipt, job)
                self.assertEqual(inspect("activate")["height"], issued)
                shutil.copyfile(original / "credit", job / "credit")
                with self.assertRaises(FileNotFoundError):
                    inspect("payout")
                seal.write_bytes(saved)
                last = None
                for n in range(issued, 5):
                    order(ledger, *pins[:n])
                    view = inspect("payout")
                    if view["spent"] and last is None:
                        positions.append(n)
                        last = pins[n-1].hex()
                    self.assertEqual(view["terminal"], last)
                order(ledger, *pins[:issued])
                with self.assertRaisesRegex(ValueError, "rollback"):
                    inspect("payout")
            self.assertEqual(sorted(positions), [3, 4])


if __name__ == "__main__":
    unittest.main()
