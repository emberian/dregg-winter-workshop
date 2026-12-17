"""Structural controls for the observer. No money, node or real identity."""
from pathlib import Path
import os
import struct
import subprocess
import sys
import shutil
import tempfile
import unittest
from unittest.mock import patch

from . import observer as w


def u32(n):
    return struct.pack("<I", n)


def word(n):
    return bytes([n]) * 32


def vector(rows):
    return u32(len(rows)) + b"".join(rows)


def order(directory, *pins):
    wire = b"".join(pins)
    (directory / "market-head").write_bytes(wire + w.digest(b"DREGGFI/LOCAL-MARKET/HEAD/v1", wire))


def frame(slot=None):
    bucket = b"DRGDISC2"+bytes(1602)+u32(512)+bytes(512)
    return bucket if slot is None else b"DRGJSM03\0"+bytes([slot])+bucket


def publish(directory, leaves, spent=(), due=0, nf=None, suffix=b"",
            *, tickets=None, refund_pos=b"\xff"*8, delivery=None, other_assets=()):
    refund = [] if nf is None else [nf + refund_pos]
    if delivery is None:
        delivery = [] if nf is None else [frame()]
    memos = [u32(len(raw))+raw for raw in delivery]
    data = (b"DRGPLD01" if tickets is None else b"DRGPLD02") + w.CHAIN + word(6) + word(7)
    data += vector(leaves) + vector(spent) + vector([])
    data += vector([w.ASSET + struct.pack("<Q", 250 - due), *other_assets]) + vector(refund) + vector(memos)
    if tickets is not None:
        data += vector(tickets)
    data += suffix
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

    def retained(self, *, partial=False, **changes):
        args = dict(leaves=self.leaves+[word(31)], spent=[self.nf], nf=self.nf,
                    tickets=[self.nf+word(99)])
        if partial:
            args.update(leaves=self.leaves+[word(31),word(32)], refund_pos=u32(6)+u32(1),
                        delivery=[frame(0),frame(1)])
        args.update(changes)
        return publish(self.ledger, **args)

    def test_retained_cold_recovery_after_exit(self):
        self.pay()
        self.finalize()
        q = w.request(self.job, "retain")
        self.assertFalse(w.verify(self.pub,q,self.observe(q),self.job)["spent"])
        retained = self.retained()
        order(self.ledger,self.pin,retained)
        # Simulate an observed collection whose reply was lost.
        self.observe(q)
        withdrawal = self.terminal()
        order(self.ledger,self.pin,retained,withdrawal)
        q2 = w.request(self.job, "retain")
        # Reopen the persisted anchor and ledger in another process. The
        # original request, process memory and lost reply are unavailable.
        code = """from scripts.compute_service.observer import respond
import sys
sys.stdout.buffer.write(respond(*sys.argv[1:], sys.stdin.buffer.read()))
"""
        cold = subprocess.run([sys.executable, "-B", "-c", code, self.ledger, self.state, self.priv],
                              input=q2, check=True, stdout=subprocess.PIPE,
                              cwd=Path(__file__).resolve().parents[2])
        result = w.verify(self.pub,q2,cold.stdout,self.job)
        with self.assertRaises(ValueError):
            w.verify(self.pub, w.request(self.job,"payout"), cold.stdout, self.job)
        self.assertEqual(result["terminal"],retained.hex())
        self.assertEqual(result["head"],withdrawal.hex())
        self.assertTrue(result["retained"])
        with self.assertRaisesRegex(ValueError,"wrong first spend"):
            self.observe(w.request(self.job,"payout"))
        order(self.ledger,self.pin,retained)
        with self.assertRaisesRegex(ValueError,"rollback"):
            self.observe(w.request(self.job,"retain"))

    def test_withdrawal_not_relabelled_as_retained(self):
        self.pay()
        self.finalize()
        order(self.ledger,self.pin,self.terminal())
        with self.assertRaisesRegex(ValueError,"wrong first spend"):
            self.observe(w.request(self.job,"retain"))

    def test_retained_partial(self):
        self.voucher = self.voucher[:72] + u32(2) + word(17)
        self.finalize()
        (self.job/"credit").write_bytes(self.leaf+b"\2")
        (self.job/"earned").write_bytes(self.voucher)
        q = w.request(self.job,"retain")
        for bad in (self.retained(), self.retained(partial=True,refund_pos=u32(5)+u32(1)),
                    self.retained(partial=True,delivery=[frame(1),frame(0)]),
                    self.retained(partial=True,delivery=[frame(),frame()])):
            order(self.ledger,self.pin,bad)
            with self.assertRaises(ValueError):
                self.observe(q)
        good = self.retained(partial=True)
        order(self.ledger,self.pin,good)
        result = w.verify(self.pub,q,self.observe(q),self.job)
        self.assertTrue(result["retained"])
        self.assertEqual(result["terminal"],good.hex())

    def test_ticket_accounting(self):
        self.pay()
        self.finalize()
        q = w.request(self.job, "retain")
        for opts in [dict(tickets=[]), dict(tickets=[self.nf+w.ZERO]),
                     dict(tickets=[word(17)+word(18)]), dict(tickets=None),
                     dict(spent=[self.nf,word(9)]), dict(due=1),
                     dict(other_assets=[word(10)+bytes(8)]),
                     dict(delivery=[frame()[:-1]]), dict(suffix=b"!")]:
            order(self.ledger,self.pin,self.retained(**opts))
            with self.assertRaises(ValueError):
                self.observe(q)
        huge = self.retained(leaves=[word(1)]*8190)
        with self.assertRaisesRegex(ValueError,"reservation"):
            w._snapshot(self.ledger,huge)
        good = self.retained()
        for opts in [dict(tickets=[self.nf+word(77)]), dict(tickets=None),
                     dict(tickets=None,due=6,spent=[self.nf,word(9),word(10)])]:
            bad = self.retained(leaves=self.leaves+[word(31),word(32)],**opts)
            order(self.ledger,self.pin,good,bad)
            with self.assertRaises(ValueError):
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


@unittest.skipUnless(os.environ.get("DREGG_OBSERVER_SDK"),
                     "run scripts/check-pool5-claim-only --observer")
class SdkCheckpoints(unittest.TestCase):
    def test_current_rust_ledgers(self):
        # The Rust helper uses temporary hex basenames, and simple deposits
        # instead of the host's three-leaf funding transition. Read its exact
        # ledger bytes and check reservation changes independently of grants.
        root = Path(os.environ["DREGG_OBSERVER_SDK"])
        for name in ["1", "2", "3", "4", "full"]:
            with self.subTest(name=name), tempfile.TemporaryDirectory() as tmp:
                history = (root/name/"market-head").read_bytes()
                self.assertEqual(history[-32:], w.digest(b"DREGGFI/LOCAL-MARKET/HEAD/v1",
                                                         history[:-32]))
                old = None
                sizes = []
                for i in range(0,len(history)-32,32):
                    pin = history[i:i+32]
                    shutil.copyfile(root/name/("market-ledger-"+pin.hex()),
                                    Path(tmp)/("market-ledger-"+w._address(pin)))
                    current = w._snapshot(Path(tmp),pin)
                    sizes.append(len(current[6]))
                    if old:
                        w._tickets(old,current)
                    old = current
                self.assertEqual(sizes,[0,1,2,1,0] if name == "full" else [0,1,1,0])
                self.assertEqual(int.from_bytes(old[3][w.ASSET],"little"),
                                 2 if name == "full" else 9-2*int(name))


@unittest.skipUnless(os.environ.get("DREGG_OBSERVER_FIXTURE"), "requires a completed compact order")
class RealOrder(unittest.TestCase):
    def test_each_prefix_of_actual_history(self):
        # Only the test copies are mutated. Never export a raw ledger,
        # voucher or private key from the owning machine.
        src = Path(os.environ["DREGG_OBSERVER_FIXTURE"])
        mode = os.environ.get("DREGG_OBSERVER_MODE", "payout")
        self.assertIn(mode, ("payout", "retain"))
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
                    inspect(mode)
                seal.write_bytes(saved)
                last = None
                for n in range(issued, 5):
                    order(ledger, *pins[:n])
                    view = inspect(mode)
                    self.assertEqual(view["retained"], mode == "retain" and view["spent"])
                    if view["spent"] and last is None:
                        positions.append(n)
                        last = pins[n-1].hex()
                    self.assertEqual(view["terminal"], last)
                order(ledger, *pins[:issued])
                with self.assertRaisesRegex(ValueError, "rollback"):
                    inspect(mode)
            self.assertEqual(sorted(positions), [3, 4])


if __name__ == "__main__":
    unittest.main()
