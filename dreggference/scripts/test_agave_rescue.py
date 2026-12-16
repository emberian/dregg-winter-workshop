"""Loopback harness unit tests, with independent checks of signed wire bytes."""

import base64
import multiprocessing
import struct
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey

from agave_rescue import FEE, Rescue, _encode, _key

FLOOR = 890880
CAPITAL = FLOOR + 2043120 + 2 * FEE
GENESIS = b"G" * 32
DEST = _encode(b"D" * 32)
OTHER = _encode(b"E" * 32)


def _pause_at_dispatch(work, pipe):
    purse = Rescue(work, CAPITAL)

    def rpc(method, *args):
        if method == "getGenesisHash":
            return _encode(GENESIS)
        if method == "getMinimumBalanceForRentExemption":
            return FLOOR
        if method == "getAccountInfo":
            return {
                "value": {
                    "owner": "1" * 32,
                    "data": ["", "base64"],
                    "executable": False,
                    "lamports": CAPITAL,
                }
            }
        if method == "getBalance":
            return {"value": 0}
        if method == "getLatestBlockhash":
            return {"value": {"blockhash": _encode(b"B" * 32)}}
        if method == "getTransaction":
            return None
        if method == "sendTransaction":
            # The transport retains the receiver's pin before any delivery.
            pipe.send((purse.address, purse.head, args[0]))
            pipe.recv()
        raise AssertionError(method)

    purse.bind(rpc, GENESIS)
    purse.fund("A", DEST, 2043120)


class RescueTests(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.work = work.name
        self.addCleanup(work.cleanup)
        self.wallet = Rescue(work.name, CAPITAL)
        self.addCleanup(self.wallet.close)
        self.transactions = {}
        self.calls = 0
        self.balance = CAPITAL
        self.lost = False
        self.destination = 0
        self.hash_error = False
        self.wallet.bind(self.rpc, GENESIS)

    def rpc(self, method, *args):
        if method == "getGenesisHash":
            return _encode(GENESIS)
        if method == "getMinimumBalanceForRentExemption":
            return FLOOR
        if method == "getAccountInfo":
            return {
                "value": {
                    "owner": "1" * 32,
                    "data": ["", "base64"],
                    "executable": False,
                    "lamports": self.balance,
                }
            }
        if method == "getBalance":
            return {"value": self.destination}
        if method == "getLatestBlockhash":
            if self.hash_error:
                raise TimeoutError()
            return {"value": {"blockhash": _encode(b"B" * 32)}}
        if method == "getTransaction":
            return self.transactions.get(args[0])
        self.assertEqual(method, "sendTransaction")
        self.calls += 1
        raw = base64.b64decode(args[0], validate=True)
        self.assertEqual(len(raw), 215)
        sig, msg = raw[1:65], raw[65:]
        self.assertEqual(msg[:4], bytes([1, 0, 1, 3]))
        Ed25519PublicKey.from_public_bytes(_key(self.wallet.address)).verify(sig, msg)
        self.assertEqual(msg[4:36], _key(self.wallet.address))
        self.assertEqual(msg[36:68], _key(DEST))
        self.assertEqual(msg[68:100], bytes(32))
        self.assertEqual(msg[100:132], b"B" * 32)
        self.assertEqual(msg[132:138], bytes([1, 2, 2, 0, 1, 12]))
        opcode, amount = struct.unpack("<IQ", msg[138:])
        self.assertEqual(opcode, 2)
        pre = [self.balance, self.destination, 1]
        self.balance -= amount + FEE
        self.destination += amount
        self.assertGreaterEqual(self.balance, FLOOR)
        self.transactions[_encode(sig)] = {
            "meta": {
                "err": None,
                "fee": FEE,
                "preBalances": pre,
                "postBalances": [self.balance, self.destination, 1],
            },
            "transaction": {
                "signatures": [_encode(sig)],
                "message": {"accountKeys": [self.wallet.address, DEST, "1" * 32]}
            },
        }
        if self.lost:
            raise TimeoutError()
        return _encode(sig)

    def test_rescue(self):
        r = self.wallet
        with self.assertRaises(ValueError):
            r.fund("A", DEST, 2043121)
        self.lost = True
        with self.assertRaises(TimeoutError):
            r.fund("A", DEST, 2043120)
        with self.assertRaises(ValueError):
            r.fund("A", OTHER, 2043120)
        with self.assertRaises(ValueError):
            r.topup("A", DEST)
        self.assertEqual(r.fund("A", DEST, 2043120), r.fund("A", DEST, 2043120))
        self.assertEqual(self.destination, 2043119)
        with self.assertRaises(ValueError):
            r.topup("A", OTHER)
        with self.assertRaises(TimeoutError):
            r.topup("A", DEST)
        self.assertEqual(r.topup("A", DEST), r.topup("A", DEST))
        self.assertEqual(self.calls, 2)
        self.assertEqual(self.destination, 2043120)
        self.assertEqual(r.remaining, FLOOR)
        self.assertEqual(r.spent, 2043120 + 2 * FEE)

    def test_reject_old_valid_snapshot_after_debit(self):
        old = self.wallet.head
        self.wallet.fund("A", DEST, 965880, False)
        with self.assertRaisesRegex(ValueError, "disagrees with live purse"):
            self.reopen(head=old)
        self.assertEqual(self.reopen().remaining, self.balance)

    def test_reserved_before_signing(self):
        self.hash_error = True
        with self.assertRaises(TimeoutError):
            self.wallet.fund("A", DEST, 2043120)
        with self.assertRaises(ValueError):
            self.wallet.fund("B", OTHER, 1000000)
        self.assertEqual(self.calls, 0)

    def test_precommit_fences_second_role_before_first_confirmation(self):
        first = ("A", DEST, 965880)
        second = ("B", OTHER, 1077240)
        with self.assertRaisesRegex(ValueError, "exhausted"):
            self.wallet.precommit(first, ("B", OTHER, second[2] + 1))
        self.assertFalse(self.wallet.roles)
        head = self.wallet.precommit(first, second)
        self.assertEqual(self.calls, 0)
        expected = self.wallet.queued
        self.wallet.close()
        self.hash_error = True
        cold = self.reopen(head=head)
        with self.assertRaisesRegex(ValueError, "reconcile pending"):
            cold.fund(*second, probe=False)
        self.assertEqual(self.calls, 0)
        cold.fund(*first, probe=False)
        next_actor = self.reopen(head=cold.head)
        self.assertEqual(next_actor.pending, expected)
        self.assertIsNone(next_actor.queued)
        with self.assertRaisesRegex(ValueError, "changed assignment"):
            next_actor.fund("B", OTHER, second[2]+1, False)
        self.assertEqual(self.calls, 1)

    def test_signer_gone_before_delivery_and_blockhash_expired(self):
        first = ("A", DEST, 965880)
        second = ("B", OTHER, 1077240)
        head = self.wallet.precommit(first, second)
        original = self.wallet.pending
        self.wallet.process.kill()
        self.wallet.close()
        self.hash_error = True
        attempts = []

        def expired(method, *args):
            if method == "sendTransaction":
                attempts.append(args[0])
                raise ValueError("BlockhashNotFound")
            return self.rpc(method, *args)

        cold = self.reopen(head=head, rpc=expired)
        with self.assertRaisesRegex(ValueError, "BlockhashNotFound"):
            cold.fund(*first, probe=False)
        self.assertEqual(attempts, [original[1]])
        self.assertEqual(cold.head, head)
        self.assertEqual(cold.spent, 0)
        with self.assertRaisesRegex(ValueError, "reconcile pending"):
            cold.fund(*second, probe=False)
        self.assertEqual(self.destination, 0)

    def test_no_probe(self):
        self.wallet.fund("A", DEST, 965880, False)
        self.assertEqual(self.destination, 965880)
        with self.assertRaises(ValueError):
            self.wallet.topup("A", DEST)
        with self.assertRaises(ValueError):
            self.wallet.fund("B", DEST, 965880)
        self.assertEqual(self.calls, 1)

    def reopen(self, **overrides):
        pins = dict(
            address=self.wallet.address,
            capital=CAPITAL,
            genesis=GENESIS,
            head=self.wallet.head,
            rpc=self.rpc,
        )
        return Rescue.reopen(self.work, **{**pins, **overrides})

    def test_signer_killed_after_lost_reply(self):
        wallet = self.wallet
        self.lost = True
        with self.assertRaises(TimeoutError):
            wallet.fund("A", DEST, 2043120)
        pending = wallet.head
        expected = wallet.pending[2]
        wallet.process.kill()
        wallet.process.wait()
        wallet.close()
        self.hash_error = True
        cold = self.reopen()
        self.assertIsNone(cold.process)
        with self.assertRaises(ValueError):
            cold.fund("A", OTHER, 2043120)
        with self.assertRaises(ValueError):
            cold.fund("B", OTHER, 1000000)
        self.assertEqual(cold.fund("A", DEST, 2043120), expected)
        self.assertNotEqual(cold.head, pending)
        with self.assertRaises(ValueError):
            cold.topup("A", DEST)
        for head in (pending, cold.head):
            again = self.reopen(head=head)
            self.assertEqual(again.fund("A", DEST, 2043120), expected)
            self.assertEqual(again.head, cold.head)
        self.assertEqual(self.calls, 1)
        self.assertEqual(cold.remaining, self.balance)

    def test_controller_killed_before_delivery(self):
        ctx = multiprocessing.get_context("spawn")
        parent, child = ctx.Pipe()
        with parent, child:
            proc = ctx.Process(target=_pause_at_dispatch, args=(self.work, child))
            proc.start()
            try:
                self.assertTrue(parent.poll(10), "no pending rescue publication")
                address, head, wire = parent.recv()
            finally:
                proc.kill()
                proc.join(5)
            self.assertLess(proc.exitcode, 0)
        self.wallet.close()
        self.wallet = self.reopen(address=address, head=head)
        self.hash_error = True
        self.assertEqual(self.wallet.pending[1], wire)
        self.assertEqual(
            self.wallet.fund("A", DEST, 2043120),
            _encode(base64.b64decode(wire)[1:65]),
        )
        self.assertEqual(self.calls, 1)
        self.assertEqual(self.destination, 2043119)

    def test_unknown_status_resubmits_only_same_wire(self):
        self.lost = True
        with self.assertRaises(TimeoutError):
            self.wallet.fund("A", DEST, 2043120)
        pending = self.wallet.head
        _, wire, sig = self.wallet.pending

        def unknown(method, *args):
            if method == "getTransaction":
                self.assertEqual(args[0], sig)
                return None
            if method == "sendTransaction":
                self.assertEqual(args[0], wire)
                return sig
            return self.rpc(method, *args)

        self.hash_error = True
        cold = self.reopen(rpc=unknown)
        with patch("agave_rescue.time.sleep"), self.assertRaises(TimeoutError):
            cold.fund("A", DEST, 2043120)
        self.assertEqual(cold.head, pending)
        self.assertEqual(cold.spent, 0)
        with self.assertRaises(ValueError):
            cold.fund("A", DEST, 2043120, False)
        tx = self.transactions[sig]["transaction"]
        tx["signatures"] = ["wrong"]
        with self.assertRaisesRegex(RuntimeError, "unexpected rescue"):
            self.reopen().fund("A", DEST, 2043120)
        tx["signatures"] = [sig]
        self.assertEqual(self.reopen().fund("A", DEST, 2043120), sig)
        self.assertEqual(self.calls, 1)

    def test_snapshot_and_pins(self):
        with patch("agave_rescue.os.link", side_effect=OSError("no space")):
            with self.assertRaises(OSError):
                self.wallet.fund("A", DEST, 2043120)
        self.assertEqual(self.calls, 0)
        self.lost = True
        self.hash_error = True
        with self.assertRaises(TimeoutError):
            self.wallet.fund("A", DEST, 2043120)
        for changed in [
            dict(genesis=b"Z" * 32),
            dict(capital=CAPITAL + 1),
            dict(address=OTHER),
            dict(head="../bad"),
        ]:
            with self.assertRaises(ValueError):
                self.reopen(**changed)
        path = Path(self.work) / f"rescue-{self.wallet.head}.snapshot"
        path.write_bytes(path.read_bytes()[:-1])
        with self.assertRaisesRegex(ValueError, "changed rescue snapshot"):
            self.reopen()
        self.assertEqual(self.calls, 1)

    def test_receipt_sync_failure_preserves_pending_topup(self):
        wallet = self.wallet
        original = wallet.fund("A", DEST, 2043120)
        before = wallet.remaining
        save = wallet._save

        def disk_full(**kwargs):
            if "confirmed_balance" in kwargs:
                raise OSError("receipt publication failed")
            save(**kwargs)

        with patch.object(wallet, "_save", disk_full), self.assertRaises(OSError):
            wallet.topup("A", DEST)
        self.assertEqual(wallet.remaining, before)
        self.assertNotIn(("A", True), wallet.receipts)
        pending = wallet.head
        expected = wallet.pending[2]
        wallet.close()
        cold = self.reopen(head=pending)
        self.assertEqual(cold.fund("A", DEST, 2043120), original)
        self.assertEqual(cold.topup("A", DEST), expected)
        self.assertEqual(cold.remaining, FLOOR)
        self.assertEqual(self.destination, 2043120)
        self.assertEqual(self.calls, 2)


if __name__ == "__main__":
    unittest.main()
