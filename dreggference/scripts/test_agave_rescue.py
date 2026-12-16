"""Loopback harness unit tests, with independent checks of signed wire bytes."""

import base64
import struct
import tempfile
import unittest

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey

from agave_rescue import FEE, Rescue, _encode, _key

FLOOR = 890880
CAPITAL = FLOOR + 2043120 + 2 * FEE
GENESIS = b"G" * 32
DEST = _encode(b"D" * 32)
OTHER = _encode(b"E" * 32)


class RescueTests(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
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

    def test_reserved_before_signing(self):
        self.hash_error = True
        with self.assertRaises(TimeoutError):
            self.wallet.fund("A", DEST, 2043120)
        with self.assertRaises(ValueError):
            self.wallet.fund("B", OTHER, 1000000)
        self.assertEqual(self.calls, 0)

    def test_no_probe(self):
        self.wallet.fund("A", DEST, 965880, False)
        self.assertEqual(self.destination, 965880)
        with self.assertRaises(ValueError):
            self.wallet.topup("A", DEST)
        with self.assertRaises(ValueError):
            self.wallet.fund("B", DEST, 965880)
        self.assertEqual(self.calls, 1)


if __name__ == "__main__":
    unittest.main()
