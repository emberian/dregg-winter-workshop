"""Offline contract tests. Model data, wallets and network connections are unnecessary."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import tempfile
import unittest

from . import directory as d
from .link import new_identity


def provider(root, worker):
    tls = new_identity(root / f"tls-{worker}")
    # Shape fixtures only. The Rust wallet checks actual descriptor algebra.
    b = bytes([worker])
    return dict(worker=worker, host="127.0.0.1", port=8000 + worker,
                tls=tls.pin, pem=tls.pem, pin=b * 89,
                wallet=b"R1WAL001" + b * 33 + bytes(32) + b * 1632)


class Directory(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.issuer = self.root / "authority"
        self.cache = self.root / "cache"
        self.rows = [provider(self.root, worker) for worker in (43, 45)]
        self.anchor = d.generate(self.issuer)
        self.first = d.issue(self.issuer, self.rows, 1, 10, now=100)

    def accept(self, wire, clock=100):
        return d.accept(self.cache, self.anchor, wire, now=clock)

    def sign(self, body):
        # Even two signatures under the same trusted key can conflict.
        sig = d._signature(self.anchor, body, key=self.issuer / "authority.pem")
        return d.MAGIC + sig + body

    def test_same_epoch_retry_and_disagreement(self):
        self.assertEqual(self.anchor, d.generate(self.issuer))
        recovered = d.issue(self.issuer, self.rows[::-1], 1, 10, now=105)
        self.assertEqual(recovered, self.first)
        self.assertEqual(self.first, d.latest(self.issuer))
        self.assertEqual(self.accept(recovered)[43]["expires"], 110)
        with self.assertRaises(ValueError):
            d.issue(self.issuer, self.rows, 1, 11, now=100)
        changed = json.loads(self.first[72:])
        changed["entries"][1]["port"] += 1
        conflict = self.sign(d._canonical(changed))
        self.assertEqual(d.archive(self.anchor, conflict)[45]["port"], 8046)
        with self.assertRaisesRegex(ValueError, "conflicting"):
            self.accept(conflict)
        self.accept(self.first)

    def test_independent_admission_and_history(self):
        with self.assertRaises(ValueError):
            self.accept(self.first, 99)
        self.accept(self.first, 100)
        self.accept(self.first, 109)
        with self.assertRaisesRegex(ValueError, "window"):
            self.accept(self.first, 110)
        with self.assertRaisesRegex(ValueError, "clock"):
            self.accept(self.first, 109)
        self.assertEqual(d.archive(self.anchor, self.first)[43]["epoch"], 1)
        second = d.issue(self.issuer, self.rows, 2, 10, now=110)
        self.accept(second, 110)
        with self.assertRaisesRegex(ValueError, "stale"):
            self.accept(self.first, 110)
        with self.assertRaisesRegex(ValueError, "rollback"):
            d.issue(self.issuer, self.rows, 1, 10, now=110)

    def test_fresh_signed_rollback_before_expiry(self):
        self.accept(self.first, 100)
        second = d.issue(self.issuer, self.rows, 2, 10, now=101)
        self.accept(second, 101)
        # Epoch one still has nine seconds left and a valid signature.
        with self.assertRaisesRegex(ValueError, "stale"):
            self.accept(self.first, 101)

    def test_wrong_authority_and_signed_scope(self):
        self.accept(self.first)
        foreign = self.root / "other"
        anchor = d.generate(foreign)
        wire = d.issue(foreign, self.rows, 2, now=100)
        with self.assertRaisesRegex(ValueError, "anchor"):
            d.accept(self.cache, anchor, wire, now=100)
        with self.assertRaises(ValueError):
            self.accept(wire)
        for key, value in (("profile", "other"), ("model", "00"*32),
                           ("epoch", True), ("expires", 100), ("expires", 4000)):
            changed = json.loads(self.first[72:])
            changed[key] = value
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                self.accept(self.sign(d._canonical(changed)))
        duplicate = self.first[72:-1] + b',"epoch":1}'
        with self.assertRaises(ValueError):
            self.accept(self.sign(duplicate))
        self.accept(self.first)

    def test_changes_fail_before_staging(self):
        for i in (0, 8, 72, -1):
            changed = bytearray(self.first)
            changed[i] ^= 1
            with self.assertRaises(ValueError):
                self.accept(bytes(changed))
        for wire in (self.first[:-1], self.first + b" ", b"X" * 32769):
            with self.assertRaises(ValueError):
                self.accept(wire)
        self.assertFalse(self.cache.exists())

    def test_distinct_credentials_and_private_routes(self):
        a, b = self.rows
        for key, value in (("worker", 43), ("worker", 46), ("pin", a["pin"]),
                           ("pin", b["pin"][:57] + a["pin"][57:]),
                           ("wallet", a["wallet"]), ("wallet", b["wallet"][:-1]),
                           ("host", "192.0.2.7"), ("host", "localhost"),
                           ("port", True), ("port", a["port"]), ("port", 65536),
                           ("tls", a["tls"]), ("pem", a["pem"]), ("secret", "no")):
            with self.subTest(key=key), self.assertRaises(ValueError):
                d.issue(self.issuer, [a, dict(b, **{key: value})], 2, now=100)
        self.assertEqual(d.latest(self.issuer), self.first)

    def test_no_mixed_order_pins(self):
        out = self.root / "roster"
        accepted = self.accept(self.first)
        d.materialize(out, accepted)
        d.materialize(out, accepted)
        for row in self.rows:
            for ext in ("pin", "wallet"):
                self.assertEqual((out / f"{row['worker']}.{ext}").read_bytes(), row[ext])
        next_rows = [dict(x, pin=bytes([x["worker"]+10])*89) for x in self.rows]
        update = self.accept(d.issue(self.issuer, next_rows, 2, now=100))
        (out / "43.pin").unlink()
        with self.assertRaisesRegex(ValueError, "identity"):
            d.materialize(out, update)
        self.assertFalse((out / "43.pin").exists())
        d.materialize(out, accepted)
        self.assertEqual((out / "43.pin").read_bytes(), self.rows[0]["pin"])

    def test_torn_or_missing_floor_is_not_first_use(self):
        self.accept(self.first)
        head = self.cache / "head"
        raw = bytearray(head.read_bytes())
        raw[-4] ^= 1
        head.write_bytes(raw)
        with self.assertRaisesRegex(ValueError, "damaged"):
            self.accept(self.first)
        head.unlink()
        with self.assertRaisesRegex(ValueError, "missing"):
            self.accept(self.first)
        (self.issuer / "latest").unlink()
        with self.assertRaisesRegex(ValueError, "lost"):
            d.issue(self.issuer, self.rows, 2, now=101)

    def test_provision_after_missing_or_replaced_issuer_key(self):
        alternate = self.root / "alternative"
        d.generate(alternate)
        key = self.issuer / "authority.pem"
        key.write_bytes((alternate / "authority.pem").read_bytes())
        with self.assertRaisesRegex(ValueError, "verification"):
            d.generate(self.issuer)
        key.unlink()
        with self.assertRaisesRegex(ValueError, "missing"):
            d.generate(self.issuer)
        self.assertFalse(key.exists())

    def test_checkpoint_symlink_and_public_permissions(self):
        self.accept(self.first)
        self.cache.chmod(0o755)
        with self.assertRaisesRegex(ValueError, "owner-only"):
            self.accept(self.first)
        self.cache.chmod(0o700)
        head = self.cache / "head"
        saved = self.cache / "original"
        head.rename(saved)
        head.symlink_to(saved)
        with self.assertRaises(OSError):
            self.accept(self.first)
        self.assertTrue(head.is_symlink())

    def test_readers_race_signed_update(self):
        def write(i):
            return d.issue(self.issuer, self.rows, 2, 60, now=101)
        with ThreadPoolExecutor(max_workers=4) as pool:
            tasks = [pool.submit(write, i) if i % 2 else pool.submit(d.latest, self.issuer)
                     for i in range(8)]
            observed = [t.result(timeout=10) for t in tasks]
            last = d.latest(self.issuer)
            self.assertEqual(d.archive(self.anchor, last)[43]["epoch"], 2)
            self.assertTrue(all(x in (self.first, last) for x in observed))
            self.assertTrue(all(x == last for x in observed[1::2]))
            def admit(wire):
                try:
                    return self.accept(wire, 101)[43]["epoch"]
                except ValueError as exc:
                    if "stale" not in str(exc):
                        raise
                    return 0
            results = list(pool.map(admit, [last, self.first] * 3))
            self.assertEqual(results[::2], [2]*3)
            self.assertEqual(admit(self.first), 0)


if __name__ == "__main__":
    unittest.main()
