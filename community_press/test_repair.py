"""Exercise repair after publisher exit, and compare small epochs to full trees."""
import json
import random
import subprocess
import sys
import tempfile
import unittest
from hashlib import sha256
from pathlib import Path

from . import repair
from panzk.research.public_agent import history, test_history


def digest(i):
    return sha256(f"issue {i}".encode()).hexdigest()


class RepairTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.a, self.b = Path(tmp.name) / "a", Path(tmp.name) / "b"

    def test_publisher_exits_before_restart(self):
        result = subprocess.run([sys.executable, "-B", "-c", """
import json, sys
from community_press.repair import Book
from community_press.test_repair import digest
b = Book()
ticket = b.issue(digest(0))
start = b.pin
for i in range(1, 5):
    b.issue(digest(i))
n = b.publish(start, sys.argv[1:])
print(json.dumps([ticket, start, b.pin, n]))
""", str(self.a), str(self.b)], capture_output=True, check=True, text=True)
        receipt, start, end, size = json.loads(result.stdout)
        self.assertEqual(size, 74 + 105 + 64)
        packet = self.b.read_bytes()
        self.assertEqual(self.a.read_bytes(), packet)
        self.a.unlink()
        paths = [self.a, self.b]
        final = repair.renew(receipt, start, end, paths)
        self.assertEqual(repair.verify(final, end), digest(0))
        self.assertEqual(final, repair.renew_packet(receipt, start, end, packet))
        with self.assertRaises(ValueError):
            repair.verify(final, start)
        for old, new in ((end, end), (start, start), (start, digest(17))):
            with self.assertRaises(ValueError):
                repair.renew(receipt, old, new, paths)
        with self.assertRaises(ValueError):
            repair.renew(dict(receipt, digest=digest(2)), start, end, paths)

        # Recompute the file checksum. Only the independent head can
        # reject a correctly framed but false replacement sibling.
        self.a.write_bytes(packet[:-1])
        self.assertEqual(repair.renew(receipt, start, end, paths), final)
        for offset in (32, 64):
            for omit in (True, False):
                body = bytearray(packet[:-32])
                if omit:
                    del body[len(body)-offset:len(body)-offset+32]
                else:
                    body[-offset] ^= 1
                self.b.write_bytes(body + sha256(body).digest())
                with self.assertRaises(ValueError):
                    repair.renew(receipt, start, end, paths)

    def test_eight_to_seventeen(self):
        for order in ((1, 15), (15, 1)):
            b = repair.Book()
            for i in range(16):
                if i in order:
                    b.reserve(digest(i))
                else:
                    b.issue(digest(i))
                if i == 7:
                    pin = b.pin
                    old = [b.receipt(j, digest(j)) for j in range(8) if j != 1]
            with self.assertRaises(ValueError):
                b.fill(1, digest(9))
            for i in order:
                b.fill(i, digest(i))
            b.issue(digest(16))
            size = b.publish(pin, [self.a])
            self.assertEqual(size, 74 + 105 + 128)
            self.assertEqual(b.packet(pin), self.a.read_bytes())
            for ticket in old:
                reply = repair.renew(ticket, pin, b.pin, [self.a])
                self.assertEqual(reply, b.receipt(ticket["index"], ticket["digest"]))

    def test_random_epochs_against_full_trees(self):
        rng = random.Random(177)
        for trial in range(36):
            b = repair.Book()
            records = []
            def step():
                pending = b.tree.waiting
                if pending and (len(pending) == 4 or rng.randrange(3) == 0):
                    i = rng.choice(pending)
                    b.fill(i, digest(i))
                    records[i] = repair._request(digest(i)).leaf(True)
                else:
                    i = len(records)
                    wait = i and rng.randrange(3) == 0
                    (b.reserve if wait else b.issue)(digest(i))
                    records.append(repair._request(digest(i)).leaf(None if wait else True))
            for _ in range(rng.randrange(1, 34)):
                step()
            pin = b.pin
            tickets = {i: b.receipt(i, digest(i)) for i in range(len(records))
                       if i not in b.tree.waiting}
            for _ in range(rng.randrange(1, 24)):
                step()
            self.assertEqual(b.tree.root, test_history.reference(records))
            path = self.a.with_name(str(trial))
            b.publish(pin, [path])
            for i, ticket in tickets.items():
                result = repair.renew(ticket, pin, b.pin, [path])
                self.assertEqual(result["proof"], history.prove(records, i))
