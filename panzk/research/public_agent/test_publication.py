"""Local ordering and recovery tests. Run python3 -B -m unittest test_publication."""

import os
import sqlite3
import subprocess
import sys
import tempfile
import unittest
from contextlib import closing
from pathlib import Path

if __package__:
    from .publication import digest, initialize, publish, read
else:
    from publication import digest, initialize, publish, read


SCOPE = "agent/α"
GENESIS = b"start"
HERE = Path(__file__).resolve().parent


def _child():
    path, action, proposal = sys.argv[2:]
    if action == "before":
        # Kill the process after its UPDATE but before the commit statement.
        # Use enough data to spill dirty pages into the database file.
        connect = sqlite3.connect

        def interruptible(*args, **kwargs):
            db = connect(*args, **kwargs)
            db.execute("PRAGMA cache_size=8")
            db.set_trace_callback(lambda sql: os._exit(71) if sql == "COMMIT" else None)
            return db

        sqlite3.connect = interruptible
    if action == "race":
        print("ready", flush=True)
        assert sys.stdin.buffer.read(1) == b"!"
    payload = proposal.encode() if action == "race" else b"x" * 262144
    result = publish(Path(path), SCOPE, 0, digest(GENESIS), payload)
    if action == "lost":
        os._exit(72 if result == "won" else 73)
    print(result)


class PublicationTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.db = Path(directory.name) / "head #1?.sqlite"
        initialize(self.db, SCOPE, GENESIS)
        self.initial = (0, digest(GENESIS), GENESIS)
        self.assertEqual(read(self.db, SCOPE), self.initial)

    def _command(self, action, proposal=""):
        return [sys.executable, "-B", str(HERE / "test_publication.py"),
                "--child", str(self.db), action, proposal]

    def test_independent_processes_one_winner(self):
        # Two different transitions and an identical retry of each.
        proposals = ["first", "second"] * 2
        jobs = []
        try:
            for proposal in proposals:
                jobs.append(subprocess.Popen(self._command("race", proposal),
                                             stdin=subprocess.PIPE, stdout=subprocess.PIPE))
            for job in jobs:
                self.assertEqual(job.stdout.readline(), b"ready\n")
            for job in jobs:
                job.stdin.write(b"!")
                job.stdin.flush()
            results = [job.communicate(timeout=40)[0].strip().decode() for job in jobs]
            self.assertTrue(all(job.returncode == 0 for job in jobs))
        finally:
            for job in jobs:
                if job.poll() is None:
                    job.kill()
                    job.wait()
        self.assertCountEqual(results, ["won", "retry", "conflict", "conflict"])
        winner = proposals[results.index("won")]
        self.assertEqual(proposals[results.index("retry")], winner)
        self.assertEqual(read(self.db, SCOPE), (1, digest(winner.encode()), winner.encode()))

    def test_crash_before_commit_then_lost_reply(self):
        self.assertEqual(subprocess.run(self._command("before"), timeout=40).returncode, 71)
        self.assertEqual(read(self.db, SCOPE), self.initial)
        self.assertEqual(subprocess.run(self._command("lost"), timeout=40).returncode, 72)
        payload = b"x" * 262144
        proposal = (self.db, SCOPE, 0, digest(GENESIS))
        self.assertEqual(publish(*proposal, payload), "retry")
        self.assertEqual(publish(*proposal, b"rival"), "conflict")
        self.assertEqual(read(self.db, SCOPE), (1, digest(payload), payload))

    def test_same_bytes_do_not_revive_a_stale_slot(self):
        # A -> B -> A has the genesis digest again, but a different revision.
        self.assertEqual(publish(self.db, SCOPE, 0, digest(GENESIS), b"B"), "won")
        self.assertEqual(publish(self.db, SCOPE, 1, digest(b"B"), GENESIS), "won")
        self.assertEqual(publish(self.db, SCOPE, 0, digest(GENESIS), b"B"), "conflict")
        self.assertEqual(publish(self.db, SCOPE, 1, digest(b"C"), GENESIS), "conflict")
        initialize(self.db, SCOPE, GENESIS)
        with self.assertRaises(ValueError):
            initialize(self.db, SCOPE, b"other")
        self.assertEqual(read(self.db, SCOPE), (2, digest(GENESIS), GENESIS))
        with self.assertRaises(KeyError):
            publish(self.db, "new", 0, digest(GENESIS), b"B")
        initialize(self.db, "new", GENESIS)
        self.assertEqual(read(self.db, "new"), self.initial)

    def test_corruption_never_looks_vacant(self):
        with closing(sqlite3.connect(self.db)) as db, db:
            db.execute("UPDATE publication SET state=?", (b"damaged",))
        with self.assertRaises(ValueError):
            read(self.db, SCOPE)
        with self.assertRaises(ValueError):
            initialize(self.db, SCOPE, GENESIS)
        with self.assertRaises(ValueError):
            publish(self.db, SCOPE, 0, digest(GENESIS), b"replacement")

    def test_live_storage_is_independent_of_update_count(self):
        state = GENESIS
        for i in range(64):
            new = i.to_bytes(64, "big")
            self.assertEqual(publish(self.db, SCOPE, i, digest(state), new), "won")
            state = new
            if i == 1:
                size = self.db.stat().st_size
        self.assertEqual(read(self.db, SCOPE), (64, digest(state), state))
        self.assertEqual(self.db.stat().st_size, size)
        with closing(sqlite3.connect(self.db)) as db:
            self.assertEqual(db.execute("SELECT count(*) FROM publication").fetchone(), (1,))


if __name__ == "__main__":
    if sys.argv[1:2] == ["--child"]:
        _child()
    else:
        unittest.main()
