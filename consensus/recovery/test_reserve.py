"""Run with python3 -B -m unittest discover -s consensus/recovery -p test_reserve.py."""

import multiprocessing
import os
import shutil
import sqlite3
import tempfile
import unittest
from contextlib import contextmanager
from pathlib import Path

if __package__:
    from .reserve import Book
else:
    from reserve import Book

SCOPE = "test:wallet-1"
# Provision caps from the hbox Agave withdrawal run, in lamports.
SINGLE = 1_680_797_440
HANDOFF = 1_681_693_320


def _race(path, capacity, op, gate, answers):
    gate.wait(timeout=15)
    try:
        book = Book(path, scope=SCOPE, capacity=capacity)
        result = getattr(book, op[0])(*op[1:])
    except ValueError as exc:
        result = str(exc)
    answers.put(result)


def _crash(path, operation, before_commit):
    class CrashBook(Book):
        @contextmanager
        def _transaction(self, *, enroll=False):
            with super()._transaction(enroll=enroll) as db:
                yield db
                if db.total_changes:
                    # Writes have run, COMMIT hasn't. Skip every Python cleanup.
                    os._exit(17)

    cls = CrashBook if before_commit else Book
    book = cls.open_existing(path, scope=SCOPE, capacity=SINGLE)
    if operation == "reserve":
        book.reserve("a", "A", SINGLE)
    elif operation == "pair":
        book.bind_pair(("a", "A", 5_000), ("b", "B", SINGLE - 5_000), previous=SINGLE)
    else:
        book.release("a", "A", "r", retired=5_000)
    os._exit(18)  # Commit completed, caller never got the reply.


class CapitalTests(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.path = Path(scratch.name) / "service #1.db"
        self.ctx = multiprocessing.get_context("spawn")

    def existing(self, capacity=SINGLE):
        return Book.open_existing(self.path, scope=SCOPE, capacity=capacity)

    def test_bind_pair_across_controller_death(self):
        book = Book(self.path, scope=SCOPE, capacity=SINGLE)
        book.reserve("a", "A", SINGLE)
        pair = (("a", "A", 5_000), ("b", "B", SINGLE - 5_000))
        for before in (True, False):
            cut = self.ctx.Process(target=_crash, args=(self.path, "pair", before))
            cut.start()
            cut.join(10)
            self.assertEqual(cut.exitcode, 17 if before else 18)
            book = self.existing()
            self.assertEqual(book.available(), 0)
            if before:
                self.assertEqual(book.reserve("a", "A", SINGLE), "replay")
        self.assertEqual(book.bind_pair(*pair, previous=SINGLE), "replay")
        with self.assertRaises(ValueError):
            book.bind_pair(*reversed(pair), previous=SINGLE)
        with self.assertRaises(ValueError):
            book.reserve("a", "A", SINGLE)
        book.release("a", "A", "cleaned", retired=5_000)
        self.assertEqual(book.reserve(*pair[1]), "replay")
        with self.assertRaises(ValueError):
            book.bind_pair(*pair, previous=SINGLE)
        with self.assertRaises(ValueError):
            book.reserve("third", "third", 1)

    def test_reservation_after_quote_blocks_pair_without_narrowing_original(self):
        book = Book(self.path, scope=SCOPE, capacity=2_979_000)
        book.reserve("a", "A", 2_078_120)
        self.assertEqual(book.available(), 900_880)
        self.existing(2_979_000).reserve("third", "C", 1)
        with self.assertRaisesRegex(ValueError, "insufficient capacity"):
            book.bind_pair(("a", "A", 900_880), ("b", "B", 2_078_120), previous=2_078_120)
        self.assertEqual(book.reserve("a", "A", 2_078_120), "replay")
        self.assertEqual(book.available(), 900_879)

    def concurrent(self, capacity, operations):
        gate = self.ctx.Barrier(len(operations))
        answers = self.ctx.Queue()
        children = [
            self.ctx.Process(
                target=_race, args=(self.path, capacity, op, gate, answers)
            )
            for op in operations
        ]
        try:
            for child in children:
                child.start()
            for child in children:
                child.join(timeout=20)
                self.assertEqual(child.exitcode, 0)
            return [answers.get(timeout=3) for _ in children]
        finally:
            for child in children:
                if child.is_alive():
                    child.kill()
                    child.join()
            answers.close()

    def test_handoff_competes_on_last_lamport(self):
        operations = [("reserve", "a", "A", SINGLE), ("reserve", "b", "B", HANDOFF)]
        capacity = SINGLE + HANDOFF - 1
        # Each one fits on its own. Race first enrollment as well.
        results = self.concurrent(capacity, operations)
        self.assertCountEqual(results, ["reserved", "insufficient capacity"])
        book = self.existing(capacity)
        for _, job, commitment, amount in operations:
            if book.available() != capacity - amount:
                continue
            self.assertEqual(book.reserve(job, commitment, amount), "replay")
            self.assertEqual(
                book.release(job, commitment, "confirmed", retired=1), "released"
            )
            self.assertEqual(book.available(), capacity - 1)
            return
        self.fail("neither durable winner was found")

    def test_exact_retry_and_conflict_across_processes(self):
        ops = [
            ("reserve", "job", "route-a", SINGLE),
            ("reserve", "job", "route-b", SINGLE),
        ]
        results = self.concurrent(SINGLE, ops * 3)
        self.assertCountEqual(
            results, ["reserved", "replay", "replay"] + ["conflicting reservation"] * 3
        )
        book = self.existing()
        self.assertEqual(book.available(), 0)
        for _, _, commitment, _ in ops:
            try:
                book.reserve("job", commitment, SINGLE)
            except ValueError:
                continue
            break
        else:
            self.fail("reservation lost")
        releases = [("release", "job", commitment, receipt) for receipt in ("r1", "r2")]
        results = self.concurrent(SINGLE, releases * 2)
        self.assertCountEqual(
            results,
            ["released", "replay", "conflicting release", "conflicting release"],
        )
        self.assertEqual(self.existing().available(), SINGLE)
        with self.assertRaisesRegex(ValueError, "closed"):
            book.reserve("job", commitment, SINGLE)

    def test_unrelated_jobs_cannot_release_each_other(self):
        capacity = SINGLE + HANDOFF
        jobs = [("reserve", "a", "A", SINGLE), ("reserve", "b", "B", HANDOFF)]
        self.assertEqual(self.concurrent(capacity, jobs), ["reserved"] * 2)
        book = self.existing(capacity)
        with self.assertRaises(ValueError):
            book.release("a", "B", "r")
        self.assertEqual(book.available(), 0)
        releases = [("release", job, commitment, "r") for _, job, commitment, _ in jobs]
        result = self.concurrent(capacity, releases)
        self.assertCountEqual(result, ["released", "receipt already used"])
        self.assertIn(self.existing(capacity).available(), [SINGLE, HANDOFF])

    def test_crash_around_both_commits(self):
        Book(self.path, scope=SCOPE, capacity=SINGLE)
        for op, before, expected in [
            ("reserve", True, SINGLE),
            ("reserve", False, 0),
            ("release", True, 0),
            ("release", False, SINGLE - 5_000),
        ]:
            child = self.ctx.Process(target=_crash, args=(self.path, op, before))
            child.start()
            child.join(timeout=15)
            self.assertEqual(child.exitcode, 17 if before else 18)
            book = self.existing()
            self.assertEqual(book.available(), expected)
            if op == "reserve" and not before:
                self.assertEqual(book.reserve("a", "A", SINGLE), "replay")
            if expected == 0:
                with self.assertRaisesRegex(ValueError, "insufficient"):
                    book.reserve("b", "B", 1)
        self.assertEqual(book.release("a", "A", "r", retired=5_000), "replay")
        with self.assertRaisesRegex(ValueError, "conflicting"):
            book.release("a", "A", "r", retired=0)
        self.assertEqual(book.reserve("b", "B", SINGLE - 5_000), "reserved")
        self.assertEqual(
            book.release("b", "B", "r2", retired=SINGLE - 5_000), "released"
        )
        self.assertEqual(self.existing().available(), 0)

    def test_copies_are_independent_authorities(self):
        # Negative control. Cloning the DB also clones its ability to spend.
        # Take this copy while the book is idle, with no writers or journal.
        capacity = SINGLE + HANDOFF - 1
        book = Book(self.path, scope=SCOPE, capacity=capacity)
        stale = self.path.with_suffix(".copy")
        shutil.copyfile(self.path, stale)
        other = Book.open_existing(stale, scope=SCOPE, capacity=capacity)
        self.assertEqual(book.reserve("a", "A", SINGLE), "reserved")
        self.assertEqual(other.reserve("b", "B", HANDOFF), "reserved")
        with self.assertRaisesRegex(ValueError, "insufficient"):
            book.reserve("b", "B", HANDOFF)
        with self.assertRaisesRegex(ValueError, "insufficient"):
            other.reserve("a", "A", SINGLE)

    def test_release_races_new_job_and_retry(self):
        book = Book(self.path, scope=SCOPE, capacity=SINGLE)
        book.reserve("a", "A", SINGLE)
        attempts = [
            ("release", "a", "A", "r1"),
            ("reserve", "b", "B", SINGLE),
            ("reserve", "a", "A", SINGLE),
        ]
        outcomes = self.concurrent(SINGLE, attempts)
        self.assertIn("released", outcomes)
        self.assertEqual(
            outcomes.count("reserved") + outcomes.count("insufficient capacity"), 1
        )
        self.assertEqual(
            outcomes.count("replay") + outcomes.count("closed reservation"), 1
        )
        reopened = self.existing()
        self.assertEqual(reopened.available(), 0 if "reserved" in outcomes else SINGLE)
        # The release response might have been lost, even after B committed.
        self.assertEqual(reopened.release("a", "A", "r1"), "replay")
        self.assertEqual(
            reopened.reserve("b", "B", SINGLE),
            "replay" if "reserved" in outcomes else "reserved",
        )
        self.assertEqual(reopened.available(), 0)

    def test_enrollment_and_input_bounds(self):
        with self.assertRaises(sqlite3.OperationalError):
            self.existing()
        self.assertFalse(self.path.exists())
        maximum = 2**64 - 1
        book = Book(self.path, scope=SCOPE, capacity=maximum)
        for scope, capacity in [(SCOPE, maximum - 1), ("other", maximum)]:
            with self.assertRaisesRegex(ValueError, "configuration"):
                Book(self.path, scope=scope, capacity=capacity)
        for n in [True, -1, 0, maximum + 1, 0.5, "5"]:
            with self.assertRaises(ValueError):
                book.reserve("a", "A", n)
        book.reserve("a", "A", maximum)
        with self.assertRaises(ValueError):
            book.reserve("a", "A", maximum - 1)
        with self.assertRaises(ValueError):
            book.release("a", "A", "")
        book.release("a", "A", "r")
        book.reserve("b", "B", 1)
        with self.assertRaises(ValueError):
            book.release("b", "B", "r2", retired=2)
        self.assertEqual(self.existing(maximum).available(), maximum - 1)


if __name__ == "__main__":
    unittest.main()
