"""Run python3 -B -m unittest discover -s consensus/recovery -p test_partition.py."""

import multiprocessing
import os
import shutil
import sqlite3
import tempfile
import unittest
from pathlib import Path

if __package__:
    from .partition import Allowance, Plan, compare, install, open_operator
    from .reserve import Book
else:
    from partition import Allowance, Plan, compare, install, open_operator
    from reserve import Book


SWEEP, PAY = 900_880, 2_078_120
TOTAL = SWEEP + PAY
PLAN = Plan("fixture:rescue", TOTAL, (
    Allowance("east", SWEEP, (("a", "A"), ("c", "C"))),
    Allowance("west", PAY, (("b", "B"),)),
))
PIN = PLAN.pin()


def crash_install(root, directory, landed):
    class Interrupted(Book):
        def release(self, *args, **kwargs):
            if landed:
                super().release(*args, **kwargs)
            os._exit(31 + landed)

    book = Interrupted.open_existing(root, scope=PLAN.scope, capacity=TOTAL)
    install(book, PLAN, PIN, directory)


def claim_then_die(anchor, job, amount):
    operator = open_operator(PLAN, PIN, anchor)
    if operator.reserve(job, job.upper(), amount) == "reserved":
        os._exit(33)


class IndependentReserveTests(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.directory = Path(scratch.name)
        self.root = self.directory / "root.db"
        self.book = Book(self.root, scope=PLAN.scope, capacity=TOTAL)
        self.ctx = multiprocessing.get_context("spawn")

    def test_actual_prices_and_crossed_allowances(self):
        rows = [("a", "A", SWEEP, PAY), ("b", "B", PAY, PAY)]
        quote = compare(PLAN.scope, TOTAL, rows)
        self.assertEqual(quote["before"], {"required": 4_156_240, "shortfall": 1_177_240})
        self.assertEqual(quote["after"], {"required": TOTAL, "shortfall": 0})
        self.assertEqual(quote["crossed"], {
            "pool_shortfall": 0, "split_shortfall": 1_177_240,
            "idle": 1_177_240, "by_operator": {"a": 0, "b": 1_177_240},
        })
        self.assertNotEqual(quote["pin"], compare("other", TOTAL, rows)["pin"])
        self.assertIsNone(compare(PLAN.scope, TOTAL - 1, rows)["pin"])
        self.assertEqual(self.book.available(), TOTAL)
        with self.assertRaises(ValueError):
            compare(PLAN.scope, TOTAL, [rows[0], rows[0]])

    def test_static_vs_adaptive_exhaustive(self):
        # Either job can be expensive. Exactly one is. See the readiness
        # bit before assigning and lo + hi suffices. Enumeration
        # includes zero on one side as an infeasible allocation.
        for lo in range(1, 8):
            for hi in range(lo + 1, 10):
                futures = [(lo, hi), (hi, lo)]
                assignments = [(left, lo + hi - left) for left in range(lo + hi + 1)]
                for a, b in futures:
                    self.assertTrue(any(x >= a and y >= b for x, y in assignments))
                self.assertFalse(any(
                    all(x >= a and y >= b for a, b in futures) for x, y in assignments
                ))
                for x, y in assignments[1:-1]:
                    plan = Plan("pool", lo + hi, (
                        Allowance("x", x, (("a", "A"),)),
                        Allowance("y", y, (("b", "B"),)),
                    ))
                    for a, b in futures:
                        q = plan.quote({"a": a, "b": b})
                        self.assertEqual(q["pool_shortfall"], 0)
                        self.assertEqual(q["idle"], q["split_shortfall"])
                        self.assertEqual(q["split_shortfall"] == 0, x >= a and y >= b)

    def test_quote_guides_admission_but_holds_still_matter(self):
        rows = [("a", "A", SWEEP, PAY), ("b", "B", PAY, PAY)]
        quote = compare(PLAN.scope, TOTAL, rows)
        selected = Plan(PLAN.scope, TOTAL, (
            Allowance("a", SWEEP, (("a", "A"),)),
            Allowance("b", PAY, (("b", "B"),)),
        ))
        # The live Agave run already holds the maximum for A. An advisory
        # post-observation quote cannot change that prior decision.
        self.book.reserve("a", "A", PAY)
        with self.assertRaisesRegex(ValueError, "insufficient"):
            install(self.book, selected, quote["pin"], self.directory)
        # A fresh, uncommitted purse can allocate the observed split.
        fresh = Book(self.directory / "fresh.db", scope=PLAN.scope, capacity=TOTAL)
        anchors = install(fresh, selected, quote["pin"], self.directory)
        for j, c, amount, _ in rows:
            op = open_operator(selected, quote["pin"], anchors[j])
            self.assertEqual(op.reserve(j, c, amount), "reserved")
            self.assertEqual(op.available(), 0)
        self.assertEqual(fresh.available(), 0)

    def test_installation_cut_and_exact_recovery(self):
        # Crash before the activation receipt and then after its commit
        # with no acknowledgment. Both outcomes withhold parent capacity.
        for landed in (False, True):
            p = self.ctx.Process(target=crash_install, args=(self.root, self.directory, landed))
            p.start()
            p.join(15)
            self.assertEqual(p.exitcode, 31 + landed)
            self.assertEqual(self.book.available(), 0)
            with self.assertRaisesRegex(ValueError, "insufficient"):
                self.book.reserve("again", "anything", 1)
        anchors = install(self.book, PLAN, PIN, self.directory)
        self.assertEqual(install(self.book, PLAN, PIN, self.directory), anchors)
        # A changed plan cannot reuse a closed parent debit.
        other = Plan(PLAN.scope, TOTAL, tuple(reversed(PLAN.allowances)))
        with self.assertRaisesRegex(ValueError, "closed"):
            install(self.book, other, other.pin(), self.directory)
        with self.assertRaisesRegex(ValueError, "mismatch"):
            install(self.book, PLAN, other.pin(), self.directory)

    def test_both_operators_survive_parent_outage_and_lost_ack(self):
        anchors = install(self.book, PLAN, PIN, self.directory)
        # Block all writers to the parent until both independent operator
        # processes have exited without returning their committed replies.
        with self.book._transaction():
            workers = [self.ctx.Process(target=claim_then_die, args=row) for row in [
                (anchors["east"], "a", SWEEP), (anchors["west"], "b", PAY)
            ]]
            for p in workers:
                p.start()
            for p in workers:
                p.join(15)
                self.assertEqual(p.exitcode, 33)
        east, west = [open_operator(PLAN, PIN, a) for a in anchors.values()]
        self.assertEqual(east.reserve("a", "A", SWEEP), "replay")
        self.assertEqual(west.reserve("b", "B", PAY), "replay")
        self.assertEqual(east.available() + west.available() + self.book.available(), 0)
        with self.assertRaisesRegex(ValueError, "unassigned"):
            east.release("b", "B", "west-receipt")
        self.assertEqual(east.release("a", "A", "ra", retired=5_000), "released")
        east = open_operator(PLAN, PIN, anchors["east"])
        self.assertEqual(east.release("a", "A", "ra", retired=5_000), "replay")
        self.assertEqual(east.reserve("c", "C", SWEEP - 5_000), "reserved")
        self.assertEqual(west.release("b", "B", "rb", retired=PAY), "released")
        self.assertEqual(east.available() + west.available() + self.book.available(), 0)

    def test_copy_control_and_replacement(self):
        # A plain SQLite copy without an external anchor can independently
        # allocate the same capacity. A pinned child detects path replacement.
        clone_path = self.directory / "copy.db"
        shutil.copyfile(self.root, clone_path)
        clone = Book.open_existing(clone_path, scope=PLAN.scope, capacity=TOTAL)
        anchors = install(self.book, PLAN, PIN, self.directory)
        self.assertEqual(clone.reserve("independent", "bad", TOTAL), "reserved")
        east = open_operator(PLAN, PIN, anchors["east"])
        self.assertEqual(east.available(), SWEEP)
        with self.assertRaisesRegex(ValueError, "unassigned"):
            east.reserve("b", "B", 1)
        with self.assertRaisesRegex(ValueError, "unassigned"):
            east.reserve("a", "another-route", 1)
        path = Path(anchors["east"].path)
        replica = self.directory / "replica.db"
        shutil.copyfile(path, replica)
        east.reserve("a", "A", SWEEP)
        os.replace(replica, path)
        with self.assertRaisesRegex(ValueError, "changed"):
            east.reserve("c", "C", SWEEP)
        with self.assertRaisesRegex(ValueError, "conflicting release"):
            install(self.book, PLAN, PIN, self.directory)
        path.rename(self.directory / "offline.db")
        with self.assertRaises(sqlite3.OperationalError):
            install(self.book, PLAN, PIN, self.directory)
        self.assertFalse(path.exists())

    def test_refuse_duplicate_routes_and_overcommit(self):
        east, west = PLAN.allowances
        with self.assertRaisesRegex(ValueError, "duplicate job"):
            Plan(PLAN.scope, TOTAL, (east, Allowance("j", PAY, (("a", "B"),))))
        with self.assertRaisesRegex(ValueError, "duplicate operator"):
            Plan(PLAN.scope, TOTAL, (east, Allowance("east", PAY, west.jobs)))
        with self.assertRaisesRegex(ValueError, "overallocated"):
            Plan(PLAN.scope, TOTAL - 1, PLAN.allowances)
        self.book.reserve("other", "still-held", 1)
        with self.assertRaisesRegex(ValueError, "insufficient"):
            install(self.book, PLAN, PIN, self.directory)
        self.assertFalse(list(self.directory.glob("*.sqlite")))


if __name__ == "__main__":
    unittest.main()
