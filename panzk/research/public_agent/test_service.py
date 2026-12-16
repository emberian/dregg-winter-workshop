"""Durable gap admission, receipt replacement and loss of the final reply."""

import os
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import (
        experiment,
        history,
        ledger,
        observations,
        publication,
        query,
        receipt_activity,
        service,
    )
else:
    import experiment
    import history
    import ledger
    import observations
    import publication
    import query
    import receipt_activity
    import service


class PublicServiceTests(unittest.TestCase):
    def test_compiled_receipt_recovery(self):
        if "PUBLIC_AGENT_FIXTURES" not in os.environ:
            self.skipTest("requires checked bank fixtures")
        with tempfile.TemporaryDirectory() as tmp:
            result = receipt_activity.exercise(
                receipt_activity.TABLE.read_text(), Path(os.environ["PUBLIC_AGENT_FIXTURES"]),
                Path(os.environ["PUBLIC_AGENT_CERT"]), Path(tmp)
            )
            self.assertEqual(result["last_1"], ("done", ["+accepted", "+graft", "+retain"]))
            self.assertEqual(result["last_15"], ("waiting", ["+accepted", "-graft", "?awaitRepair"]))
            self.assertEqual(result["fragment"], ("done", ["+accepted", "-graft", "+awaitRepair", "+retain"]))

    def test_reserved_tail(self):
        for waiting in range(1, ledger.CAPACITY + 1):
            version = ledger.MAX - waiting
            for op in ["reserve", "answer"]:
                with self.assertRaises(ValueError):
                    service.admit(version, waiting, op)
            for j in range(waiting):
                service.admit(version + j, waiting - j, "fill")
        service.admit(ledger.MAX - 2, 0, "reserve")
        with self.assertRaises(ValueError):
            service.admit(ledger.MAX - 1, 0, "reserve")
        service.admit(ledger.MAX - 1, 0, "answer")

    def test_cold_process_after_lost_reply(self):
        if "PUBLIC_AGENT_FIXTURES" not in os.environ:
            self.skipTest("requires checked bank fixtures")
        cert = Path(os.environ["PUBLIC_AGENT_CERT"])
        evidence = Path(os.environ["PUBLIC_AGENT_FIXTURES"])
        trusted = evidence / "proof/trusted"
        reader = observations.Reader(evidence, cert, trusted=trusted)
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            db = folder / "order.db"

            def worker(action, *args, refuse=False):
                return experiment.worker(
                    folder,
                    action,
                    db,
                    *args,
                    executable=Path(service.__file__).resolve(),
                    refuse=refuse,
                )

            parent = worker("init")
            issued = worker(
                "reserve",
                "--index",
                0,
                "--question",
                0,
                "--audience",
                "12" * 32,
                "--pin",
                parent["pin"],
            )
            query.issue([4], reader, "public", folder / "first")
            query.issue([0], reader, "omitted", folder / "second")
            auth = ("--cert", cert, "--trusted", trusted)
            confirmed = worker(
                "answer",
                "--index",
                1,
                "--pin",
                issued["pin"],
                "--question",
                4,
                "--audience",
                "13" * 32,
                "--evidence",
                folder / "first",
                *auth,
            )
            worker(
                "fill",
                "--index",
                0,
                "--pin",
                issued["pin"],
                "--evidence",
                folder / "second",
                *auth,
                refuse=True,
            )
            self.assertEqual(worker("head")["pin"], confirmed["pin"])
            attempt = ("--index", 0, "--pin", confirmed["pin"])
            worker("fill", *attempt, "--evidence", folder / "first", *auth, refuse=True)
            # No publish before a successful compare-and-swap.
            with (
                patch.object(publication, "publish", side_effect=OSError("precommit crash")),
                self.assertRaises(OSError),
            ):
                service.submit(db, confirmed["pin"], "fill", 0, reader=reader)
            self.assertEqual(worker("head")["pin"], confirmed["pin"])
            # Discard the response. The next process has no reader or packet.
            worker("fill", *attempt, "--policy", "omitted", "--evidence", folder / "second", *auth)
            final = worker("head")
            retried = worker("fill", *attempt)
            self.assertEqual(retried["status"], "retry")
            self.assertEqual(retried["reply"], final["last"])
            self.assertEqual(final["count"], 2)
            self.assertEqual(final["revision"], 3)
            self.assertEqual(final["waiting"], [])
            req = ledger.Request(0, bytes.fromhex("12" * 32))
            proof = final["last"]["proof"]
            self.assertTrue(history.verify(confirmed["reply"]["root"], 2, 0, req.leaf(), proof))
            self.assertTrue(
                history.verify(final["root"], 2, 0, req.leaf(final["last"]["answer"]), proof)
            )
            worker(
                "fill",
                "--index",
                0,
                "--pin",
                final["pin"],
                *auth,
                "--evidence",
                folder / "second",
                refuse=True,
            )
            self.assertEqual(worker("head"), final)

    def test_retry_window_and_conflicting_request(self):
        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "journal"
            initial = service.initialize(db)
            a = ledger.Request(0, bytes(32))
            b = ledger.Request(1, bytes(32))
            first = service.submit(db, initial["pin"], "reserve", 0, a)
            retry = service.submit(db, initial["pin"], "reserve", 0, a)
            self.assertEqual(retry["status"], "retry")
            self.assertEqual(retry["reply"], first["reply"])
            with self.assertRaisesRegex(ValueError, "stale"):
                service.submit(db, initial["pin"], "reserve", 0, b)
            second = service.submit(db, first["pin"], "reserve", 1, b)
            with self.assertRaisesRegex(ValueError, "stale"):
                service.submit(db, initial["pin"], "reserve", 0, a)
            self.assertEqual(service.current(db)["pin"], second["pin"])
            # Existing snapshot must remain decodable while the proposed
            # reply exceeds the publication budget.
            fresh = Path(tmp) / "limited"
            base = service.initialize(fresh)
            with (
                patch.object(service, "REPLY_LIMIT", 4),
                self.assertRaisesRegex(ValueError, "retention budget"),
            ):
                service.submit(fresh, base["pin"], "reserve", 0, a)
            self.assertEqual(service.current(fresh), base)
