"""Offline driver controls. No HTTP server or model required."""
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import runpy
from types import SimpleNamespace
import unittest


measure = runpy.run_path(str(Path(__file__).with_name("measure-funded-inference.py")))["measure_lease"]


class Measurement(unittest.TestCase):
    def lease(self, fault=None, retry=2, tokens=3):
        now = 1
        meter = SimpleNamespace(started=0, session_peak=3000, enter=lambda _: None)
        args = SimpleNamespace(tokens=tokens, registered=False, synthetic=True, retry_at=retry)
        rows = []
        worker = 17

        def request(op, version=None, tick=None):
            nonlocal now, worker
            now += 1
            if op in ("step", "drop"):
                rows.append(dict(tick=tick, token=tick + 1, bytes=100 * tick,
                                 sha256="ab" * 32, ms=90, setupMs=10, responseMs=50, verificationMs=30))
            if op == "resume":
                if fault != "old_worker":
                    worker += 1
                if fault == "changed_reply":
                    rows[-1]["sha256"] = "cd" * 32
            phase = {"state": "ready", "disconnect": "offline", "drop": "offline",
                     "collect": "settled"}.get(op, "live")
            if fault == "changed_history" and op == "collect":
                rows[0]["token"] += 1
            return dict(version=str(now), phase=phase, pending=op == "drop" or
                        (op == "resume" and fault == "pending"), interrupted=False,
                        tokens=[r.copy() for r in rows], pid=worker if phase == "live" else None,
                        paid=2 * len(rows), recovered=0 if fault == "lost_refund" else 140 - 2 * len(rows),
                        tier="Everyday80", real2b=False, modelCommitment="test", projections=17)

        with redirect_stdout(io.StringIO()) as out:
            measure(request, meter, args, clock=lambda: now)
        return [json.loads(line) for line in out.getvalue().splitlines()]

    def test_restart_counts_once(self):
        records = self.lease()
        self.assertEqual(records[2]["retry_ms"], 1000)
        summary = records[-1]
        self.assertEqual(summary["accepted_tokens"], 3)
        self.assertEqual(summary["paid"], 6)
        self.assertEqual(summary["recovered"], 134)
        self.assertEqual(summary["proof_response_bytes_per_token"], 200)
        self.assertEqual(summary["first_ack_ms"], 4000)
        self.assertEqual(summary["lease_tokens_per_second"], round(3 / 9, 9))
        self.assertEqual(summary["last_ack_to_collection_ms"], 2000)

    def test_one_token_has_no_warm_sample(self):
        self.assertIsNone(self.lease(retry=None, tokens=1)[-1]["subsequent_mean_ms"])

    def test_refuse_inconsistent_results(self):
        for fault in ["pending", "old_worker", "changed_reply", "lost_refund", "changed_history"]:
            with self.subTest(fault=fault), self.assertRaises(RuntimeError):
                self.lease(fault)


if __name__ == "__main__":
    unittest.main()
