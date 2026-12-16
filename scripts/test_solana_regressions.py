"""Pure offline controls for scripts/check-solana. No compiler or signers required."""

import copy
import json
import runpy
import subprocess
import sys
import unittest
from pathlib import Path

gate = runpy.run_path(str(Path(__file__).with_name("check-solana")))
baseline = json.loads(gate["BASELINE"].read_text())


class SolanaChecks(unittest.TestCase):
    def test_timeout_and_artifact_drift(self):
        with self.assertRaises(subprocess.TimeoutExpired):
            gate["run"](
                [sys.executable, "-c", "import time; time.sleep(10)"],
                env={},
                timeout=0.05,
            )
        hashes = {"sdk": "a", "sbf": "b"}
        gate["check_artifacts"](hashes, hashes)
        for ref in ({"sdk": "a"}, {"sdk": "a", "sbf": "c"}):
            with self.assertRaises(RuntimeError):
                gate["check_artifacts"](hashes, ref)

    def test_extra_refusal_must_be_reviewed(self):
        bad = copy.deepcopy(baseline)
        bad["osaka"]["joint-zero"]["refused"].append("unexpected")
        with self.assertRaises(RuntimeError):
            gate["verify_report"](bad, baseline)

    def test_ignored_empty_or_duplicate_is_not_a_pass(self):
        ok = "test invoice ... ok\n"
        summary = "\ntest result: ok. 1 passed; 0 failed; 0 ignored;\n"
        gate["verify_tests"](ok + summary, ["invoice"])
        for log in (
            "test result: ok. 0 passed; 0 failed; 0 ignored;",
            "test invoice ... ignored\n" + summary,
            ok + ok + summary,
            ok + summary + summary,
            "test unrelated ... ok\n\nsuccesses:\n" + ok + summary,
        ):
            with self.subTest(log=log), self.assertRaises(RuntimeError):
                gate["verify_tests"](log, ["invoice"])

    def test_packets_cannot_cross_suites_and_both_orders_must_run(self):
        for key in ("native", "keccak"):
            bad = copy.deepcopy(baseline)
            bad[key]["joint-zero"]["sha256"] = "0" * 64
            with self.assertRaises(RuntimeError):
                gate["verify_report"](bad, baseline)
        bad = copy.deepcopy(baseline)
        del bad["osaka"]["joint-reversed"]
        with self.assertRaises(RuntimeError):
            gate["verify_report"](bad, baseline)

    def test_real_receipts_and_gas_bounds(self):
        gate["verify_report"](baseline, baseline)
        for name in baseline["osaka"]:
            for field in ("gas", "body_gas", "deployment", "advice"):
                bad = copy.deepcopy(baseline)
                bad["osaka"][name][field] += 1
                with (
                    self.subTest(name=name, field=field),
                    self.assertRaises(RuntimeError),
                ):
                    gate["verify_report"](bad, baseline)
            bad = copy.deepcopy(baseline)
            bad["osaka"][name]["body_gas"] -= 1
            gate["verify_report"](bad, baseline)
            bad["osaka"][name]["refused"].remove("nonce")
            with self.assertRaises(RuntimeError):
                gate["verify_report"](bad, baseline)

    def test_split_and_timeout_are_alternatives(self):
        price = "Cost { packets: 1, bytes: 500, max_bytes: 500, cu: 170, peak: 170, fees: 5000 }"
        log = "\n".join(
            [
                f"public D12 collection {price} timeout {price}",
                f"cold public lease exit 12000 tick=0 first=1 {price}",
                f"cold public lease exit 5000 tick=5 first=1 {price}",
                f"cold public lease exit 7000 tick=5 first=1 {price}",
            ]
        )
        outcomes = gate["short_costs"](log)
        self.assertEqual(outcomes["split"]["packets"], 3)
        self.assertEqual(outcomes["refund"]["fees"], 10000)
        self.assertEqual(outcomes["split"]["peak"], 170)
        for broken in (
            log.replace("bytes: 500", "bytes: 4097"),
            log.replace("170", "1400001"),
            log.replace("exit 7000", "exit 5000"),
            log.replace("tick=0", "tick=1"),
        ):
            with self.assertRaises(RuntimeError):
                gate["short_costs"](broken)

    def test_each_sponsor_race_is_required(self):
        rows = [
            f"two-stage exit rival_mask={i} own=1 fee_cap=15000 returned=3000035000"
            for i in range(4)
        ]
        log = "\n".join(rows)
        self.assertEqual(len(gate["sponsor_costs"](log)), 4)
        for bad in (
            log.replace("mask=3", "mask=1"),
            log.replace("15000", "15001"),
            "\n".join(rows[:3]),
        ):
            with self.assertRaises(RuntimeError):
                gate["sponsor_costs"](bad)


if __name__ == "__main__":
    unittest.main()
