"""Offline CLI boundary tests. A tiny child checks invocation and bill handling only."""
import hashlib
import struct
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


SCRIPT = Path(__file__).with_name("buy-verified-service.py").resolve()


def report():
    return dict(
        schema="dregg.service.bill.v1", mode="local_fixture", purchase_id="a1" * 32, unit="quote",
        tier="Everyday80", model="synthetic",
        guarantee="Local model replay and Pool5 settlement checked. No live transfer or portable proof.",
        buyer=dict(recovered=140, reserved=20, change=120, paid=8, refunded=12, remaining=132),
        seller=dict(proceeds=110), verified_steps=4,
        workers=[dict(lease=i, ticks=2, unit_price=2, reserved=10, paid=4, refunded=6) for i in (1, 2)],
    )


def delivery():
    tokens = [7, 9, 11, 13]
    digest = hashlib.sha256(b"dregg.service.result.v1/tokens" + struct.pack("<Q4I", 4, *tokens))
    return dict(schema="dregg.service.result.v1", mode="local_fixture",
                purchase_id="a1"*32, tokens=tokens, token_digest=digest.hexdigest())


GOOD_RESULT = json.dumps(delivery()).encode()


class Purchase(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        self.bill = self.dir / "out.json"
        self.result = self.dir / "out.json.result.json"
        self.child = self.dir / "mock"
        self.started = self.dir / "started"
        self.gguf = self.dir / "test.gguf"
        self.gguf.touch()

    def runner(self, raw, *, budget=20, tier="Everyday80", registered=False, code=0, race=False, costs="", pin=b"a1"*32 + b"\n", outcome=GOOD_RESULT):
        self.child.write_text(f"""#!{sys.executable}
from pathlib import Path
import os, sys
Path({str(self.started)!r}).touch()
print("raw child tokens", file=sys.stderr)
print("raw child journal")
print({costs!r})
assert sys.argv[1:] == [{"--registered-local" if registered else "--synthetic"!r}]
assert os.environ.get("DREGG_BONSAI_2B_GGUF") == {str(self.gguf) if registered else None!r}
assert "DREGG_INFERENCE_STATUS" not in os.environ
assert os.environ["DREGG_AUCTION_TIER"] == {tier!r}
assert os.environ["DREGG_SERVICE_BUDGET"] == {str(budget)!r}
assert os.environ["DSIG_THREADS"] == os.environ["RAYON_NUM_THREADS"] == "2"
dest = Path(os.environ["DREGG_BILL"])
outcome = Path(os.environ["DREGG_RESULT"])
assert outcome.is_absolute() and not outcome.exists() and outcome.parent == dest.parent and outcome != dest
if {outcome is not None!r}:
    outcome.write_bytes({outcome!r})
    outcome.chmod(0o600)
ref = Path(os.environ["DREGG_ORDER_PIN"])
assert ref.is_absolute() and not ref.exists() and ref.parent == dest.parent and ref != dest
if {pin is not None!r}:
    ref.write_bytes({pin!r})
    ref.chmod(0o600)
assert dest.is_absolute() and not dest.exists() and (dest.parent.stat().st_mode & 0o077) == 0
if {race!r}:
    Path({str(self.bill)!r}).write_text("existing")
if {raw is not None!r}:
    dest.write_bytes({raw!r})
sys.exit({code})
""")
        self.child.chmod(0o700)

    def invoke(self, *args, budget=20, approve=True, registered=False):
        command = [sys.executable, SCRIPT, "--budget", str(budget), "--bill", self.bill, "--executable", self.child]
        command.extend(["--registered-local", self.gguf] if registered else ["--synthetic"])
        if approve:
            command.append("--approve")
        result = subprocess.run([*command, *args], env=dict(os.environ, DREGG_INFERENCE_STATUS="private",
            DREGG_BONSAI_2B_GGUF="ambient"), capture_output=True, text=True, timeout=10)
        self.assertNotIn("raw child", result.stdout + result.stderr)
        self.assertNotIn(delivery()["token_digest"], result.stdout + result.stderr)
        self.assertNotIn(str(delivery()["tokens"]), result.stdout + result.stderr)
        self.assertNotIn(str(self.dir), result.stdout + result.stderr)
        self.assertNotIn("a1"*32, result.stdout + result.stderr)
        self.assertNotIn("b2"*32, result.stdout + result.stderr)
        return result

    def test_review_and_refusal_do_not_launch(self):
        self.runner(None)
        preview = self.invoke(approve=False)
        self.assertEqual(preview.returncode, 0)
        self.assertIn("Review only", preview.stdout)
        self.assertIn("reserve 20", preview.stdout)
        self.assertIn("Everyday80", preview.stdout)
        for amount in ("-1", 8, 19, 141, "20.0", "1_0"):
            self.assertNotEqual(self.invoke(budget=amount).returncode, 0)
        self.assertNotEqual(self.invoke("--tier", "unrecognized").returncode, 0)
        self.assertNotEqual(self.invoke("--app", approve=False).returncode, 0)
        self.assertFalse(self.started.exists())
        self.assertFalse(self.bill.exists())

    def test_non_unix_refused_before_proving(self):
        self.runner(None)
        code = "import os,runpy,sys; del os.O_DIRECTORY; sys.argv.pop(0); runpy.run_path(sys.argv[0],run_name='__main__')"
        result = subprocess.run([sys.executable, "-c", code, SCRIPT, "--budget", "20", "--approve",
                                 "--synthetic", "--bill", self.bill, "--executable", self.child],
                                capture_output=True, text=True, timeout=10)
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn("requires Unix", result.stderr)
        self.assertNotIn("Traceback", result.stderr)
        self.assertFalse(self.started.exists())
        self.assertFalse(self.bill.exists())

    def test_private_progress(self):
        self.runner(None, code=7, costs="DREGG_PHASE_V1 funding\nDREGG_PHASE_V1 service\n"
                    "DREGG_PHASE_V1 service\nDREGG_PHASE_V1 funding\nDREGG_PHASE_V1 audit raw child")
        result = self.invoke()
        self.assertIn("service (exit 7)", result.stderr)
        self.assertEqual(result.stdout.count("Local purchase · service"), 1)
        self.assertEqual(result.stdout.count("Local purchase · funding"), 1)
        self.assertFalse(self.bill.exists())

    def test_controller_pin_is_independent_and_exclusive(self):
        ref = self.dir / "order.pin"
        raw = json.dumps(report()).encode()
        for data in (None, b"b2"*32 + b"\n", b"a1"*32, b"a1"*32 + b"\n\n", b"X"*64 + b"\n"):
            self.runner(raw, pin=data)
            self.assertNotEqual(self.invoke("--order-pin", ref).returncode, 0)
            self.assertFalse(self.bill.exists())
            self.assertFalse(ref.exists())
        self.runner(raw, pin=None)
        self.assertNotEqual(self.invoke().returncode, 0)
        self.assertFalse(self.bill.exists())
        self.runner(raw)
        self.assertNotEqual(self.invoke("--order-pin", self.bill).returncode, 0)
        self.assertEqual(self.invoke("--order-pin", ref).returncode, 0)
        self.assertEqual(ref.read_bytes(), b"a1"*32 + b"\n")
        self.assertEqual(ref.stat().st_mode & 0o777, 0o600)
        self.bill.unlink(); self.result.unlink()
        self.started.unlink()
        self.assertNotEqual(self.invoke("--order-pin", ref).returncode, 0)
        self.assertFalse(self.bill.exists())
        self.assertFalse(self.started.exists())

    def test_result_is_bound_and_private(self):
        output = self.dir / "tokens.json"
        raw = json.dumps(report()).encode()
        good = delivery()
        malformed = [None, b"", b" " * 4097, b'{"mode":"local_fixture",' + GOOD_RESULT[1:]]
        for fields in (dict(purchase_id="b2"*32), dict(schema="other"), dict(extra="private"),
                       dict(token_digest="00"*32), dict(tokens=[9, 7, 11, 13]),
                       dict(tokens=[1, 2]), dict(tokens=[True, 9, 11, 13]),
                       dict(tokens=[-1, 9, 11, 13]), dict(tokens=[2**32, 9, 11, 13])):
            malformed.append(json.dumps(dict(good, **fields)).encode())
        for data in malformed:
            self.runner(raw, outcome=data)
            self.assertNotEqual(self.invoke("--result", output).returncode, 0)
            self.assertFalse(output.exists())
            self.assertFalse(self.bill.exists())
        self.runner(raw)
        self.assertEqual(self.invoke("--result", output).returncode, 0)
        self.assertEqual(output.stat().st_mode & 0o777, 0o600)
        self.assertEqual(json.loads(output.read_bytes()), good)
        self.assertFalse(self.result.exists())

    def test_result_output_conflicts_prevent_start(self):
        self.runner(json.dumps(report()).encode())
        for args in [("--result", self.bill), ("--order-pin", self.result)]:
            self.assertNotEqual(self.invoke(*args).returncode, 0)
        self.result.write_text("existing")
        self.assertNotEqual(self.invoke().returncode, 0)
        self.assertEqual(self.result.read_text(), "existing")
        self.assertFalse(self.started.exists())

    def test_both_models_and_tiers(self):
        for registered, budget, tier in [(False, 20, "Everyday80"), (True, 140, "Standard128")]:
            expected = report()
            expected.update(tier=tier, model="registered" if registered else "synthetic")
            self.runner(json.dumps(expected).encode(), tier=tier, budget=budget, registered=registered)
            result = self.invoke("--tier", tier, budget=budget, registered=registered)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("4 verified steps", result.stdout)
            self.assertEqual(json.loads(self.result.read_bytes()), delivery())
            self.assertEqual(self.result.stat().st_mode & 0o777, 0o600)
            self.assertEqual(self.bill.stat().st_mode & 0o777, 0o600)
            self.assertEqual(json.loads(self.bill.read_bytes()), expected)
            self.bill.unlink(); self.result.unlink()

    def test_cost_illustration_never_changes_bill(self):
        actual = "DREGG_COST_V2 1000000 1500000 1048576 2097153 1 2"
        for line in (actual, actual + " raw child", actual + "\n" + actual, "DREGG_COST_V2 1000000 1500000 1048576 2097153 2 2"):
            self.runner(json.dumps(report()).encode(), costs=line)
            result = self.invoke()
            self.assertEqual(result.returncode, 0)
            self.assertEqual("Illustrative break-even" in result.stdout, line == actual)
            if line == actual:
                self.assertIn("late reply 48,576 B · retransmission 597,153 B", result.stdout)
            self.assertEqual(json.loads(self.bill.read_bytes()), report())
            self.bill.unlink(); self.result.unlink()

    def test_reject_wrong_lease_even_with_conservation(self):
        shifted = report()
        for worker, ticks in zip(shifted["workers"], [1, 3]):
            worker.update(ticks=ticks, paid=2*ticks, refunded=10-2*ticks)
        boolean = report()
        boolean["workers"][0]["lease"] = True
        valid = json.dumps(report()).encode()
        for raw in [None, b"{", b" " * 16385, b'{"tier":"Standard128",' + valid[1:],
                    json.dumps(shifted).encode(), json.dumps(boolean).encode(),
                    json.dumps(dict(report(), prompt=[77])).encode(),
                    json.dumps(dict(report(), tier="Standard128")).encode(),
                    json.dumps(dict(report(), model="registered")).encode()]:
            self.runner(raw)
            self.assertNotEqual(self.invoke().returncode, 0)
            self.assertFalse(self.bill.exists())
        self.runner(valid, code=7)
        self.assertNotEqual(self.invoke().returncode, 0)
        self.assertFalse(self.bill.exists())

    def test_no_clobber_before_or_during_purchase(self):
        self.runner(json.dumps(report()).encode(), race=True)
        self.assertNotEqual(self.invoke().returncode, 0)
        self.assertEqual(self.bill.read_text(), "existing")
        self.started.unlink()
        self.assertNotEqual(self.invoke().returncode, 0)
        self.assertFalse(self.started.exists())
        self.assertEqual(self.bill.read_text(), "existing")


if __name__ == "__main__":
    unittest.main()
