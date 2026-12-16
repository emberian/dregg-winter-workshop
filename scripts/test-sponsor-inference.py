#!/usr/bin/env python3
"""Offline launch and restart controls. No network or real keys."""
from pathlib import Path
from types import SimpleNamespace
import json
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch

s = runpy.run_path(str(Path(__file__).with_name("sponsor-inference")))
OWNER = "0a" * 32
CLAIM = "2b" * 32
SIGNATURE = "3" * 88


def package():
    route = dict(program=s["address"](s["PROGRAM"]), pool_id=list(s["POOL"]),
                 verifier=s["address"](s["VERIFIER"]), vk=s["address"](s["VK"]),
                 recipient=list(bytes.fromhex(OWNER)), recipient_token=None)
    args = [0] * 177
    args[0], args[65] = 102, 1
    return dict(job=dict(scope=list(bytes.fromhex(s["SCOPE"])), tier=1, route=route, args=args))


class SponsorTest(unittest.TestCase):
    def test_pin_before_signer(self):
        validate = s["validate"]
        valid = json.dumps(package()).encode()
        validate(valid, OWNER)
        with self.assertRaises(ValueError):
            validate(valid, "00" * 32)
        for route_field in ("program", "pool_id", "verifier", "vk", "recipient_token"):
            changed = package()
            changed["job"]["route"][route_field] = [9] * 32
            with self.assertRaises(ValueError):
                validate(json.dumps(changed).encode(), OWNER)
        for offset in (0, 65, 137):
            changed = package()
            changed["job"]["args"][offset] ^= 1
            with self.assertRaises(ValueError):
                validate(json.dumps(changed).encode(), OWNER)

    def test_lost_response_retains_package_and_does_not_reuse_budget(self):
        step = s["step"]
        raw = json.dumps(package()).encode()
        calls = []
        queue = []

        def remote(_opts, action, *args):
            calls.append(action)
            if action == "list":
                return json.dumps(queue)
            if action == "get":
                return raw
            if action == "ack":
                self.assertEqual(args[-1], SIGNATURE)

        result = SimpleNamespace(stdout=f"Confirmed {SIGNATURE} in slot 25\n")
        with tempfile.TemporaryDirectory() as tmp, patch.dict(step.__globals__, remote=remote), \
                patch("subprocess.run", side_effect=[subprocess.CalledProcessError(1, "settle"), result]) as driver:
            opts = SimpleNamespace(state=Path(tmp), worker_owner=OWNER, max_tabs=1,
                                   fee_limit=800_000, check=False, driver="payword-settlement",
                                   helius=True, devnet_payer="payer")
            s["persist"](opts.state / "book.json", b'{"budget":800000,"next":0}')
            self.assertTrue(step(opts))
            self.assertEqual(calls[-1], "ready")
            queue.append(CLAIM)
            with self.assertRaises(subprocess.CalledProcessError):
                step(opts)
            self.assertEqual(s["inventory"](opts.state), {CLAIM: False})
            self.assertNotIn("ack", calls)
            self.assertTrue(step(opts))
            self.assertEqual(calls.count("get"), 1)
            self.assertEqual(driver.call_args.args[0][4], "--helius")
            self.assertEqual(s["inventory"](opts.state), {CLAIM: True})
            # Worker missed the first acknowledgement. Resume without signing.
            self.assertFalse(step(opts))
            self.assertEqual(calls.count("ack"), 2)
            self.assertEqual(calls.count("ready"), 1)
            self.assertEqual(driver.call_count, 2)


if __name__ == "__main__":
    unittest.main()
