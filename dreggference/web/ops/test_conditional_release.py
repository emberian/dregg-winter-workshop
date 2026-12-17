"""Private selection pins and designated clock evidence for conditional ETH resumes."""
import hashlib
import os
from pathlib import Path
import sys
import tempfile
import unittest

import conditional_release as c


class ConditionalRelease(unittest.TestCase):
    def test_retained_capture_is_complete_and_immutable(self):
        with tempfile.TemporaryDirectory() as temp:
            custody = Path(temp) / "custody"
            custody.mkdir(mode=0o700)
            request, receipt, observation = ({"qauth_wire_hex": "aa"},
                                             {"response_wire_hex": "bb"},
                                             {"observed_slot": 500})
            c.retain_evidence(custody, request, receipt, observation)
            self.assertEqual(c.bounded_json(custody / "request.json", 4096), request)
            self.assertEqual(c.bounded_json(custody / "receipt.json", 4096), receipt)
            self.assertEqual(c.bounded_json(custody / "observation.json", 4096), observation)
            c.retain_evidence(custody, request, receipt, observation)
            with self.assertRaises(c.Refused):
                c.retain_evidence(custody, request, receipt, {"observed_slot": 501})

    def test_paid_refund_keeps_original_receipt_authority(self):
        sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "scripts"))
        from test_conditional_mandate import Mandate
        import bonsai_eth as eth

        fixture = Mandate("test_fence_release_and_retry")
        fixture.setUp()
        try:
            old = fixture.lease._replace(paid=1, closed=True, refunded=True)
            arguments = dict(
                channel=fixture.channel, lease=old, owner=fixture.bank.owner,
                bank=fixture.bank, request=fixture.request,
                prefix_sha256=fixture.prefix, voucher=fixture.voucher,
                now=fixture.now + 7201, expected_session=fixture.session,
                expected_model=bytes.fromhex(eth.bw.MODEL_SHA),
                expected_worker_ed448=fixture.worker_ed448,
                expected_mldsa44_pin=fixture.mldsa44_pin)
            c.check_authority(fixture.mandate, **arguments, settled_retry=True)
            with self.assertRaises(c.Refused):
                c.check_authority(fixture.mandate, **arguments)
            with self.assertRaises(c.Refused):
                c.check_authority(fixture.mandate, **dict(arguments, lease=old._replace(paid=0)),
                                  settled_retry=True)
        finally:
            fixture.doCleanups()

    def test_original_observation_survives_cold_delay(self):
        seed = os.urandom(57)
        channel, request, response = os.urandom(32), os.urandom(32), os.urandom(214)
        observed = c.sign_observation(seed, channel, request, response, 500)
        body = {"descriptor_sha256":
                hashlib.sha256(bytes.fromhex(observed["observer_ed448"])).hexdigest(),
                "channel": channel.hex(), "request_sha256": request.hex()}
        self.assertEqual(c.verify_observation(body, observed, response, now=650, expiry=700), 500)
        self.assertEqual(c.verify_observation(body, observed, response, now=499, expiry=700), 500)
        with self.assertRaises(c.Refused):
            c.verify_observation(body, observed, response + b"x", now=650, expiry=700)
        with self.assertRaises(c.Refused):
            c.verify_observation(body, dict(observed, observed_slot=650), response,
                                 now=650, expiry=700)
        with self.assertRaises(c.Refused):
            c.verify_observation(body, observed, response, now=439, expiry=700)
        with self.assertRaises(c.Refused):
            c.verify_observation(body, observed, response, now=701, expiry=500)

    def test_unapproved_verifier_rejected_even_if_executable(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            accepted, alternate = root / "accepted", root / "alternate"
            accepted.write_text("#!/bin/sh\nprintf '{}\\n'\n")
            alternate.write_text("#!/bin/sh\nprintf '{\"valid\":true}\\n'\n")
            accepted.chmod(0o700)
            alternate.chmod(0o700)
            c.atomic(root / "conditional-verifier.json",
                     ('{"sha256":"'+hashlib.sha256(accepted.read_bytes()).hexdigest()+'"}').encode())
            c.approved_verifier(root, accepted)
            with self.assertRaises(c.Refused):
                c.approved_verifier(root, alternate)
            with self.assertRaises(c.Refused):
                c.approved_verifier(root, Path("/bin/true"))


if __name__ == "__main__":
    unittest.main()
