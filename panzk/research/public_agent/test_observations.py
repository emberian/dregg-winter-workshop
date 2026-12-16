"""With both fixture trees, run python3 -B test_observations.py ROOT CERT.

For unittest discovery set PUBLIC_AGENT_FIXTURES and PUBLIC_AGENT_CERT.
"""
from pathlib import Path
import json
import os
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import observations as obs
else:
    import observations as obs

# Independent singleton receipts recorded by the funded Run10 Origin.
# dreggference/scripts/bank_gate/measured/path.json, orders.*.root
ROOTS = {
    "credit": "674925089a01f2d22241ba0ba8cf3019888e7391c87b451e05f69b234ed758dc",
    "expire": "0d7e18cedc09506232ffa389bb2f57664e8d9f486af791f5a7e620a79a2f9918",
    "second": "86ad098f50823a595902135a96730f75ed175aa69017e0224821b1c6d5077295",
}


class ObservationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = os.getenv("PUBLIC_AGENT_FIXTURES")
        cert = os.getenv("PUBLIC_AGENT_CERT")
        if not (root and cert):
            raise unittest.SkipTest("Run10 fixtures and verifier paths required")
        cls.source = Path(root)
        cls.cert = Path(cert)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for route in ("proof", "public"):
            shutil.copytree(self.source / route, self.root / route)
        self.reader = obs.Reader(self.root, self.cert)

    def test_same_singletons_order_duplicates_and_work(self):
        names = ["second", "credit", "expire", "second"]
        with patch.object(obs, "certified", wraps=obs.certified) as verify:
            public, report = self.reader.observe(names)
            self.assertEqual(verify.call_count, 2)
        self.assertEqual([r["name"] for r in public], names)
        self.assertEqual([r["root"] for r in public], [ROOTS[n] for n in names])
        self.assertEqual([r["slot"] for r in public], [12, 10, 12, 12])
        self.assertEqual(report["packet_bytes"], sum(
            p.stat().st_size for p in (self.root / "public/packets").glob("*/*.gz")))
        self.assertEqual(report["banks"][0]["names"], ["second", "expire"])
        self.assertEqual(report["registration_bytes"], 3118)
        self.assertEqual(report["policy_bytes"], 3758)
        self.assertIsNot(public[0], public[3])
        proved, proof_report = self.reader.observe(names, "omitted")
        self.assertEqual(proved, public)
        self.assertEqual(proof_report["packet_bytes"], 714895)
        for r in proved:
            self.assertEqual(len(bytes.fromhex(r["record"])), 197)
            self.assertEqual(self.reader.observe([r["name"]])[0], [r])

    def test_only_read_requested_bank_and_policy(self):
        for file in (self.root / "public/packets").glob("*/*.gz"):
            file.write_bytes(b"corrupt")
        shutil.rmtree(self.root / "proof/packets/credit")
        records, report = self.reader.observe(["expire", "second"], "omitted")
        self.assertEqual([r["root"] for r in records], [ROOTS["expire"], ROOTS["second"]])
        self.assertEqual(report["packet_bytes"], 361177)
        with self.assertRaises(ValueError):
            self.reader.observe(["credit", "second"], "omitted")

    def test_plan_is_read_only_and_available_bytes_choose_route(self):
        packet = self.root / "public/packets/credit/public.json.gz"
        # Make public replay larger than the proof without touching either
        # statement. Planning considers file lengths, not a hardcoded preference.
        packet.write_bytes(packet.read_bytes() + bytes(360000))
        with patch.object(obs, "certified", side_effect=AssertionError("premature verification")):
            meta = self.reader.plan(["credit", "credit", "second"])
        self.assertEqual([item["mode"] for item in meta["banks"]], ["proof", "public"])
        self.assertEqual(meta["banks"][0]["names"], ["credit"])
        got, measured = self.reader.observe(["credit", "credit", "second"])
        self.assertEqual([item["root"] for item in got], [ROOTS["credit"]] * 2 + [ROOTS["second"]])
        self.assertEqual(meta["packet_bytes"], measured["packet_bytes"])

    def test_missing_public_and_missing_proof(self):
        shutil.rmtree(self.root / "public/packets/expire")
        (self.root / "proof/packets/credit/proof.bin").unlink()
        with self.assertRaises(ValueError):
            self.reader.observe(["credit"], "omitted")
        got, report = self.reader.observe(["credit", "second"])
        self.assertEqual([r["root"] for r in got], [ROOTS["credit"], ROOTS["second"]])
        self.assertEqual([row["mode"] for row in report["banks"]], ["public", "proof"])
        public = self.root / "public/packets/credit/public.json.gz"
        self.assertEqual(report["packet_bytes"], public.stat().st_size + 361177)

    def test_corrupt_second_bank_never_falls_back(self):
        bad = self.root / "public/packets/expire/public.json.gz"
        bad.write_bytes(b"broken")
        with patch.object(obs, "certified", wraps=obs.certified) as verify:
            with self.assertRaises(ValueError):
                self.reader.observe(["credit", "expire"])
            self.assertEqual(verify.call_count, 1)
        # The valid alternative was available, but was not selected on failure.
        self.assertEqual(self.reader.observe(["expire"], "omitted")[0][0]["root"], ROOTS["expire"])

    def test_certificate_and_proof_tampering(self):
        path = self.root / "proof/packets/credit/manifest.json"
        edge = json.loads(path.read_bytes())
        for field in ("block", "signature", "genesis", "parent_inner"):
            bad = {**edge, field: "00" * (len(edge[field]) // 2)}
            path.write_text(json.dumps(bad))
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.reader.observe(["credit"], "omitted")
        path.write_text(json.dumps(edge))
        shutil.copyfile(self.root / "proof/packets/expire/proof.bin", path.with_name("proof.bin"))
        with self.assertRaises(ValueError):
            self.reader.observe(["credit"], "omitted")

    def test_receiver_owned_enrollment_and_orders(self):
        trusted = self.root / "proof/trusted"
        orders = json.loads((trusted / "orders.json").read_bytes())
        orders["expire"]["payee"] = "ff" * 20
        (trusted / "orders.json").write_text(json.dumps(orders))
        with self.assertRaises(ValueError):
            obs.Reader(self.root, self.cert)
        external = obs.Reader(self.root, self.cert, trusted=self.root / "public/trusted")
        self.assertEqual(external.observe(["credit"])[0][0]["root"], ROOTS["credit"])
        (self.root / "public/registration.json").write_text("{}")
        with self.assertRaises(ValueError):
            external.observe(["credit"])

    def test_empty_unknown_or_bad_policy(self):
        for reads in [[], ["missing"], ["expire", "../credit"], [False], "credit"]:
            with self.subTest(reads=reads), self.assertRaises(ValueError):
                self.reader.observe(reads)
        with self.assertRaises(ValueError):
            self.reader.observe(["expire"], "trust")


if __name__ == "__main__":
    if len(sys.argv) == 3:
        os.environ["PUBLIC_AGENT_FIXTURES"], os.environ["PUBLIC_AGENT_CERT"] = sys.argv[1:]
        del sys.argv[1:]
    unittest.main()
