"""Use the Agave Python and the built Run10 verifiers.

Set RUN10_NATIVE, PUBLIC_AGENT_FIXTURES, RUN10_APPROVED, RETENTION_SELECT
to the four arguments of route_compare.py. Uses only local verifier processes.
"""
import gzip
import json
import os
import subprocess
import sys
import tempfile
import unittest
from contextlib import chdir
from pathlib import Path

if __package__:
    from . import route_compare as r
else:
    import route_compare as r

ENV = ("RUN10_NATIVE", "PUBLIC_AGENT_FIXTURES", "RUN10_APPROVED", "RETENTION_SELECT")


@unittest.skipUnless(all(os.getenv(k) for k in ENV), "requires Run10 route fixtures")
class RouteRetention(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        native, agent, approved, cls.selector = (Path(os.environ[k]).resolve() for k in ENV)
        cls.enterClassContext(chdir(r.evidence.AGAVE))
        cls.items = r.inventory(native, agent, approved)
        cls.query = r.Demand(("second", "credit", "expire", "credit"))
        cls.catalog = r.Catalog(cls.query, cls.items)
        cls.cuts = {"intact": set(), **{g: {g} for g in cls.items}}
        fixture = json.loads(gzip.decompress((r.evidence.AGAVE / "code-opening.json.gz").read_bytes()))
        cls.expected = tuple(fixture["results"][label]["checkpoint"]
                             for label in ("second", "fill", "expire", "fill"))

    def test_all_consumers_and_exact_budget(self):
        self.assertEqual(self.catalog.records, self.expected)
        self.assertEqual(len(self.catalog.routes), 8)
        warm = self.catalog.exercise(self.selector, self.cuts, warm=True)
        self.assertEqual(warm["routes"]["intact"], "history-compact")
        self.assertEqual(warm["routes"][r.ELF], "agent-public+public")
        self.assertEqual(warm["routes"][r.REG], "history-compact")
        self.assertEqual(warm["local_elf_bytes"], 2_382_344)
        self.assertEqual(warm["worst_transfer"], 20_364)
        with self.assertRaisesRegex(ValueError, "no surviving"):
            self.catalog.select(self.selector, self.cuts, warm=True, limit=20_363)
        cold = self.catalog.exercise(self.selector, self.cuts, warm=False)
        self.assertEqual(cold["routes"][r.REG], "history-full")
        self.assertEqual(cold["local_elf_bytes"], 0)
        self.assertEqual(cold["retained_bytes"],
                         len(self.items["history-full"][0]) + 20_364)
        self.assertLess(warm["retained_bytes"], cold["retained_bytes"])

    def test_pin_order_deployment_and_no_downgrade(self):
        kept = self.catalog.select(self.selector, self.cuts, warm=True)
        remaining = {g: self.items[g] for g in kept}
        for wrong in (r.Demand(self.query.names[::-1]), r.Demand(self.query.names, omitted=True)):
            with self.assertRaisesRegex(ValueError, "request changed"):
                r.resume(wrong, self.catalog.pin, remaining)
        for group in (r.ELF, "history-compact"):
            raw, = remaining[group]
            damaged = dict(remaining, **{group: (raw[:-1] + bytes([raw[-1] ^ 1]),)})
            with self.assertRaises(ValueError):
                r.resume(self.query, self.catalog.pin, damaged)
        with self.assertRaisesRegex(ValueError, "no surviving"):
            self.catalog.select(self.selector, {"all": set(self.items)}, warm=True)

    def test_registration_is_shared_and_proof_cannot_downgrade(self):
        payload = {k: v for k, v in self.cuts.items() if k not in (r.REG, r.ELF)}
        cold = self.catalog.exercise(self.selector, payload, warm=False)
        self.assertEqual(cold["retained_bytes"], 735_259)
        # The first requested record is an expiry, so the first mode is its bank.
        self.assertEqual(cold["routes"]["public-credit"], "agent-public+proof")
        self.assertEqual(cold["routes"]["public-expire"], "agent-proof+public")
        no_registration = {g: self.items[g] for g in cold["retained"] if g != r.REG}
        with self.assertRaisesRegex(ValueError, "no complete"):
            r.resume(self.query, self.catalog.pin, no_registration)
        only_proof = r.Catalog(r.Demand(self.query.names, omitted=True), self.items)
        self.assertEqual(only_proof.records, self.expected)
        self.assertEqual([item.name for item in only_proof.routes], ["agent-proof+proof"])
        with self.assertRaisesRegex(ValueError, "no surviving"):
            only_proof.select(self.selector, payload, warm=True)

    def test_fresh_reader_without_native_archive_or_elf(self):
        # Child gets only the selected surviving packet folder, order and pin.
        # It has local verifier software and trust inputs, no in-memory catalog.
        with tempfile.TemporaryDirectory() as work:
            packet = Path(work) / "retained"
            kept = self.catalog.select(self.selector, self.cuts, warm=True)
            r.save(packet, self.items, kept)
            self.assertFalse((packet / r.ELF).exists())
            self.assertFalse((packet / "history-full.gz").exists())
            result = subprocess.check_output(
                [sys.executable, "-B", r.__file__, "resume", packet, self.catalog.pin,
                 "--names", *self.query.names],
                text=True,
                env={k: v for k, v in os.environ.items() if k not in ENV},
            )
        observed = json.loads(result)
        self.assertEqual(observed["route"], "agent-public+public")
        self.assertEqual(tuple(observed["records"]), self.expected)
        effect = r.Turn("publish", "poster", needs=(*observed["facts"], "right"), loses=("right",))
        (plan,) = r.compile_plan(effect, held=observed["facts"])
        self.assertEqual(plan.missing, frozenset({"right"}))


if __name__ == "__main__":
    unittest.main()
