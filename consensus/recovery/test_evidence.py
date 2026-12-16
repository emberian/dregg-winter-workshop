"""Run from consensus/agave with the Agave Python and frozen-cert.

Set PUBLIC_AGENT_FIXTURES to the private output of scripts/check-public-agent
(its evidence/ directory) to include the independent proof and public readers.
"""

import gzip
import json
import os
import shutil
import tempfile
import unittest
from contextlib import chdir
from pathlib import Path

if __package__:
    from . import evidence as e
    from .plan import Turn, compile_plan, seq
else:
    import evidence as e
    from plan import Turn, compile_plan, seq


@unittest.skipUnless(
    (e.AGAVE / "target/debug/frozen-cert").is_file(), "build frozen-cert"
)
class RecoveryEvidence(unittest.TestCase):
    def setUp(self):
        self.agent = Path(os.getenv("PUBLIC_AGENT_FIXTURES", ".")).resolve()
        self.enterContext(chdir(e.AGAVE))
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.archive = Path(temp.name) / "packets"

    def test_approval_lost_then_archive_pruned(self):
        e.prepare(self.archive)
        approved = self.archive.parent / "local-approved.so"
        # In the control we provision once from the local capture and
        # independently check the digest against the receiver's policy.
        history, _ = e._receiver()
        pins = json.loads((history.compact.HERE / "pins.json").read_text())
        fixture = json.loads(
            gzip.decompress((e.AGAVE / "code-opening.json.gz").read_bytes())
        )
        approved.write_bytes(
            next(
                bytes.fromhex(data)[45:]
                for data in fixture["blobs"].values()
                if history.compact.h(bytes.fromhex(data)[45:]).hex()
                == pins["anchor"]["elf"]
            )
        )
        names = ("second", "credit", "expire", "credit")

        def read(**kw):
            facts = e.recover(self.archive, approved=approved, requests=names, **kw)
            self.assertEqual(facts["facts"], e.expected_facts(names))
            self.assertEqual(facts["records"][1], facts["records"][3])
            self.assertEqual(
                facts["records"][1], fixture["results"]["fill"]["checkpoint"]
            )
            self.assertEqual(facts["transfer_bytes"], facts["evidence_bytes"])
            return facts

        warm = read()
        self.assertEqual(warm["route"], "history-compact")
        self.assertEqual(warm["setup_bytes"], approved.stat().st_size)
        self.assertEqual(read(budget=warm["transfer_bytes"]), warm)
        with self.assertRaisesRegex(ValueError, "budget"):
            read(budget=warm["transfer_bytes"] - 1)
        (self.archive / "history-compact.gz").unlink()
        self.assertEqual(read()["route"], "compact")
        approved.write_bytes(b"wrong deployment")
        with self.assertRaisesRegex(ValueError, "local ELF"):
            read()
        approved.unlink()
        cold = read()
        self.assertEqual(cold["route"], "history-full")
        self.assertEqual(cold["setup_bytes"], 0)
        (self.archive / "history-full.gz").unlink()
        self.assertEqual(read()["route"], "full")
        (self.archive / "full.gz").unlink()
        with self.assertRaisesRegex(ValueError, "complete evidence"):
            read()

    def test_proof_obligation_is_not_a_spend_right(self):
        e.prepare(self.archive)
        (fact,) = e.expected_facts(["credit"])
        single = Turn(
            "settle", "operator", fee=1, needs=(fact, "right"), loses=("right",)
        )

        def admitted(plan, held):
            (strategy,) = compile_plan(plan, held=held)
            return strategy.fits({"operator": 20})

        result = e.recover(self.archive, requests=["credit", "credit"])
        self.assertFalse(admitted(single, result["facts"]))
        expiry = e.recover(self.archive, requests=["expire"])
        self.assertFalse(admitted(single, [*expiry["facts"], "right"]))
        self.assertFalse(admitted(single, ["right"]))
        self.assertTrue(admitted(single, [*result["facts"], "right"]))
        self.assertFalse(admitted(seq(single, single), [*result["facts"], "right"]))
        with self.assertRaisesRegex(ValueError, "complete evidence"):
            e.recover(self.archive, omitted=True)

    def test_corrupt_selected_evidence_no_downgrade(self):
        e.prepare(self.archive)
        path = self.archive / "history-full.gz"
        path.write_bytes(path.read_bytes()[:-8])
        with self.assertRaises(ValueError):
            e.recover(self.archive)
        for bad in ([], ["credit", "other"], "credit"):
            with self.assertRaises(ValueError):
                e.recover(self.archive, requests=bad)

    @unittest.skipUnless(
        os.getenv("PUBLIC_AGENT_FIXTURES"), "set PUBLIC_AGENT_FIXTURES"
    )
    def test_public_proof_and_partial_archive(self):
        shutil.copytree(self.agent, self.archive)
        for route in ("public", "proof"):
            # Keep receiver policy independent from what the archive provides.
            shutil.rmtree(self.archive / route / "trusted")
        # With an intact cold native bundle, choose the cheaper agent.
        e.prepare(self.archive)
        public = e.recover(self.archive)
        for native in self.archive.glob("*.gz"):
            native.unlink()
        proof = e.recover(self.archive, omitted=True)
        self.assertEqual(public["route"], "agent-public+public")
        self.assertEqual(proof["route"], "agent-proof+proof")
        self.assertEqual(proof["facts"], public["facts"])
        self.assertEqual(proof["records"], public["records"])
        self.assertEqual(
            public["transfer_bytes"], public["evidence_bytes"] + public["setup_bytes"]
        )
        self.assertLess(public["transfer_bytes"], proof["transfer_bytes"])
        shutil.rmtree(self.archive / "public/packets/credit")
        mixed = e.recover(self.archive)
        self.assertEqual(mixed["route"], "agent-proof+public")
        self.assertEqual(mixed["records"], public["records"])
        shutil.rmtree(self.archive / "proof/packets/credit")
        with self.assertRaisesRegex(ValueError, "complete evidence"):
            e.recover(self.archive)
        names = ["second", "expire", "second"]
        partial = e.recover(self.archive, requests=names)
        self.assertEqual(partial["facts"], e.expected_facts(names))
        self.assertEqual(partial["route"], "agent-public")
        self.assertLess(partial["transfer_bytes"], public["transfer_bytes"])


if __name__ == "__main__":
    unittest.main()
