"""Out-of-order evidence checks against the synchronous, certified trace."""

import json
import os
import sqlite3
import tempfile
import unittest
from contextlib import closing
from copy import deepcopy
from itertools import permutations
from pathlib import Path

if __package__:
    from . import agent, chain, experiment, observations, publication, watch
else:
    import agent
    import chain
    import experiment
    import observations
    import publication
    import watch


class DeliveryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if "PUBLIC_AGENT_FIXTURES" not in os.environ:
            raise unittest.SkipTest("set PUBLIC_AGENT_FIXTURES")
        cls.source = Path(os.environ["PUBLIC_AGENT_FIXTURES"])
        cls.cert = Path(os.environ["PUBLIC_AGENT_CERT"])
        cls.packets = chain.packets()
        cls.reader = observations.Reader(cls.source, cls.cert)
        cls.final, cls.records, _ = experiment.replay(cls.packets, cls.source, cls.cert, "public")
        cls.nine = watch.initial()
        for item in cls.packets[:7]:
            cls.nine, _ = watch.tick(cls.nine, publication.digest(cls.nine), item, cls.cert)

    def step(self, raw, event):
        if event > 0:
            return watch.tick(raw, publication.digest(raw), self.packets[event - 3], self.cert)
        return watch.resolve(raw, publication.digest(raw), -event, self.reader)

    def test_all_legal_interleavings(self):
        # The first seven clock packets have no associated bank jobs.
        heads = {}
        schedules = 0
        for order in permutations([10, 11, 12, 13, -10, -12]):
            if [x for x in order if x > 0] != [10, 11, 12, 13]:
                continue
            if any(order.index(-s) < order.index(s) for s in watch.SLOTS):
                continue
            schedules += 1
            raw = self.nine
            visible, committed = {}, []
            for event in order:
                raw, result = self.step(raw, event)
                for answer in result["available"]:
                    i = answer["id"]
                    self.assertNotIn(i, visible)
                    self.assertLessEqual(answer["released"], result["slot"])
                    self.assertEqual(answer, self.records[i])
                    visible[i] = answer
                committed.extend(result["committed"])
                self.assertEqual(committed, list(range(result["prefix"])))
                # At identical clock + known facts every arrival order agrees.
                key = (result["slot"], tuple(result["pending"]))
                self.assertEqual(heads.setdefault(key, raw), raw)
            self.assertEqual(len(visible), len(self.records))
            self.assertEqual(agent.encode(json.loads(raw)["state"]), self.final)
            self.assertEqual(result["ordered_pin"], publication.digest(self.final))
        self.assertEqual(schedules, 10)

    def test_early_duplicate_foreign_and_invalid_proposals(self):
        with self.assertRaisesRegex(ValueError, "not pending"):
            self.step(self.nine, -12)
        raw, _ = self.step(self.nine, 10)
        for event in [11, 12, 13, -12]:
            raw, result = self.step(raw, event)
        self.assertEqual(result["pending"], [10])
        self.assertEqual(len(result["available"]), 10)
        with self.assertRaisesRegex(ValueError, "not pending"):
            self.step(raw, -12)
        with self.assertRaisesRegex(ValueError, "wrong delivery"):
            watch.restore(raw, publication.digest(self.nine))
        fact, _ = self.reader.observe(["expire"])

        class Foreign:
            def observe(self, names, policy):
                return [dict(fact[0], name="credit")], {}

        with self.assertRaisesRegex(ValueError, "wrong historical bank"):
            watch.resolve(raw, publication.digest(raw), 10, Foreign())
        corrupted = json.loads(raw)
        del corrupted["state"]["later"]["5"]
        invalid = agent.encode(corrupted)
        with self.assertRaisesRegex(ValueError, "missing or surplus"):
            watch.restore(invalid, publication.digest(invalid))

    def test_clock_and_resolution_race_then_rebase(self):
        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "head"
            raw = watch.initial()
            publication.initialize(db, watch.SCOPE, raw)
            for packet in self.packets[:8]:
                raw, _result = watch.publish(
                    db,
                    raw,
                    publication.digest(raw),
                    lambda r, p, signed=packet: watch.tick(r, p, signed, self.cert),
                )
            prior = publication.digest(raw)

            def release(r, p):
                return watch.resolve(r, p, 10, self.reader)

            def clock(r, p):
                return watch.tick(r, p, self.packets[8], self.cert)

            new, _ = watch.publish(db, raw, prior, clock)
            with self.assertRaisesRegex(ValueError, "stale delivery"):
                watch.publish(db, raw, prior, release)
            head, report = watch.publish(db, new, publication.digest(new), release)
            self.assertEqual(len(report["available"]), 4)
            repeated, retry = watch.publish(db, new, publication.digest(new), release)
            self.assertEqual(head, repeated)
            self.assertEqual(
                (retry["status"], retry["available"], retry["committed"]), ("retry", [], [])
            )
            self.assertEqual(publication.read(db, watch.SCOPE), (10, publication.digest(head), head))

    def test_stale_cli_head_is_neither_closed_nor_exported(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            exe = Path(watch.__file__).resolve()
            db = directory / "head"
            prior = watch.initial()
            publication.initialize(db, watch.SCOPE, prior)
            for item in self.packets[:7]:
                prior, _ = watch.publish(
                    db,
                    prior,
                    publication.digest(prior),
                    lambda r, p, signed=item: watch.tick(r, p, signed, self.cert),
                )
            old = experiment.write(directory / "old", prior)
            args = ("--before", old, "--pin", publication.digest(prior), "--out", directory / "closed")
            pending, _ = watch.publish(
                db,
                prior,
                publication.digest(prior),
                lambda r, p: watch.tick(r, p, self.packets[7], self.cert),
            )
            experiment.worker(tmp, "close", *args, "--db", db, executable=exe, refuse=True)
            self.assertFalse((directory / "closed").exists())
            historic = experiment.worker(tmp, "close", *args, executable=exe)
            self.assertEqual((historic["slot"], historic["checked_against_store"]), (9, False))
            # Slot 11 wins the race. An otherwise valid credit resolution
            # from slot 10 cannot export or report an uncommitted result.
            current, _ = watch.publish(
                db,
                pending,
                publication.digest(pending),
                lambda r, p: watch.tick(r, p, self.packets[8], self.cert),
            )
            candidate = directory / "orphan"
            experiment.worker(
                tmp,
                "resolve",
                "--db",
                db,
                "--before",
                experiment.write(old, pending),
                "--pin",
                publication.digest(pending),
                "--slot",
                10,
                "--out",
                candidate,
                "--cert",
                self.cert,
                "--evidence",
                self.source,
                "--trusted",
                self.source / "proof/trusted",
                executable=exe,
                refuse=True,
            )
            self.assertFalse(candidate.exists())
            self.assertEqual(publication.read(db, watch.SCOPE)[2], current)

    def test_reply_archive_is_atomic_and_checked(self):
        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "head"
            raw = watch.initial()
            publication.initialize(db, watch.SCOPE, raw)
            for packet in self.packets[:8]:
                raw, _ = watch.publish(
                    db,
                    raw,
                    publication.digest(raw),
                    lambda r, p, signed=packet: watch.tick(r, p, signed, self.cert),
                )
            prior = publication.digest(raw)

            def resolve(r, p):
                return watch.resolve(r, p, 10, self.reader)

            new, info = watch.publish(db, raw, prior, resolve)
            self.assertEqual(watch.recover(db, new, info["pin"]), self.records[:3])
            with self.assertRaisesRegex(ValueError, "stale archive"):
                watch.recover(db, raw, prior)
            # An insert which fails after its first sibling must leave
            # neither a partial reply nor an advanced head.
            with self.assertRaises(sqlite3.IntegrityError):
                publication.publish(
                    db,
                    watch.SCOPE,
                    9,
                    info["pin"],
                    b"bad",
                    replies_by_id={3: b"partial", 2: b"duplicate"},
                )
            self.assertEqual(publication.read(db, watch.SCOPE), (9, info["pin"], new))
            self.assertEqual(watch.recover(db, new, info["pin"]), self.records[:3])
            with closing(sqlite3.connect(db)) as conn:
                conn.execute("UPDATE replies SET record=? WHERE id=1", (agent.encode(self.records[0]),))
                conn.commit()
            with self.assertRaises(ValueError):
                watch.recover(db, new, info["pin"])
            with self.assertRaisesRegex(ValueError, "inconsistent reply"):
                watch.publish(db, raw, prior, resolve)

    def test_pending_anchor_and_no_publication_on_failed_resolution(self):
        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "head"
            raw = watch.initial()
            publication.initialize(db, watch.SCOPE, raw)
            for packet in self.packets[:10]:
                raw, _ = watch.publish(
                    db,
                    raw,
                    publication.digest(raw),
                    lambda r, p, signed=packet: watch.tick(r, p, signed, self.cert),
                )
            before = publication.read(db, watch.SCOPE)
            missing = observations.Reader(Path(tmp), self.cert, trusted=self.source / "proof/trusted")
            with self.assertRaises(ValueError):
                watch.publish(
                    db, raw, publication.digest(raw), lambda r, p: watch.resolve(r, p, 10, missing)
                )
            self.assertEqual(before, publication.read(db, watch.SCOPE))
            # Manifest and signing identity are genuine. Wrong staged bank is fatal.
            bad = deepcopy(json.loads(raw))
            bad["pending"]["12"]["bank"] = "01" * 32
            bad = agent.encode(bad)
            with self.assertRaisesRegex(ValueError, "wrong historical bank"):
                watch.resolve(bad, publication.digest(bad), 12, self.reader)


if __name__ == "__main__":
    unittest.main()
