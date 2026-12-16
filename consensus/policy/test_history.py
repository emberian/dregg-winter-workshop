"""Controls for the historical reader. These synthetic histories check the reader only."""
import copy
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

if __package__:
    from . import history
else:
    import history


def state(window, *, mint=2, authority=1):
    return history.CONFIG.pack(
        b"DRGCONF5", bytes([authority])*32, bytes([mint])*32, bytes([3])*32, bytes([4])*32,
        100, 500, 100_000, window, 100_000, 1_000, 6, 252,
    ).hex()


def sample(window=22_000):
    return dict(program="aa"*32, instance="bb"*32,
                start=dict(slot=1_000, index=7, state=state(14_400)),
                updates=[dict(slot=25_000, index=8, state=state(window, authority=5)),
                         dict(slot=31_000, index=9, state=state(14_400))],
                through=65_000)


def control(doc):
    return history.verify(doc, *history.anchor(doc))


class HistoryTest(unittest.TestCase):
    def test_same_endpoint_opposite_decision(self):
        a, b = control(sample()), control(sample(14_400))
        self.assertEqual(a.start_pin, b.start_pin)
        self.assertEqual(a.end.row(), b.end.row())
        self.assertNotEqual(a.end_pin, b.end_pin)
        self.assertEqual((a.latest(10_000), a.deadline(10_000)), (31_000, 70_030))
        self.assertEqual((b.latest(10_000), b.deadline(10_000)), (24_400, 63_430))
        self.assertEqual((a.cutoff(), b.cutoff()), (3970, 11570))
        self.assertEqual((a.watermark(), b.watermark()), (57_400, 65_000))
        self.assertTrue(a.live(10_000))
        self.assertFalse(b.live(10_000))
        # A changed authority is legal. Its bytes still enter the commitment.
        changed = sample()
        changed["updates"][0]["state"] = state(22_000, authority=6)
        with self.assertRaisesRegex(ValueError, "end checkpoint"):
            history.verify(changed, a.start_pin, a.end_pin)

    def test_flat_and_segmented(self):
        whole = control(sample())
        first, tail = whole.split(8)
        middle, last = tail.split(9)
        self.assertEqual(first.join(middle).join(last), first.join(middle.join(last)))
        self.assertEqual(first.join(middle).join(last), whole)
        self.assertEqual(control(tail.document()), tail)
        fresh = history.verify(tail.document(), first.end_pin, whole.end_pin)
        self.assertEqual(first.join(fresh).deadline(10_000), whole.deadline(10_000))
        with self.assertRaisesRegex(ValueError, "disconnected"):
            first.join(last)
        # Equal state and update ordinal do not permit grafting an alternate history.
        _, foreign_last = control(sample(14_400)).split(9)
        with self.assertRaisesRegex(ValueError, "disconnected"):
            first.join(middle).join(foreign_last)

    def test_bounded_reduction_for_all_receipts(self):
        whole = control(sample())
        left, right = whole.split(8)
        middle, last = right.split(9)
        a, b, c = [s.reduce(whole.through) for s in (left, middle, last)]
        self.assertEqual(a.join(b).join(c), a.join(b.join(c)))
        self.assertEqual(a.join(b).join(c), whole.reduce(whole.through))
        self.assertEqual(a.join(b).join(c).watermark(), whole.watermark())
        with self.assertRaisesRegex(ValueError, "incomplete"):
            a.join(b).watermark()
        with self.assertRaisesRegex(ValueError, "different query"):
            a.join(middle.reduce(whole.through + 1))
        with self.assertRaisesRegex(ValueError, "disconnected"):
            a.join(c)

    def test_no_skips_or_extra_coverage(self):
        doc = sample()
        pins = history.anchor(doc)
        for edit in (lambda d: d.update(program="cc"*32),
                     lambda d: d.update(instance="dd"*32),
                     lambda d: d.update(through=65_001),
                     lambda d: d["updates"].pop(0),
                     lambda d: d["updates"].pop(),
                     lambda d: d["updates"].reverse(),
                     lambda d: d["updates"][0].update(index=7),
                     lambda d: d["updates"][1].update(slot=24_999),
                     lambda d: d["updates"][0].update(slot=True),
                     lambda d: d["start"].update(cursor="ee"*32)):
            changed = copy.deepcopy(doc)
            edit(changed)
            with self.assertRaises(ValueError):
                history.verify(changed, *pins)
        renumbered = sample()
        renumbered["updates"].pop(0)
        renumbered["updates"][0]["index"] = 8
        with self.assertRaisesRegex(ValueError, "end checkpoint"):
            history.verify(renumbered, *pins)

    def test_config_layout_and_bounds(self):
        for bad in [state(15), state(90_000), state(22_000, mint=9),
                    state(22_000, authority=0), state(22_000)[:-2],
                    state(22_000).upper(), "00"*174]:
            doc = sample()
            doc["updates"][0]["state"] = bad
            with self.assertRaises(ValueError):
                history.anchor(doc)

    def test_equal_slot_writes_and_skew(self):
        doc = sample()
        doc["updates"][1]["slot"] = 25_000
        doc["through"] = 64_030
        h = control(doc)
        self.assertEqual(h.latest(3000), 25_000)
        self.assertEqual(h.deadline(3000), h.through)
        self.assertTrue(h.live(3000))
        self.assertFalse(h.live(2999))
        self.assertEqual(h.latest(h.through+10), h.through)
        self.assertIsNone(h.latest(h.through+11))
        with self.assertRaisesRegex(ValueError, "future"):
            h.live(h.through+11)
        doc["through"] += 1
        self.assertFalse(control(doc).live(3000))

    def test_cutoff_agrees_with_latest_across_irregular_histories(self):
        for slots in [(1_000, 1_000), (25_970, 25_970), (25_000, 31_000), (61_000, 65_000)]:
            for window in (16, 14_400, 22_000, 54_970):
                doc = sample(window)
                for row, slot in zip(doc["updates"], slots):
                    row["slot"] = slot
                h = control(doc)
                cutoff = h.cutoff()
                watermark = h.watermark()
                for issued in [*range(0, 65_011, 517), max(0, cutoff-1), cutoff, 65_010]:
                    deadline = h.deadline(issued)
                    self.assertEqual(h.live(issued), deadline is not None and h.through <= deadline)
                    self.assertEqual(watermark - issued <= history.DEFAULT_RETAIN,
                                     h.live(issued) or h.through - issued <= history.DEFAULT_RETAIN)

    def test_incomplete_lookback_and_overflow(self):
        h = control(dict(sample(), through=31_001))
        self.assertEqual(h.deadline(10_000), 70_030)
        with self.assertRaisesRegex(ValueError, "incomplete"):
            h.live(10_000)
        h = control(dict(sample(), through=history.MAX))
        self.assertEqual(h.deadline(history.MAX), history.MAX)
        self.assertEqual(h.latest(history.MAX), history.MAX)
        self.assertEqual(h.watermark(), history.MAX)
        self.assertTrue(h.live(history.MAX))
        with self.assertRaises(ValueError):
            h.latest(history.MAX + 1)

    def test_fresh_process(self):
        doc = sample()
        cmd = [sys.executable, "-B", history.__file__]
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "history.json"
            cmd.extend([path, *history.anchor(doc), "10000"])
            path.write_text(json.dumps(doc))
            reply = json.loads(subprocess.check_output(cmd))
            self.assertEqual(reply["deadline"], 70_030)
            self.assertTrue(reply["live"])
            for altered in [json.dumps(sample(14_400)),
                            '{"through":65000,' + json.dumps(doc)[1:]]:
                path.write_text(altered)
                result = subprocess.run(cmd, capture_output=True)
                self.assertEqual(result.returncode, 2)
                self.assertFalse(result.stdout)

    @unittest.skipUnless(os.getenv("POLICY_LEAN"), "set POLICY_LEAN to the native PolicyHistory CLI")
    def test_lean(self):
        for w in [14_400, 22_000]:
            h = control(sample(w))
            args = [f"{a}:{b}:{window}" for a, b, window in h.intervals]
            for query, expected in [(10_000, h.latest(10_000)), (65_011, None),
                                    ("cutoff", h.cutoff())]:
                cmd = [os.environ["POLICY_LEAN"], str(query)]
                if query == "cutoff":
                    cmd.append(str(h.through))
                reply = subprocess.check_output([*cmd, *args], text=True).strip()
                self.assertEqual(reply, "none" if expected is None else str(expected))


if __name__ == "__main__":
    unittest.main()
