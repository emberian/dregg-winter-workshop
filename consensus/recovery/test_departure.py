"""Replay and perturb the recorded private Agave departure without signing."""
import json
import os
from pathlib import Path
import unittest

if __package__:
    from . import departure as d
else:
    import departure as d


@unittest.skipUnless(os.environ.get("DEPARTURE_COMPILER"), "build the native Lean selectors")
class Departure(unittest.TestCase):
    def setUp(self):
        self.inputs = json.loads(Path(__file__).with_name("paired.json").read_bytes())

    def test_exact_delay_and_cash_cuts(self):
        launch = d.forecast(*self.inputs)
        self.assertEqual(launch["slack"], 23)
        self.assertEqual(launch["reservation_gap"], 1177240)
        self.assertEqual(launch["reversed_split_idle"], 1177240)
        self.assertTrue(d.forecast(*self.inputs, delay=23)["ordered"]["accepted"])
        blocked = d.forecast(*self.inputs, delay=24, other=1)["ordered"]
        self.assertEqual((blocked["accepted"], blocked["extra_cash"], blocked["extra_slots"]),
                         (False, 1, 1))
        self.assertEqual(blocked["witness"], self.inputs[4][1][0])
        self.assertEqual(d.forecast(*self.inputs, latency=3)["slack"], -16)

    def test_late_or_contested_plan_refused(self):
        self.inputs[-1] -= 1
        with self.assertRaisesRegex(ValueError, "reservation balance"):
            d.decide(*self.inputs)
        self.inputs[-1] += 1
        with self.assertRaisesRegex(ValueError, "feasible"):
            d.decide(*self.inputs, latency=3)

    def test_colliding_actions_and_lost_reply(self):
        code, answer = d.invoke("message", "1", "0:1", "1:1")
        self.assertEqual((code, json.loads(answer)["histories"]), (1, [0, 1]))
        # No new signing is permitted. Missing and landed submissions can
        # use the same exact-reconciliation action with the same retained wire.
        code, answer = d.invoke("message", "1,2,9", "0,2:0,1,0", "1,2:0,1,1", "3:0,0,2")
        table = json.loads(answer)
        self.assertEqual((code, table["fields"]), (0, [1]))
        self.assertEqual({tuple(c["view"]): c["action"] for c in table["cells"]},
                         {(1,): 2, (0,): 3})
