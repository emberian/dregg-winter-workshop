# SPDX-License-Identifier: AGPL-3.0-or-later
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from measure import EXPIRED, measure
from observer import Traffic, receipt


class Trial(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory(dir=".")
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)

    def write_rows(self, name, rows):
        (self.root / name).write_text("".join(json.dumps(v) + "\n" for v in rows))

    def test_expiry_and_cutoffs_are_in_denominator(self):
        self.write_rows("people.jsonl", [dict(person=i, rc=rc) for i, rc in enumerate([1, 124, 0])])
        p = self.root / "p0"
        p.mkdir()
        (p / "error").write_text(EXPIRED)
        out = measure(self.root, 4)
        self.assertEqual(out["no_post"], 4)
        self.assertEqual(out["journeys"], {"expired_before_submit": 1, "cutoff": 1,
                                           "no_openings": 1, "no_record": 1})
        self.assertEqual(out["no_answer"], 0)
        self.assertEqual(out["legs"]["sell"], {"unconfirmed": 4})
        self.write_rows("people.jsonl", [dict(person=0, rc=0)] * 2)
        with self.assertRaises(ValueError):
            measure(self.root, 4)

    def test_busy_retry_and_poll_go_to_one_order(self):
        vault, body = bytes(32), b"same bytes"
        key = receipt(vault, body)
        poll = json.dumps(dict(receipt=key)).encode()
        tap = Traffic(vault)
        events = []
        for t, path, data, code, reply in (
                (1, "/swap", body, 429, {}),
                (4, "/swap", body, 202, dict(pending=dict(state="received", receipt=key))),
                (6, "/swap/status", poll, 202, dict(pending=dict(state="received", receipt=key))),
                (8, "/swap/status", poll, 200, dict(receipt=key, state="included", seq="3", ok=dict(waits=True))),
                (10, "/swap", b"different", 202, dict(pending=dict(state="received", receipt=key)))):
            request = tap.begin(path, data, t)
            events.append(dict(request, person=0))
            response = tap.finish(request["request"], code, json.dumps(reply).encode(), t + .5)
            events.append(dict(response, person=0))
        events.append(dict(tap.begin("/swap", b"no answer", 8), person=1))
        # Include an unanswered request and unordered flushes.
        self.write_rows("events.jsonl", reversed(events))
        self.write_rows("status.jsonl", [dict(t=3, n="producer", l1_seq=5),
                                         dict(t=4, n="sequencer", l1_seq=3),
                                         dict(t=7, n="sequencer", l1_seq=4)])
        out = measure(self.root, 2)
        self.assertNotIn(key, json.dumps(out))
        self.assertEqual(out["no_answer"], 1)
        self.assertEqual(out["seconds"]["submit_202"]["n"], 2)
        life = out["lifecycle"]
        self.assertEqual((life["received_orders"], life["received_people"]), (1, 1))
        self.assertEqual(life["seconds"]["received_to_inclusion"]["median"], 4)
        self.assertEqual(life["seconds"]["person_first_post_to_received"]["median"], 3.5)
        self.assertEqual(life["seconds"]["cursor_minus_inclusion"]["median"], -1.5)
        self.assertEqual(out["seconds"]["first_cursor_passage"]["median"], 6)
        self.assertEqual(out["pairs"], {"unconfirmed/unconfirmed": 2})


if __name__ == "__main__":
    unittest.main()
