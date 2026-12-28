# SPDX-License-Identifier: AGPL-3.0-or-later
import json
import unittest

from observer import Traffic, receipt, summarize, wallet


class Observer(unittest.TestCase):
    vault = bytes([0xab]) * 32
    body = '{"until":"7","memo":"snow 雪"}'.encode()
    key = "dabcdd0de9f6f14d0a2aaea420cccdcd7221ba1051739980688053968da37308"

    def setUp(self):
        self.tap = Traffic(self.vault)
        self.events = []

    def send(self, start, end=None, status=0, reply=None, poll=False, body=None):
        path = "/swap/status" if poll else "/swap"
        query = json.dumps({"receipt": self.key}).encode() if poll else self.body
        req = self.tap.begin(path, body or query, start)
        self.events.append(dict(req, person=0))
        if end is not None:
            r = self.tap.finish(req["request"], status, json.dumps(reply).encode(), end)
            self.events.append(dict(r, person=0))
            return r["kind"]

    def test_receipt_then_resting_then_filled(self):
        # The runtime's UTF-8 wire vector. Different whitespace changes the id.
        self.assertEqual(receipt(self.vault, self.body), self.key)
        self.assertNotEqual(receipt(self.vault, self.body + b" "), self.key)
        self.send(1, 1.25, 429, {"error": "swap queue busy"})
        self.send(3, 3.5, 202, {"pending": {"receipt": self.key, "state": "received"}})
        inc = dict(state="included", seq="8", receipt=self.key, ok={"waits": True})
        self.send(4, 5, 200, inc, poll=True)
        inc.update(seq="9", ok={"money": "a" * 64, "goods": "b" * 64})
        self.send(6, 7, 200, inc, poll=True)
        summary = summarize({0: None}, self.events, [{"t": 4, "l1_seq": 8}, {"t": 10, "l1_seq": 9}])
        self.assertEqual(summary["distinct_orders"], 1)
        self.assertEqual(summary["inclusion_results"], {"resting": 1})
        self.assertEqual(summary["seconds"]["first_answer"]["median"], .25)
        self.assertEqual(summary["seconds"]["submit_202"]["median"], .5)
        self.assertEqual(summary["seconds"]["first_inclusion"]["median"], 4)
        self.assertEqual(summary["seconds"]["first_cursor_passage"]["median"], 9)
        self.assertEqual(summary["pairs"], {"unconfirmed/unconfirmed": 1})
        self.assertNotIn(self.key, json.dumps(self.events))

    def test_bad_receipts(self):
        bad = dict(state="included", seq="1", receipt=self.key, ok={"waits": True})
        for patch in ({"receipt": "0" * 64}, {"error": "bad"}, {"pending": {}},
                      {"ok": {"money": "bad", "goods": "bad"}}, {"seq": str(2**64)}):
            self.assertEqual(self.send(0, 1, 200, {**bad, **patch}), "unbound")
        self.assertEqual(self.send(0, 1, 202, {"pending": {"receipt": "0" * 64, "state": "received"}}), "unbound")
        self.assertEqual(self.send(0, 1, 202, {"pending": {"receipt": self.key, "state": "unknown"}}), "unknown")
        self.assertEqual(self.send(1, 2, 400, dict(state="rejected", receipt=self.key, error="it may have run")), "unbound")
        self.assertEqual(self.send(2, 3, 400, dict(state="rejected", receipt=self.key, error="no room")), "rejected")
        self.assertEqual(summarize({0: None}, self.events, [])["observed_inclusions"], 0)

    def test_censored(self):
        self.send(1, 7, 0)
        self.send(8)
        s = summarize({0: None, 1: None}, self.events, [])
        self.assertEqual((s["planned"], s["submitted"], s["no_answer"]), (2, 1, 1))
        self.assertEqual(s["seconds"]["first_answer"]["n"], 0)
        self.assertEqual(s["replies"]["submit"]["in_flight"], 1)
        with self.assertRaises(ValueError):
            summarize({0: None}, self.events * 2, [])

    def test_paid_and_returned(self):
        for other in ("refunded", "renewed"):
            marker = f"  15s private orders buyer_paid: buy paid, sell {other}. L1 checked through batch 12"
            v = dict(left_out=[], batches_settled=13, flow_outcome="buyer_paid",
                     flow_orders=dict(buy=dict(outcome="paid"), sell=dict(outcome=other), settled_through=12))
            evidence = wallet([marker, json.dumps(v)])
            counts = summarize({0: evidence}, [], [])
            self.assertEqual(counts["legs"]["buy"], {"paid": 1})
            self.assertEqual(counts["legs"]["sell"], {other: 1})
            for patch in ({"batches_settled": 12}, {"left_out": ["orders"]}, {"flow_outcome": "both_paid"}):
                self.assertIsNone(wallet([marker, json.dumps({**v, **patch})]))
            self.assertIsNone(wallet([marker]))
            self.assertIsNone(wallet([json.dumps(v)]))
        self.assertIsNone(wallet(["  10s crossing FlowCurveOrders cleared in batch 6", '{"left_out":[]}']))


if __name__ == "__main__":
    unittest.main()
