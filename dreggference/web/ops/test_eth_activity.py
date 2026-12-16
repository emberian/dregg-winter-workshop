import json
import os
import tempfile
import time
from io import BytesIO
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch

from eth_activity import describe, COLLECT, REFUND, OPEN, SPEND
from gateway import Handler


class PublicActivity(TestCase):
    def test_values(self):
        contracts = dict(escrow="e", vault="v", verifier="r")
        def call(to, topic, *values):
            row = dict(to=to)
            event = dict(address="e" if to == "e" else "v", topics=[topic, "channel"],
                         removed=False, data="0x" + "".join(f"{x:064x}" for x in values))
            row["name"] = describe(row, contracts, [event])
            return row
        self.assertEqual(call("r", SPEND, 0, 0), dict(to="r", name="Transfer"))
        self.assertEqual(call("r", SPEND, 50, 123)["paid_wei"], "50")
        self.assertEqual(call("e", OPEN, 8, 123),
                         dict(to="e", name="Open lease", ticks=8, channel="channel"))
        self.assertEqual(call("e", COLLECT, 4, 4 * 10**12),
                         dict(to="e", name="Collect", ticks=4, paid_wei="4000000000000", channel="channel"))
        self.assertEqual(call("e", REFUND, 3)["paid_wei"], "3")
        self.assertRaises(ValueError, call, "e", COLLECT, 1)

    def test_feed(self):
        h = object.__new__(Handler)
        h.command, h.path = "GET", "/v1/eth/activity?ignored"
        h.request_version, h.requestline = "HTTP/1.1", "GET /v1/eth/activity HTTP/1.1"
        with tempfile.TemporaryDirectory() as d, patch("gateway.ETH_ACTIVITY", Path(d) / "feed.json") as path:
            def status():
                h.wfile = BytesIO()
                h.do_GET()
                return int(h.wfile.getvalue().split()[1])
            self.assertEqual(status(), 503)
            path.write_text(json.dumps({"transactions": []}))
            self.assertEqual(status(), 200)
            self.assertIn(b"Cache-Control: no-store", h.wfile.getvalue())
            os.utime(path, (time.time()-240,) * 2)
            self.assertEqual(status(), 503)
