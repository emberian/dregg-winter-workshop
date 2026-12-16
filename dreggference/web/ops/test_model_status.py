import json
import tempfile
import unittest
from pathlib import Path
from model_status import MODEL, ROOT, Model, heartbeat


class StatusTests(unittest.TestCase):
    def test_public_projection(self):
        with tempfile.TemporaryDirectory() as folder:
            p = Path(folder) / "session.json"
            self.assertEqual(heartbeat(p, 100), {})
            report = dict(model=MODEL, model_commitment=ROOT, phase="proving",
                          ready=False, verified_ticks=2, max_ticks=4, updated_unix_s=100)
            p.write_text(json.dumps(dict(report, prompt="private")))
            self.assertEqual(heartbeat(p, 160), report)
            self.assertEqual(heartbeat(p, 161), {})
            waiting = {**report, "phase": "awaiting_ack"}
            p.write_text(json.dumps(waiting))
            self.assertEqual(heartbeat(p, 101), waiting)
            self.assertEqual(heartbeat(p, 99), {})
            self.assertFalse(Model(p).present())
            for change in (dict(ready=True), dict(verified_ticks=True), dict(max_ticks=17),
                           dict(model_commitment="wrong"), dict(prompt="x"*4096)):
                p.write_text(json.dumps({**report, **change}))
                self.assertEqual(heartbeat(p, 100), {})


if __name__ == "__main__":
    unittest.main()
