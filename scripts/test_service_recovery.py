"""Offline controls for the service recovery runner, with no prover or RPC."""
import os
from pathlib import Path
import runpy
import subprocess
import tempfile
import time
import unittest

runner = runpy.run_path(str(Path(__file__).with_name("check-service-recovery.py")))


class RunnerTest(unittest.TestCase):
    def test_seconds(self):
        for time_text, expected in [("12ns", 12e-9), ("150µs", 0.00015),
                                    ("2.4ms", 0.0024), ("1.5s", 1.5)]:
            self.assertAlmostEqual(runner["seconds"](time_text), expected)

    @unittest.skipUnless(os.name == "posix", "uses process groups")
    def test_timeout_releases_child_lock(self):
        import fcntl
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(tmp) / "fake-controller"
            lock = Path(tmp) / "worker"
            script.write_text("""#!/usr/bin/env python3
import fcntl, os, time
if os.fork() == 0:
    with open(os.environ['TEST_LOCK'], 'w') as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        f.write('held')
        f.flush()
        time.sleep(8)
else:
    time.sleep(8)
""")
            script.chmod(0o700)
            with self.assertRaises(subprocess.TimeoutExpired):
                runner["capture"](script, dict(os.environ, TEST_LOCK=str(lock)), 1)
            self.assertEqual(lock.read_text(), "held")
            deadline = time.monotonic() + 2
            with lock.open("r") as stream:
                while True:
                    try:
                        fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
                        break
                    except BlockingIOError:
                        if time.monotonic() > deadline:
                            self.fail("worker still retained its lock")
                        time.sleep(.02)


if __name__ == "__main__":
    unittest.main()
