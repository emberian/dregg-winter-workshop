"""Copy failure controls using framing fixtures, without a prover."""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

SCRIPT = Path(__file__).with_name("replicate-service-archive.py")
replicate = runpy.run_path(str(SCRIPT))["replicate"]
MAGIC = b"DRGAUD01"


def record(payload=b"X", length=None):
    body = b"DRGRPLY2" + payload
    n = length if length is not None else len(body)
    return bytes(64) + n.to_bytes(4, "little") + body


class Replicas(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.store = Path(tmp.name) / "replicas"
        self.store.mkdir(mode=0o700)
        self.src = self.store.parent / "responses"
        self.write(MAGIC + record() + record(b"z" * 900))

    def write(self, data):
        self.src.write_bytes(data)
        self.src.chmod(0o600)
        self.digest = hashlib.sha256(data).hexdigest()
        self.final = self.store / (self.digest + ".drgaud")
        self.part = self.store / ("." + self.digest + ".partial")

    def call(self, *args, verify=False, code=0, digest=None):
        command = [sys.executable, "-B", str(SCRIPT),
                   "--verify-only" if verify else str(self.src),
                   str(self.store), "--sha256", "-", *args]
        proc = subprocess.run(command, input=(digest or self.digest) + "\n",
                              capture_output=True, text=True, timeout=8)
        self.assertEqual(proc.returncode, code, proc.stderr + proc.stdout)
        self.assertNotIn(self.digest, proc.stdout + proc.stderr)
        if code in (0, 3):
            return json.loads(proc.stdout)

    @unittest.skipUnless(os.environ.get("DREGG_TEST_ARCHIVE"),
                         "optional service_network synthetic export")
    def test_worker_export(self):
        # Supply DREGG_TEST_SHA256 separately from service_network stdout.
        # Never modify or delete the real fixture.
        self.src = Path(os.environ["DREGG_TEST_ARCHIVE"])
        self.digest = os.environ["DREGG_TEST_SHA256"]
        pause = self.call("--max-copy-bytes", "1048576", code=3)
        self.assertEqual(pause["bytes"], 1 << 20)
        done = self.call()
        self.assertEqual(done["records"], 4)
        self.assertEqual(done["copied"] + pause["bytes"], self.src.stat().st_size)
        self.assertEqual(self.call(verify=True)["status"], "verified")
        self.assertEqual(self.call()["copied"], 0)

    def test_resume_then_deduplicate_without_source(self):
        self.write(MAGIC + record(b"a" * (2 << 20)) + record())
        for end in (19, 38, 57, 76, 95):
            self.assertEqual(self.call("--max-copy-bytes", "19", code=3)["bytes"], end)
            self.assertFalse(self.final.exists())
            self.assertEqual(self.part.stat().st_mode & 0o777, 0o600)
        self.call(verify=True, code=1)
        report = self.call()
        self.assertEqual(report["records"], 2)
        self.assertEqual(report["copied"], self.src.stat().st_size - end)
        self.assertFalse(self.part.exists())
        self.assertEqual(self.final.stat().st_mode & 0o777, 0o600)
        self.assertFalse(self.src.samefile(self.final))
        self.src.unlink()
        self.assertEqual(self.call()["status"], "deduplicated")
        self.assertEqual(self.call(verify=True)["status"], "verified")

    def test_crash_after_partial_write_and_after_publication(self):
        original = os.pwrite

        def interrupt(fd, data, offset):
            if offset:
                raise InterruptedError()
            return original(fd, data[:13], offset)

        with patch("os.pwrite", side_effect=interrupt), self.assertRaises(InterruptedError):
            replicate(self.src, self.store, self.digest, 4096, 4096)
        self.assertEqual(self.part.stat().st_size, 13)
        with patch("os.unlink", side_effect=InterruptedError()), self.assertRaises(InterruptedError):
            replicate(self.src, self.store, self.digest, 4096, 4096)
        self.assertTrue(self.part.samefile(self.final))
        self.assertEqual(self.call()["copied"], 0)
        self.assertFalse(self.part.exists())

    def test_oversized_partial_requires_authenticated_replacement(self):
        with self.part.open("wb") as f:
            os.fchmod(f.fileno(), 0o600)
            f.truncate(2048)
        valid = MAGIC + record() + record(b"z" * 900)
        self.src.write_bytes(MAGIC + record())
        self.call(code=1)
        self.assertEqual(self.part.stat().st_size, 2048)
        self.src.write_bytes(valid)
        self.assertEqual(self.call()["copied"], len(valid))

    def test_tampered_partial_and_completed_replica(self):
        self.call("--max-copy-bytes", "35", code=3)
        with self.part.open("r+b") as f:
            f.seek(23)
            f.write(b"?")
        self.call(code=1)
        self.assertFalse(self.final.exists())
        self.assertFalse(self.part.exists())
        self.call()
        self.final.write_bytes(MAGIC + record(b"different"))
        self.call(code=1)
        self.call(verify=True, code=1)
        with self.final.open("rb") as stored:
            self.assertEqual(stored.read(256), MAGIC + record(b"different"))

    def test_stdin_requires_exactly_one_digest(self):
        cmd = [sys.executable, "-B", str(SCRIPT), str(self.src),
               str(self.store), "--sha256", "-"]
        for suffix in ("\nextra", "\n\n", "\n" + self.digest + "\n", " "):
            proc = subprocess.run(cmd, input=self.digest + suffix, text=True,
                                  capture_output=True, timeout=8)
            self.assertEqual(proc.returncode, 1)
            self.assertFalse(list(self.store.iterdir()))
        for suffix in ("", "\n"):
            proc = subprocess.run(cmd, input=self.digest + suffix, text=True,
                                  capture_output=True, timeout=8)
            self.assertEqual(proc.returncode, 0, proc.stderr)

    def test_wrong_pin_and_exact_limits(self):
        self.call(code=1, digest="0" * 64)
        self.call(code=1, digest="../outside")
        self.call("--max-bytes", str(self.src.stat().st_size - 1), code=1)
        self.assertFalse(list(self.store.iterdir()))
        self.write(MAGIC + record() * 256)
        self.assertEqual(self.call("--max-bytes", str(self.src.stat().st_size))["records"], 256)

    def test_reject_malformed_even_with_matching_pin(self):
        for bad in (b"DRGAUD02", MAGIC + b"x", MAGIC + record(length=7),
                    MAGIC + record(length=1 << 27), MAGIC + record()[:-1],
                    MAGIC + record() * 257,
                    MAGIC + record().replace(b"DRGRPLY2", b"DRGRPLY1")):
            self.write(bad)
            self.call(code=1)
            self.assertFalse(list(self.store.iterdir()))

    def test_bound_read_size_and_exclude_competing_writer(self):
        self.write(MAGIC + record(b"a" * (3 << 20)))
        root = os.open(self.store, os.O_RDONLY | os.O_DIRECTORY)
        try:
            fcntl.flock(root, fcntl.LOCK_EX)
            self.call(code=1)
            self.assertFalse(list(self.store.iterdir()))
        finally:
            os.close(root)
        original = os.pread

        def bounded(fd, size, start):
            self.assertLessEqual(size, 1 << 20)
            return original(fd, size, start)

        with patch("os.pread", side_effect=bounded):
            result = replicate(self.src, self.store, self.digest, 4 << 20, 4 << 20)
        self.assertEqual(result["records"], 1)

    def test_reject_public_storage_and_unsafe_files(self):
        self.store.chmod(0o755)
        self.call(code=1)
        self.store.chmod(0o700)
        self.src.chmod(0o644)
        self.call(code=1)
        self.src.chmod(0o600)
        self.part.symlink_to(self.src)
        self.call(code=1)
        self.part.unlink()
        os.link(self.src, self.part)
        self.call(code=1)
        self.part.unlink()
        self.final.symlink_to(self.src)
        self.call(code=1)
        self.final.unlink()
        self.src.unlink()
        os.mkfifo(self.src, 0o600)
        self.call(code=1)


if __name__ == "__main__":
    unittest.main()
