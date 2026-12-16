"""No real ledger, socket, signer or service is opened in these checks."""
from contextlib import ExitStack
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch

import relay_guard as guard


class Replacement(Exception):
    pass


@unittest.skipUnless(sys.platform.startswith("linux") and hasattr(os,"pidfd_open"), "Linux user service")
class GuardTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.bin = self.root / guard.NAME
        shutil.copyfile("/bin/sleep", self.bin)
        self.bin.chmod(0o700)
        self.digest = hashlib.sha256(self.bin.read_bytes()).hexdigest()
        for filename in ("config.json", "ledger.json", "relayer.json"):
            (self.root/filename).write_text("dummy")

    def test_wait_for_live_owner(self):
        with subprocess.Popen([str(self.bin), "20"]) as old:
            try:
                self.assertEqual(guard.matching_pids(self.bin), [old.pid])
                t = threading.Thread(target=guard.wait_for_exit, args=(old.pid, self.bin), daemon=True)
                t.start()
                t.join(.2)
                self.assertTrue(t.is_alive())
            finally:
                old.terminate()
                old.wait(timeout=3)
            t.join(3)
            self.assertFalse(t.is_alive())

    def test_refuses_changed_install(self):
        with self.assertRaisesRegex(ValueError,"executable changed"):
            guard.require_install(self.root, "0"*64)
        (self.root/"ledger.json").rename(self.root/"old")
        with self.assertRaisesRegex(ValueError,"incomplete"):
            guard.require_install(self.root,self.digest)

    def test_takeover(self):
        # Check standby, exit and exclusive lock. Stub the network and final exec.
        with ExitStack() as s:
            s.enter_context(patch.object(guard,"STATE", self.root))
            s.enter_context(patch.object(sys,"argv",["test",self.digest]))
            s.enter_context(patch.object(os,"geteuid",return_value=1000))
            s.enter_context(patch.object(guard,"matching_pids",side_effect=[[43],[]]))
            wait = s.enter_context(patch.object(guard,"wait_for_exit"))
            s.enter_context(patch.object(guard.time,"sleep"))
            s.enter_context(patch.object(guard.socket,"socket"))
            execute = s.enter_context(patch.object(os,"execve",side_effect=Replacement))
            lock = s.enter_context(patch.object(os,"set_inheritable"))
            with self.assertRaises(Replacement):
                guard.main()
            s.callback(os.close, lock.call_args[0][0])
            wait.assert_called_once_with(43,self.bin)
            self.assertEqual(execute.call_args[0][1][1],"serve")
            self.assertEqual(int((self.root/(guard.NAME+".pid")).read_text()),os.getpid())
            with self.assertRaises(BlockingIOError):
                guard.main()


if __name__ == "__main__":
    unittest.main()
