"""Decision tests complement the subprocess and cross-host controls."""
import asyncio
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import AsyncMock, Mock, patch

from . import provider


class OperatorDecisions(unittest.IsolatedAsyncioTestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.job = Path(temp.name)
        self.actor = provider.Operator.__new__(provider.Operator)
        self.actor.work = self.job
        self.actor.signer_dir = self.job
        self.actor.signer = None
        self.actor.sign = AsyncMock()
        self.actor.number = "45"
        self.actor.sealed = True
        self.actor.wake = asyncio.Event()
        self.actor.vault = Mock()
        self.actor.attest = AsyncMock(side_effect=[
            {"tick": 3}, {"terminal": "ab" * 32}])
        env = patch.dict(os.environ, MARKET_NODE="unused")
        env.start()
        self.addCleanup(env.stop)

    async def test_no_submit_or_new_signer_after_failed_seal(self):
        # Prepare succeeds in tmpfs. The external head does not advance.
        self.actor.vault.checkpoint.side_effect = OSError("lost durable store")
        with patch.object(provider, "run", AsyncMock(return_value=(0,b""))) as run:
            with self.assertRaises(OSError):
                await self.actor.payout(self.job)
        self.assertEqual(run.await_count, 1)
        self.assertEqual(run.await_args.kwargs["env"]["DREGG_PAYOUT_PHASE"], "prepare")
        self.actor.sign.assert_not_awaited()
        self.assertFalse(self.actor.sealed)
        self.assertFalse((self.job/"paid").exists())
        with self.assertRaises(ValueError):
            await self.actor.admit()

    async def test_recovery_uses_prior_spend_without_submit(self):
        with patch.object(provider,"run",AsyncMock(return_value=(0,b"\xab"*32))) as run:
            await self.actor.payout(self.job)
        self.assertEqual(run.await_count, 1)
        self.assertEqual(run.await_args.kwargs["env"]["DREGG_PAYOUT_PHASE"], "prepare")
        self.assertEqual((self.job/"paid").read_bytes(), b"\xab"*32)
        self.assertTrue(self.actor.sealed)

    async def test_submit_after_checkpoint_and_only_matching_terminal(self):
        events = []
        self.actor.vault.checkpoint.side_effect = lambda: events.append("checkpoint")

        async def wallet(*args, env, **kwargs):
            phase = env["DREGG_PAYOUT_PHASE"]
            events.append(phase)
            return (0, b"") if phase == "prepare" else (0,b"\xac"*32)

        with patch.object(provider,"run",wallet):
            with self.assertRaisesRegex(ValueError,"disagree"):
                await self.actor.payout(self.job)
        self.assertEqual(events, ["prepare","checkpoint","submit"])
        self.assertFalse((self.job/"paid").exists())


class Supervisor(unittest.TestCase):
    def test_live_but_stuck_process_cannot_keep_the_operator_forever(self):
        import signal
        import time
        reader, writer = os.pipe()
        pid = os.fork()
        if pid == 0:
            os.close(reader)
            os.setsid()
            signal.signal(signal.SIGTERM, signal.SIG_IGN)
            os.write(writer,b".")
            time.sleep(10)
            os._exit(91)
        os.close(writer)
        stopped, status = provider.watch(pid,reader,timeout=.25,grace=.15)
        self.assertFalse(stopped)
        self.assertEqual(os.waitstatus_to_exitcode(status), -signal.SIGKILL)
        with self.assertRaises(ChildProcessError):
            os.waitpid(pid,os.WNOHANG)

    def test_monitor_progress_refreshes_deadline(self):
        import time
        reader, writer = os.pipe()
        pid = os.fork()
        if pid == 0:
            os.close(reader)
            os.setsid()
            for _ in range(8):
                os.write(writer,b".")
                time.sleep(.1)
            os._exit(0)
        os.close(writer)
        stopped,status = provider.watch(pid,reader,timeout=.45,grace=.2)
        self.assertFalse(stopped)
        self.assertEqual(status,0)
