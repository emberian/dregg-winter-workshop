"""Compare the shipped interpreter against the *source* path language.

Run scripts/check-activities to include the Lean differential and axiom audit.
Only public operation tags and Booleans cross the compiler/test boundary.
"""
import inspect
import json
import os
from pathlib import Path
import shutil
import subprocess
import unittest
from unittest.mock import patch

import bonsai_eth as eth
import lease_program as program
from lease_activity import execute
import test_bonsai_eth as fixtures

COMPILER = os.environ.get("ACTIVITY_COMPILER")
PROGRAMS = {"worker": program.WORKER, "relay": program.RELAY,
            "deliver": program.DELIVER, "observer": program.OBSERVER}


class Script:
    """A history-sensitive host. A cut can occur after dispatch, before answer."""
    def __init__(self, answers):
        self.answers = iter(answers)
        self.sent = []

    def __getattr__(self, op):
        async def reply():
            self.sent.append(op)
            try:
                return next(self.answers)
            except StopIteration:
                raise TimeoutError from None
        return reply


class Lowering(unittest.IsolatedAsyncioTestCase):
    def test_physical_interfaces(self):
        for table, role in [(program.RELAY, eth.Relay), (program.WORKER, eth.Collection),
                            (program.DELIVER, eth.Delivery)]:
            entry, rows = table
            self.assertEqual(entry, len(rows)-1)
            self.assertEqual(rows[:2], (True, False))
            for pc, (name, yes, no) in enumerate(rows[2:], 2):
                self.assertTrue(0 <= yes < pc and 0 <= no < pc)
                self.assertTrue(inspect.iscoroutinefunction(getattr(role, name)))
        for op in ("sign", "restoreWire", "persistClaim", "expireUnused"):
            self.assertFalse(hasattr(eth.Relay, op))

    @unittest.skipUnless(COMPILER, "requires activities/build/activity")
    async def test_every_source_path_and_dispatch_cut(self):
        traces = subprocess.check_output([COMPILER, "paths"], text=True).splitlines()
        prefixes = set()
        seen = set()
        for line in traces:
            role, *words, verdict = line.split()
            seen.add(role)
            schedule = [(word[1:], word[0] == "+") for word in words]
            code = PROGRAMS[role]
            answers = [b for _, b in schedule]
            host = Script(answers)
            trace = []
            self.assertIs(await execute(code, host, trace=trace), verdict == "done", line)
            self.assertEqual(trace, schedule)
            self.assertEqual(host.sent, [op for op, _ in schedule])
            for i, (op, _) in enumerate(schedule):
                key = role, tuple(words[:i])
                if key in prefixes:
                    continue
                prefixes.add(key)
                host = Script(answers[:i])
                interrupted = []
                with self.assertRaises(TimeoutError):
                    await execute(code, host, trace=interrupted)
                self.assertEqual(interrupted, schedule[:i] + [(op, None)])
                self.assertEqual(host.sent[-1], op)
        self.assertEqual(seen, PROGRAMS.keys())
        print(f"Lean vs adapter: {len(traces)} terminal traces and {len(prefixes)} interruption cuts")

    async def test_only_booleans_choose_branches(self):
        for invalid in (None, 0, 1, "", object()):
            host = Script([invalid])
            with self.assertRaises(RuntimeError):
                await execute(program.WORKER, host)
            self.assertEqual(host.sent, ["finished"])

    @unittest.skipUnless(COMPILER, "requires activities/build/activity")
    async def test_capacity_boundary(self):
        self.assertEqual(program.RETRY_WEI, 0)
        self.assertEqual(program.RELAY_WEI, 0)
        w = program.WORKER_WEI
        self.assertEqual(w, program.MAX_GAS * program.MAX_FEE)
        op = eth.Operator(Path("."), Path("unused"))
        op.bank = self
        self.chain = 31337
        self.signer = "fixture"
        with patch.object(op, "idle_nonce", return_value=17):
            for base in (program.MAX_FEE - 1, program.MAX_FEE):
                for reserved in (program.BUDGET - w, program.BUDGET - w + 1):
                    for self.balance in (w - 1, w):
                        oracle = subprocess.check_output(
                            [COMPILER, "capacity", str(base), str(reserved), str(self.balance)],
                            text=True).strip()
                        with patch.object(op, "accounting", return_value=(reserved, 17)):
                            if oracle == "true":
                                self.assertEqual(await op.capacity(base), 17)
                            else:
                                self.assertEqual(oracle, "false")
                                with self.assertRaises(eth.Refused):
                                    await op.capacity(base)

    async def rpc(self, method, *args):
        self.assertEqual(method, "eth_getBalance")
        return hex(self.balance)


@unittest.skipUnless(shutil.which("forge") and shutil.which("anvil"), "requires local Foundry")
class Cuts(unittest.IsolatedAsyncioTestCase):
    local = fixtures.AnvilTests.local
    open = fixtures.AnvilTests.open
    restart = fixtures.AnvilTests.restart

    @classmethod
    def setUpClass(cls):
        fixtures.AnvilTests.setUpClass.__func__(cls)

    async def asyncSetUp(self):
        await fixtures.AnvilTests.asyncSetUp(self)
        self.channel, self.frames, grant = self.open()
        self.path, _ = await self.s.admit(grant)
        self.s.progress.answered = 24

    async def test_cut_after_each_write(self):
        original = eth.persist
        for filename, opcode, credit in (("earned", "persistEarned", 0), ("credit", "persistCredit", 1)):
            def crash(path, data):
                original(path, data)
                if path.name == filename:
                    raise OSError("lost local acknowledgement")

            trace = []
            with patch("bonsai_eth.persist", crash), self.assertRaises(OSError):
                await self.s.deliver(self.path, self.frames[0], 1, trace=trace)
            self.assertEqual(trace[-1], (opcode, None))
            self.assertEqual((self.path / "earned").read_bytes(), self.frames[0])
            self.assertEqual((self.path / "credit").read_bytes(), self.channel + bytes([credit]))
        with self.assertRaises(eth.Refused):
            await self.s.deliver(self.path, self.frames[0], 1)
        worker = await self.restart()
        await worker.collect(self.path)
        self.assertEqual((await self.e.lease(self.channel, "latest")).paid, 1)

    async def test_missing_observation_and_known_pending(self):
        await self.s.deliver(self.path, self.frames[0], 1)
        durable = self.path / "claim.json"

        def fail_after_publishing(path, **fields):
            self.writer(path, **fields)
            if path == durable:
                raise OSError("lost publication acknowledgement")

        self.writer = eth.record
        trace = []
        with patch("bonsai_eth.record", fail_after_publishing), self.assertRaises(OSError):
            await self.s.collect(self.path, trace=trace)
        self.assertEqual(trace[-1], ("persistClaim", None))
        saved = durable.read_bytes()
        worker = await self.restart()

        for method, event in [("eth_getTransactionReceipt", "receipt"),
                              ("eth_getTransactionByHash", "known")]:
            async def interrupted(name, *args):
                if name == method:
                    raise TimeoutError
                self.assertNotEqual(name, "eth_sendRawTransaction")
                return await self.local(name, *args)

            trace = []
            with patch.object(worker.bank, "rpc", interrupted), self.assertRaises(TimeoutError):
                await worker.collect(self.path, trace=trace)
            self.assertEqual(trace[-1], (event, None))
            self.assertEqual(durable.read_bytes(), saved)

        # Same journal and caller before and after the tx enters the pool.
        # Omitting "known" would require a single continuation to choose
        # both nonceMatches and receipt on the very same visible prefix.
        self.rpc("evm_setAutomine", False)
        try:
            first, second = [], []
            for trace in (first, second):
                with (patch.object(worker, "sign", side_effect=AssertionError("unexpected signing")),
                      patch("bonsai_eth.asyncio.sleep"), self.assertRaises(eth.Refused)):
                    await worker.collect(self.path, trace=trace)
            i = first.index(("known", False))
            self.assertEqual(first[:i], second[:i])
            self.assertEqual(second[i], ("known", True))
            self.assertEqual((first[i+1][0], second[i+1][0]), ("nonceMatches", "receipt"))
            self.assertNotIn("broadcast", [op for op, _ in second])
            self.assertEqual(durable.read_bytes(), saved)
            self.rpc("evm_mine")
        finally:
            self.rpc("evm_setAutomine", True)
        await worker.collect(self.path)
        self.assertEqual(json.loads((self.path / "settled.json").read_bytes())["tick"], 1)

    async def test_worker_pins_safe_terms_before_signing(self):
        await self.s.deliver(self.path, self.frames[0], 1)
        current = await self.e.lease(self.channel, "latest")
        changed = current._replace(expiry=current.expiry + 1)
        async def lease(channel, tag):
            return current if tag == "latest" else changed

        trace = []
        with (patch.object(self.e, "safe", self.rpc("eth_blockNumber")),
              patch.object(self.e, "lease", lease),
              patch.object(self.s, "sign", side_effect=AssertionError("signed a divergent lease")),
              self.assertRaises(eth.Refused)):
            await self.s.collect(self.path, trace=trace)
        self.assertEqual(trace[-1], ("pinsMatch", False))
        self.assertFalse((self.path / "claim.json").exists())
