"""Offline tests of the worker's access, replay, and publication boundaries."""
import asyncio
from contextlib import asynccontextmanager
import hashlib
import json
import logging
import os
from pathlib import Path
import struct
import tempfile
import time
import unittest
from unittest.mock import AsyncMock, patch

from websockets.asyncio.client import connect
from websockets.exceptions import ConnectionClosed, InvalidStatus

import bonsai_worker as bw


class ServiceTests(unittest.IsolatedAsyncioTestCase):
    async def asyncSetUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        base = Path(tmp.name)
        root = base / "operator"
        root.mkdir(mode=0o700)
        (base / "bin").mkdir()
        self.service = s = bw.Operator(root, base / "model")
        (root / "sponsor.ready").write_text(f"{int(time.time())}\n")
        (root / "sponsor.ready").chmod(0o600)
        self.config = dict(worker_owner="12" * 32, pool_id=bw.POOL_ID, unit_price=1, max_ticks=16)
        (root / "deployment.json").write_text(json.dumps(self.config))
        (root / "owner.prf").write_bytes(bytes(range(32)))
        (root / "owner.prf").chmod(0o600)
        s.key.write_bytes(bytes(range(57)))
        s.key.chmod(0o600)
        for path in [s.worker, s.tab, s.model]:
            path.touch()
        self.pins = dict(worker_ed448_pk="ab" * 57, worker_mldsa44_hash="cd" * 32)
        self.nonce = os.urandom(32)
        self.commitment = "13" * 32
        self.grant = json.dumps(dict(request=dict(commitment=self.commitment, max_ticks="4"))).encode()
        self.dest = s.leases / self.commitment
        with patch.object(s, "identify", return_value=self.pins):
            await s.prepare()
        s.ready_at = int(time.time())

    async def test_offer_hides_private_config_and_fails_closed(self):
        s = self.service
        self.assertTrue(s.offer()["available"])
        self.assertNotIn("owner.prf", str(s.offer()))
        self.assertNotIn("deployment.json", str(s.offer()))
        self.assertNotIn("pool_id", s.offer())
        ready = s.offer()
        self.assertEqual(ready["status"], "ready")
        self.assertEqual(ready["max_ticks"], 16)
        self.assertEqual(ready["checked_unix_s"], s.ready_at)

        def closed(status):
            now = int(time.time())
            with patch.object(bw.time, "time", return_value=now):
                self.assertEqual(s.offer(), dict(version=1, available=False, status=status,
                                                 observed_unix_s=now))

        async with s.job:
            closed("busy")
        s.ready_at -= 60
        closed("offline")
        s.ready_at += 60
        s.pending_claim = True
        closed("settlement_pending")
        s.pending_claim = False
        (s.root / "sponsor.ready").unlink()
        closed("sponsor_waiting")
        s.model.write_bytes(b"changed")
        closed("offline")
        s.key.unlink()
        closed("offline")

    async def test_sponsor_must_be_live_and_previous_claim_observed(self):
        s = self.service
        self.dest.mkdir(mode=0o700)
        (self.dest / "settlement.json").write_bytes(b"proof")
        await s.collect(self.dest)
        self.assertEqual(s.status(), "settlement_pending")
        receipt = self.dest / "settled.signature"
        receipt.write_text("0" * 88 + "\n")
        receipt.chmod(0o600)
        self.assertFalse(s.ready())
        receipt.write_text("a" * 88 + "\n")
        self.assertEqual(s.status(), "sponsor_waiting", "previous capacity is exhausted")
        heartbeat = s.root / "sponsor.ready"
        stamp = receipt.stat().st_mtime_ns + 1_000_000
        os.utime(heartbeat, ns=(stamp, stamp))
        self.assertTrue(s.ready())
        heartbeat.chmod(0o644)
        self.assertFalse(s.ready())
        heartbeat.chmod(0o600)
        for n in [-61, 60]:
            heartbeat.write_text(f"{int(time.time()) + n}\n")
            self.assertFalse(s.ready())
        heartbeat.unlink()
        self.assertFalse(s.ready())

    async def test_admit_rejects_invalid_unfunded_and_reused_grants(self):
        async def admit(_, operation, directory, body):
            self.assertEqual(operation, "admit")
            self.assertEqual(body, self.grant)
            self.assertTrue((directory / "owner.prf").samefile(self.service.root / "owner.prf"))
            (directory / "credit").write_bytes(bytes.fromhex(self.commitment) + b"\x00")
            return bytes([0])

        with patch.object(bw, "tab", side_effect=bw.Refused) as check:
            with self.assertRaises(bw.Refused):
                await self.service.admit(b'{"request":{"commitment":"../../oops"}}')
            check.assert_not_called()
            with self.assertRaises(bw.Refused):
                await self.service.admit(self.grant)
            self.assertFalse(self.dest.exists())
        with patch.object(bw, "tab", side_effect=admit) as check:
            self.assertEqual(await self.service.admit(self.grant), (self.dest, 4))
            self.assertTrue(self.service.ready())
            with self.assertRaises(bw.Refused):
                await self.service.admit(self.grant)
            self.assertEqual(check.call_count, 1)

    async def test_refuse_invalid_or_unconfigured_limits_before_admission(self):
        s = self.service
        with patch.object(bw, "tab") as invoked:
            for cap in [0, 4, "00", "8.0", "04", "1", "3", "5", "6", "15", "17", "20", None]:
                grant = dict(request=dict(commitment=self.commitment, max_ticks=cap))
                with self.subTest(cap=cap), self.assertRaises(bw.Refused):
                    await s.admit(json.dumps(grant).encode())
            s.config["max_ticks"] = 4
            with self.assertRaises(bw.Refused):
                await s.admit(self.grant.replace(b'"4"', b'"8"'))
            invoked.assert_not_called()

    async def test_each_funded_cap_reaches_child_and_ack_loop(self):
        s = self.service
        for n in (4, 8, 12, 16):
            commitment = os.urandom(32)
            grant = dict(request=dict(commitment=commitment.hex(), max_ticks=str(n)))
            wires = [bytes([i]) * 108 for i in range(1, n + 1)]
            frames = [json.dumps(grant).encode() + self.nonce, *wires]
            delivered = []

            async def mailbox(_, op, directory, payload):
                if op == "admit":
                    self.assertEqual(json.loads(payload), grant)
                    ack = bytes([0])
                else:
                    self.assertEqual(op, "deliver")
                    delivered.append(payload)
                    ack = bytes([len(delivered)])
                (directory / "credit").write_bytes(commitment + ack)
                return ack

            @asynccontextmanager
            async def process(binary, model, key, credit, ticks):
                self.assertEqual(ticks, n)
                self.assertEqual(credit.read_bytes(), commitment + bytes([0]))
                yield None, None

            async def recv():
                if delivered == [] and len(frames) == n:
                    self.assertEqual(s.pending[2], n // 4)
                    s.pending = None  # take the sole compute attachment
                return frames.pop(0)

            ws = AsyncMock()
            ws.recv.side_effect = recv
            with (patch.object(bw, "worker", process), patch.object(bw, "tab", side_effect=mailbox),
                  patch.object(bw, "hello", return_value=self.pins)):
                await s.control(ws)
            self.assertEqual(delivered, wires)
            self.assertEqual([call.args[0] for call in ws.send.await_args_list],
                             [bytes([i]) for i in range(n + 1)])
            self.assertTrue(s.ready())

    async def test_worker_public_pin_requires_hello_key_digest(self):
        pq = bytes(1312)
        digest = hashlib.sha256(pq).digest()

        async def probe(announced):
            backend = b"Vulkan test"
            body = struct.pack("<I", len(backend)) + backend + bytes(57 + 32) + announced + pq
            reader = asyncio.StreamReader()
            reader.feed_data(struct.pack("<4sIQ", b"DPW1", 100, len(body)) + body)
            reader.feed_eof()
            writer = AsyncMock()
            writer.write = lambda _: None
            return await bw.hello(reader, writer)

        self.assertEqual((await probe(digest))["worker_mldsa44_hash"], digest.hex())
        with self.assertRaises(bw.Refused):
            await probe(bytes(32))

    async def test_collection_recovery_waits_for_an_observation(self):
        s = self.service
        self.dest.mkdir(mode=0o700)
        (self.dest / "earned").write_bytes(bytes(108))
        s.pending_claim = True
        invoked = asyncio.Event()

        async def recover(_, action, directory):
            self.assertEqual(action, "collect")
            self.assertEqual(directory, self.dest)
            (directory / "settlement.json").write_bytes(b"test package")
            invoked.set()

        with patch.object(bw, "tab", side_effect=recover):
            refresh = asyncio.create_task(s.refresh())
            try:
                await asyncio.wait_for(invoked.wait(), 2)
                self.assertFalse(s.pending_claim)
                self.assertIn(self.dest, s.outstanding)
                self.assertFalse(s.ready())
            finally:
                refresh.cancel()
                await asyncio.gather(refresh, return_exceptions=True)

    async def test_recheck_requires_sponsor(self):
        s = self.service
        (s.root / "sponsor.ready").unlink()
        with patch.object(bw, "tab") as check:
            refresh = asyncio.create_task(s.refresh())
            await asyncio.sleep(0)
            refresh.cancel()
            await asyncio.gather(refresh, return_exceptions=True)
            check.assert_not_called()
        self.assertFalse(s.ready())

    async def test_websocket_origin_requires_native_or_exact_demo(self):
        s = self.service
        # Both upgrade paths must pass the Origin check before reading frames.
        s.pending = (self.nonce, None, 1)
        site = "https://fi-demo.dregg.pro"
        denied = ("null", "", "http://fi-demo.dregg.pro", site + "/", site + ":444",
                  site + ".example.org", "https://dregg.pro", "http://localhost:5173")
        # Suppress websockets' expected handshake refusal tracebacks.
        quiet = logging.Logger("origin-check", level=logging.CRITICAL)
        async with bw.serve(s.handle, "127.0.0.1", 0, process_request=s.request, logger=quiet,
                            origins=bw.WS_ORIGINS, compression=None) as server:
            port = server.sockets[0].getsockname()[1]
            for path in (bw.CONTROL, bw.COMPUTE):
                url = f"ws://127.0.0.1:{port}{path}"
                for origin in (None, site):
                    async with connect(url, proxy=None, origin=origin, compression=None):
                        pass
                for origin in denied:
                    with self.subTest(path=path, origin=origin), self.assertRaises(InvalidStatus) as err:
                        await connect(url, proxy=None, origin=origin)
                    self.assertEqual(err.exception.response.status_code, 403)
                with self.assertRaises(InvalidStatus):
                    await connect(url, proxy=None, origin=site, additional_headers={"Origin": site})

    async def test_websocket_nonce_and_disconnect(self):
        s = self.service
        started = asyncio.Event()
        finished = asyncio.Event()

        async def relay(ws, *_):
            await ws.send(await ws.recv())
            await ws.wait_closed()

        class Writer:
            def close(self):
                pass

        @asynccontextmanager
        async def streams(*args):
            started.set()
            try:
                yield None, Writer()
            finally:
                finished.set()

        async with bw.serve(s.handle, "127.0.0.1", 0, process_request=s.request,
                            origins=bw.WS_ORIGINS, compression=None) as server:
            port = server.sockets[0].getsockname()[1]
            url = f"ws://127.0.0.1:{port}"

            def open_ws(path):
                return connect(url + path, proxy=None, compression=None)

            with self.assertRaises(InvalidStatus):
                await open_ws(bw.COMPUTE)
            with patch.object(s, "admit", side_effect=bw.Refused), patch.object(bw, "worker", streams):
                async with open_ws(bw.CONTROL) as ws:
                    await ws.send(self.grant + self.nonce)
                    with self.assertRaises(ConnectionClosed):
                        await ws.recv()
                self.assertFalse(started.is_set())
            with (patch.object(s, "admit", return_value=(self.dest, 4)), patch.object(bw, "worker", streams),
                  patch.object(bw, "hello", return_value=self.pins), patch.object(bw, "bridge", relay)):
                async with open_ws(bw.CONTROL) as ws:
                    await ws.send(self.grant + self.nonce)
                    self.assertEqual(await ws.recv(), bytes([0]))
                    self.assertTrue(started.is_set())
                    self.assertFalse(s.offer()["available"])
                    async with open_ws(bw.COMPUTE) as bad:
                        await bad.send(os.urandom(32))
                        with self.assertRaises(ConnectionClosed):
                            await bad.recv()
                    async with open_ws(bw.COMPUTE) as good:
                        await good.send(self.nonce)
                        await good.send(b"one stream")
                        self.assertEqual(await good.recv(), b"one stream")
                        with self.assertRaises(InvalidStatus):
                            await open_ws(bw.COMPUTE)
                await asyncio.wait_for(finished.wait(), 3)
                self.assertTrue(s.ready())


if __name__ == "__main__":
    unittest.main()
