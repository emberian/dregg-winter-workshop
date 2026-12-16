"""Customer state tests. Real signed directory and local TLS, a recording
native stub. No model execution, payment or operating-system login.
"""
import asyncio
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from . import buyer, directory, link


# Record the actual argv and dispatch mode for each call. A stub that merely
# returns the desired JSON could conceal an accidental second worker launch.
NODE = """#!/usr/bin/env python3
import json, os, pathlib, sys
env = os.environ
assert env['DREGG_COMPACT_ORDER'] == '1'
assert env['DREGG_WALLET_ROSTER'] == env['DREGG_TENDER_DIR']
assert 'EARNED_EXIT' not in env and 'DREGG_OPERATOR_WALLET' not in env
order = pathlib.Path(sys.argv[2])
roster = pathlib.Path(env['DREGG_TENDER_DIR'])
live = 'DPW_LIVE_WORKER_BIN' in env
for id in (43,45):
    assert (roster / f'{id}.pin').read_bytes() == bytes([id])*89
    for op in ('sock','dpw'):
        assert (roster / f'{id}.{op}').is_socket() == live
with (order.parent/'calls').open('a') as log:
    print('fund' if live else 'confirm', *sys.argv[3:4], file=log)
if live:
    order.mkdir(mode=0o700)
    (order/'initial').mkdir()
if not (order/'settled').exists():
    sys.exit(75)
(order/'complete.json').touch()
print(json.dumps(dict(tokens=[1,2], worker_quote=[[43,8]])))
"""


class Customer(unittest.IsolatedAsyncioTestCase):
    async def asyncSetUp(self):
        tmp = tempfile.TemporaryDirectory(dir="/tmp")
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.order = root / "order"
        self.state = root / "state"
        self.calls = root / "calls"
        self.node = root / "market-node"
        self.node.write_text(NODE)
        self.node.chmod(0o700)
        identity = link.new_identity(root / "customer")
        discovery = link.new_identity(root / "service")
        self.authority = directory.generate(root / "authority")
        entries = []
        for i in (43,45):
            provider = link.new_identity(root / str(i))
            wallet = bytearray([i]*1705)
            wallet[:8] = b"R1WAL001"
            wallet[41:73] = bytes(32)
            entries.append(dict(worker=i, pin=bytes([i])*89, wallet=bytes(wallet),
                                tls=provider.pin, pem=provider.pem, host="127.0.0.1", port=5000+i))
        self.wire = directory.issue(root / "authority", entries, 1)
        self.entries = entries
        self.fetches = 0

        async def lookup(pin, data):
            self.assertEqual(pin, identity.pin)
            self.assertEqual(data, b"")
            self.fetches += 1
            return self.wire

        self.server = await link.serve(discovery, "127.0.0.1", 0, {identity.pin: identity.pem},
                                       rpc={"directory": lookup})
        self.addAsyncCleanup(self.stop)
        peer = link.Peer("127.0.0.1", self.server.sockets[0].getsockname()[1],
                         discovery.pem, discovery.pin)
        self.options = dict(state=self.state, identity=identity, service=peer,
                            authority=self.authority, env=dict(PATH=os.environ["PATH"],
                            MARKET_NODE=str(self.node), DREGG_OPERATOR_WALLET="never expose",
                            EARNED_EXIT="never invoke"))

    async def stop(self):
        self.server.close()
        await self.server.wait_closed()

    async def test_lost_notification_reopens_without_discovery_or_funding(self):
        async def lose(order, roster, attempt):
            self.assertEqual(attempt, 1)
            self.assertEqual(sorted(roster), [43,45])
            (order / "settled").touch()
            raise EOFError("lost notification")

        with self.assertRaises(EOFError):
            await buyer.buy(self.order, pending=lose, **self.options)
        await self.stop()
        reply = await buyer.buy(self.order, **self.options)
        self.assertEqual(reply["tokens"], [1,2])
        self.assertEqual(await buyer.buy(self.order, **self.options), reply)
        self.assertEqual(self.fetches, 1)
        self.assertEqual(self.calls.read_text().splitlines(), ["fund", "confirm", "confirm"])

    async def test_competitor_and_no_transport_relaunch(self):
        async def collect(order, roster, attempt):
            with self.assertRaisesRegex(buyer.OrderError, "another customer"):
                await buyer.buy(order, **self.options)
            if attempt == 2:
                (order / "settled").touch()

        await buyer.buy(self.order, prompt=Path("fixture"), ids=True,
                        pending=collect, **self.options)
        self.assertEqual(self.calls.read_text().splitlines(), ["fund --ids", "confirm", "confirm"])

    async def test_no_order_creation_on_invalid_signature(self):
        self.wire = self.wire[:10] + bytes([self.wire[10]^1]) + self.wire[11:]
        with self.assertRaises(ValueError):
            await buyer.buy(self.order, **self.options)
        self.assertFalse(self.calls.exists())
        self.assertFalse(self.order.exists())

    async def test_authorized_directory_rotation_cannot_reassign_an_order(self):
        with self.assertRaises(TimeoutError):
            await buyer.buy(self.order, timeout=0, **self.options)
        # Recreate a cut before saving the local pending hint. Newer signed
        # capacity cannot substitute a different payee for a prior purchase.
        next(self.state.glob("consent/*/pending")).unlink()
        self.entries[0]["pin"] = b"x"*89
        self.wire = directory.issue(self.order.parent / "authority", self.entries, 2)
        with self.assertRaisesRegex(buyer.OrderError, "operator changed"):
            await buyer.buy(self.order, **self.options)
        self.assertEqual(self.calls.read_text().splitlines(), ["fund"])

    async def test_missing_order_does_not_spend_again(self):
        with self.assertRaises(TimeoutError):
            await buyer.buy(self.order, timeout=0, **self.options)
        self.order.rename(self.order.with_name("offline"))
        with self.assertRaises(buyer.OrderError):
            await buyer.buy(self.order, **self.options)
        self.assertEqual(self.fetches, 1)
        self.assertEqual(self.calls.read_text().splitlines(), ["fund"])

    def test_launcher_selects_only_pinned_proxy(self):
        with patch.dict(os.environ, DREGG_SERVICE_SOCKETS="/private", DREGG_OPERATOR_ID="45",
                        DREGG_BUYER_REQUEST="input", DREGG_OPERATOR_WALLET="secret"), \
                patch("os.execve") as launch:
            buyer._bridge()
            self.assertEqual(launch.call_args.args[2],
                             {"DREGG_COMPACT_ORDER":"1", "DREGG_TENDER_DIR_REMOTE":"/private/45.dpw"})
            os.environ["DREGG_OPERATOR_ID"] = "44"
            with self.assertRaises(ValueError):
                buyer._bridge()
            self.assertEqual(launch.call_count, 1)
