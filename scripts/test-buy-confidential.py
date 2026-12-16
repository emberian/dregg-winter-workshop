#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = ["websockets>=15"]
# ///
"""Local-only launcher checks. Never touch a keypair, RPC or live worker."""

import asyncio
import json
import os
from pathlib import Path
import runpy
import socket
import tempfile
import unittest
from unittest.mock import patch, Mock, AsyncMock

import websockets

client = runpy.run_path(str(Path(__file__).with_name("buy-confidential")))
pins = json.loads(client["PINS"].read_text())
offer = dict(pins, available=True, checked_unix_s=500, observed_unix_s=500, status="ready")
check = client["check_offer"]
PurchaseError = client["PurchaseError"]


class Controller(unittest.TestCase):
    def test_local_order_dispatches_once_without_remote_services(self):
        args = client["parser"]().parse_args(["buy-local", "order"])
        with patch.dict(os.environ, MARKET_NODE="/private/market-node"), \
                patch("subprocess.run") as run, patch("socket.create_connection") as network:
            client["run"](args)
            run.assert_called_once_with(
                ["/private/market-node", "buy-encrypted", Path("order").absolute()],
                check=True, stdin=client["subprocess"].DEVNULL)
            network.assert_not_called()

    def test_offline_result_uses_original_prompt_and_external_pin(self):
        pin = "33" * 32
        args = client["parser"]().parse_args(
            ["verify-local", "result", "--pin", pin, "--ids", "tokens"])
        with patch("subprocess.run") as run, patch("socket.create_connection") as network:
            client["run"](args)
            run.assert_called_once_with(
                [client["BUYER"], "verify-result", Path("tokens").absolute(),
                 Path("result").absolute(), pin, "--ids"],
                check=True, stdin=client["subprocess"].DEVNULL)
            network.assert_not_called()

    def test_untrusted_offer_cannot_change_pins_or_terms(self):
        raw = json.dumps(offer).encode()
        self.assertEqual(check(raw, offer["worker_owner"], 559), offer)
        for field, value in offer.items():
            alt = {"version": True, "available": 1, "checked_unix_s": 440, "observed_unix_s": 501}.get(field)
            if alt is None:
                alt = value + 1 if type(value) is int else ("0" if value[0] != "0" else "1") + value[1:]
            with self.subTest(field=field):
                with self.assertRaises(PurchaseError):
                    check(json.dumps({**offer, field: alt}), None, 500)
        for bad in (raw[:-1] + b', "available": true}', b" " * 16385 + raw):
            with self.assertRaises(PurchaseError):
                check(bad, None, 500)
        with self.assertRaises(PurchaseError):
            check(raw, "cc" * 32, 500)
        with self.assertRaises(PurchaseError):
            check(raw, None, 499)

    def test_existing_purchase_or_wrong_offer_never_funds(self):
        run = client["run"]
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, PRIVATE_SKETCH_DIR=tmp):
            d = Path(tmp) / "order"
            args = client["parser"]().parse_args([
                "buy", "prompt", str(d), "--devnet-payer", "unused",
                "--max-lamports", "4", "--worker-owner", pins["worker_owner"]])
            with patch("subprocess.run") as invoke, patch.dict(
                    run.__globals__, fetch_offer=lambda *_: check(b'{"available":false}', None, 0)):
                with self.assertRaises(PurchaseError):
                    run(args)
                self.assertFalse(d.exists())
                self.assertEqual([call.args[0][1] for call in invoke.call_args_list], ["prepare"])
                invoke.reset_mock()
                d.mkdir(mode=0o700)
                with self.assertRaises(PurchaseError):
                    run(args)
                invoke.assert_not_called()
                (d / "outbox").mkdir()
                args.action = "use-funded"
                with self.assertRaises(PurchaseError):
                    run(args)
                invoke.assert_not_called()


    def test_whole_order_cap_precedes_any_deposit(self):
        run = client["run"]
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, PRIVATE_SKETCH_DIR=tmp):
            order = Path(tmp) / "order"
            args = client["parser"]().parse_args([
                "buy", "prompt", str(order), "--devnet-payer", "unused",
                "--tokens", "5", "--max-lamports", "19"])
            with patch("subprocess.run") as invoke:
                for count, cap in [(5, 19), (0, 4), (65, 260), (4, -1)]:
                    args.tokens, args.max_lamports = count, cap
                    with self.assertRaises(PurchaseError):
                        run(args)
                    invoke.assert_not_called()
                args.action = "use-funded"
                args.tokens = 5
                order.mkdir(mode=0o700)
                with self.assertRaises(PurchaseError):
                    run(args)
                invoke.assert_not_called()

    def test_each_deposit_is_exactly_one_lease(self):
        run = client["run"]
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, PRIVATE_SKETCH_DIR=tmp):
            order = Path(tmp) / "order"
            args = client["parser"]().parse_args([
                "buy", "prompt", str(order), "--devnet-payer", "unused",
                "--tokens", "9", "--max-lamports", "36", "--helius"])
            async def completed(*_, tokens, next_order):
                self.assertEqual(tokens, 9)
                for offset in (4, 8):
                    await next_order(offset, min(4, tokens - offset))
            wallet = Mock()
            with patch("subprocess.run"), patch.dict(
                    run.__globals__, tab=wallet, fetch_offer=lambda *_: offer, purchase=completed):
                run(args)
                funds = [c for c in wallet.call_args_list if c.args[0] == "fund"]
                self.assertEqual([c.args[1] for c in funds], [order, order / "lease-2", order / "lease-3"])
                self.assertEqual([c.args[-3:] for c in funds],
                                 [("16", "--tokens", "4"), ("16", "--tokens", "4"), ("4", "--tokens", "1")])
                self.assertTrue(all(c.kwargs["helius"] for c in funds))


class Transport(unittest.IsolatedAsyncioTestCase):
    async def test_wrong_leaf_never_releases_final_group_or_continues(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            step = d / "step-1"
            step.mkdir()
            result = dict(leaf=[0] * 32, tokens=[1, 2], text="wrong")
            (step / "result.json").write_text(json.dumps(result))
            child = Mock()
            child.stdout.readexactly = AsyncMock(return_value=b"DTIK0001" + bytes(100))
            child.stdin.drain = AsyncMock()
            control = AsyncMock()
            control.recv.side_effect = [bytes([n]) for n in (1, 2, 3)]
            with self.assertRaises(PurchaseError):
                await client["vouchers"](child, control, d, bytes([1]) * 32, 0, 1)
            self.assertEqual(control.send.await_count, 3)

    async def test_changed_worker_prevents_follow_on_funding(self):
        nxt = client["next_lease"]
        wallet = Mock()
        with patch.dict(nxt.__globals__, tab=wallet,
                        fetch_offer=lambda *_: dict(offer, worker_owner="99" * 32)):
            with self.assertRaises(PurchaseError):
                await nxt(Mock(), Path("unused"), offer, 4, 1)
        wallet.assert_not_called()


    async def test_keepalive_and_exact_ack(self):
        async def worker(ws):
            self.assertIsNone(ws.request.headers.get("Origin"))
            pong = await ws.ping(b"ping")
            await asyncio.wait_for(pong, 2)
            for data in (b"\0", b"\x01\x01", "1", b"\x02"):
                await ws.send(data)

        async with websockets.serve(worker, "127.0.0.1", 0) as server:
            port = server.sockets[0].getsockname()[1]
            async with client["channel"](f"ws://127.0.0.1:{port}/control", client["CONTROL_LIMIT"]) as ws:
                await client["acknowledge"](ws, 0)
                for _ in range(3):
                    with self.assertRaises(PurchaseError):
                        await client["acknowledge"](ws, 1)

    async def test_tunnel_separates_nonce_and_preserves_bytes(self):
        nonce = os.urandom(32)
        payload = os.urandom(131075)
        observed = []

        async def worker(ws):
            observed.append(await ws.recv())
            count = 0
            while count < len(payload):
                data = await ws.recv()
                observed.append(data)
                count += len(data)
                await ws.send(data)

        async with websockets.serve(worker, "127.0.0.1", 0) as server, asyncio.timeout(5):
            endpoint = f"ws://127.0.0.1:{server.sockets[0].getsockname()[1]}"
            for supplied in (os.urandom(32), nonce):
                with socket.socket() as listener:
                    listener.bind(("127.0.0.1", 0))
                    listener.listen(1)
                    listener.setblocking(False)
                    task = asyncio.create_task(client["tunnel"](listener, nonce, endpoint))
                    reader, writer = await asyncio.open_connection(*listener.getsockname())
                    try:
                        writer.write(supplied[:10])
                        writer.write(supplied[10:] + (payload if supplied == nonce else b""))
                        if supplied != nonce:
                            with self.assertRaises(PurchaseError):
                                await task
                            self.assertEqual(observed, [])
                        else:
                            self.assertEqual(await reader.readexactly(len(payload)), payload)
                            await task
                            self.assertEqual(observed[0], nonce)
                            self.assertEqual(b"".join(observed[1:]), payload)
                            self.assertTrue(all(len(frame) <= 65536 for frame in observed))
                    finally:
                        writer.close()
                        await writer.wait_closed()


if __name__ == "__main__":
    unittest.main()
