"""Private Anvil only. Exercise recovery without a worker signing key."""
import asyncio
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

if __name__ == "__main__":  # python -I in a new directory with no operator files
    sys.path.insert(0, str(Path(__file__).resolve().parent))

import bonsai_eth as eth
import test_bonsai_eth as fixtures
import row_effects


async def child(role, path):
    config, expected = json.load(sys.stdin)
    bank = eth.Escrow(config)
    assert bank.chain == 31337 and bank.rpc.local
    rpc = bank.rpc
    if role in ("before", "included"):
        root = path.parents[1]
        worker = eth.Operator(root, root.parent / "model")
        with patch.object(worker, "identify", return_value={}):
            await worker.prepare()

        async def interrupt(method, *args):
            if method == "eth_sendRawTransaction":
                journal = json.loads((path / "claim.json").read_bytes())
                assert args == (journal["wire"],)
                if role == "included":
                    txid = await rpc(method, *args)
                    assert txid == journal["hash"]
                    async with asyncio.timeout(5):
                        while (receipt := await rpc("eth_getTransactionReceipt", txid)) is None:
                            await asyncio.sleep(0.01)
                    assert receipt["transactionHash"] == txid and receipt["status"] == "0x1"
                os._exit(71)  # process loss before local confirmation
            return await rpc(method, *args)

        worker.bank.rpc = interrupt
        await worker.collect(path)
        raise AssertionError("did not reach the interruption")

    assert role == "relay"
    assert not (path.parent / "signer.key").exists()
    sends = 0

    async def count(method, *args):
        nonlocal sends
        if method == "eth_sendRawTransaction":
            sends += 1
            assert args == (json.loads((path / "claim.json").read_bytes())["wire"],)
        return await rpc(method, *args)

    bank.rpc = count
    with (patch.object(eth.Operator, "sign", side_effect=AssertionError("relay signing")),
          patch.object(eth.Account, "from_key", side_effect=AssertionError("relay key load")),
          patch.object(eth.Account, "sign_transaction", side_effect=AssertionError("relay signing"))):
        await eth.relay_claim(bank, path, expected)
    print(sends)


@unittest.skipUnless(shutil.which("forge") and shutil.which("anvil"), "requires local Foundry")
class RelayTests(unittest.IsolatedAsyncioTestCase):
    # Reuse the deployment and voucher producers without inheriting any tests.
    local = fixtures.AnvilTests.local
    open = fixtures.AnvilTests.open
    restart = fixtures.AnvilTests.restart

    @classmethod
    def setUpClass(cls):
        fixtures.AnvilTests.setUpClass.__func__(cls)

    async def asyncSetUp(self):
        with patch.object(row_effects, "loopback_rpc", wraps=row_effects.loopback_rpc) as endpoint:
            await fixtures.AnvilTests.asyncSetUp(self)
        port, = endpoint.call_args.args
        self.config = json.loads((self.root / "deployment.json").read_bytes())
        self.config["rpc"] = f"http://127.0.0.1:{port}"
        self.cold = Path(self.enterContext(tempfile.TemporaryDirectory()))

    async def process(self, role, path, expected=None):
        result = await asyncio.to_thread(
            subprocess.run, [sys.executable, "-I", str(Path(__file__).resolve()), role, str(path)],
            input=json.dumps([self.config, expected]), text=True, capture_output=True, timeout=45,
            cwd=self.cold, env={},
        )
        self.assertEqual(result.returncode, 0 if role == "relay" else 71, result.stderr)
        return result.stdout.strip()

    async def prepare(self, role):
        channel, frames, grant = self.open()
        path, _ = await self.s.admit(grant)
        for tick, frame in enumerate(frames[:5], 1):
            self.s.progress.answered = tick * 24
            await self.s.deliver(path, frame, tick)
        await self.process(role, path)
        self.assertFalse((path / "settled.json").exists())
        return channel, path, frames

    async def recover(self, role):
        channel, path, _ = await self.prepare(role)
        journal = json.loads((path / "claim.json").read_bytes())
        dest = self.cold / channel.hex()
        pin = eth.export_claim(path, dest)
        self.assertEqual(pin, journal["hash"])
        self.assertEqual({f.name for f in dest.iterdir()}, {"claim.json", "earned"})
        self.root.rename(self.root.with_name("offline"))
        self.assertEqual(await self.process("relay", dest, pin), "1" if role == "before" else "0")
        expected = dict(hash=pin, tick=5, wei=str(5 * self.e.price))
        self.assertEqual(json.loads((dest / "settled.json").read_bytes()), expected)
        # A fresh relay re-observes the result even if its own reply was lost.
        (dest / "settled.json").unlink()
        self.assertEqual(await self.process("relay", dest, pin), "0")
        self.assertEqual(json.loads((dest / "settled.json").read_bytes()), expected)
        self.assertEqual(self.rpc("eth_getTransactionCount", self.e.signer, "latest"), "0x1")
        self.assertEqual(int(self.rpc("eth_getBalance", self.e.address, "latest"), 16),
                         3 * self.e.price)
        self.send(eth.digest(b"refund(bytes32)")[:4] + channel, self.e.address)
        self.assertEqual(int(self.rpc("eth_getBalance", self.e.address, "latest"), 16), 0)
        lease = await self.e.lease(channel, "latest")
        self.assertTrue(lease.closed and lease.refunded and lease.paid == 5)
        # A copied receipt cannot replace verification of the original wire.
        eth.record(dest / "settled.json", hash="0x" + "ff" * 32, tick=1, wei="0")
        eth.record(dest / "claim.json", **dict(journal, wire="0x00"))
        with self.assertRaises(eth.Refused):
            await eth.relay_claim(self.e, dest, pin)

    async def test_before_submission(self):
        await self.recover("before")

    async def test_after_inclusion_before_ack(self):
        await self.recover("included")

    async def test_only_exact_selected_transaction(self):
        channel, path, frames = await self.prepare("before")
        dest = self.cold / channel.hex()
        pin = eth.export_claim(path, dest)
        journal = json.loads((dest / "claim.json").read_bytes())
        # A valid earlier voucher pays the same worker, but closes the whole
        # lease early. It cannot replace the selected five-tick operation.
        data = (eth.digest(b"collect(bytes32,bytes)")[:4] + channel + eth.word(64)
                + eth.word(108) + frames[0].ljust(128, b"\0"))
        shorter = self.s.sign(data, journal["gas"], journal["nonce"])
        self.s.lease.verify(frames[0], 1, self.e.owner)
        twin = dict(journal, hash=eth.encode(shorter.hash), wire=eth.encode(shorter.raw_transaction))
        # Exact destination, method, amount, nonce and gas with a different signer.
        wrong = eth.Account.create().sign_transaction(dict(
            type=2, chainId=31337, to=self.e.contract[12:], value=0,
            data=data[:-128] + frames[4].ljust(128, b"\0"),
            nonce=journal["nonce"], gas=journal["gas"], maxFeePerGas=eth.MAX_FEE,
            maxPriorityFeePerGas=10_000_000,
        ))
        impostor = dict(journal, hash=eth.encode(wrong.hash), wire=eth.encode(wrong.raw_transaction))
        cases = {
            "wrong voucher": (journal, frames[0], pin),
            "wrong operation": (twin, frames[4], twin["hash"]),
            "coherent substitution": (twin, frames[0], pin),
            "wrong signer": (impostor, frames[4], impostor["hash"]),
            "legacy hash only": ({k: v for k, v in journal.items() if k != "wire"}, frames[4], pin),
            "changed nonce": (dict(journal, nonce=journal["nonce"] + 1), frames[4], pin),
            "changed gas": (dict(journal, gas=journal["gas"] - 1), frames[4], pin),
            "wrong digest": (dict(journal, hash="0x" + "ff" * 32), frames[4], pin),
        }

        async def no_send(method, *args):
            self.assertNotEqual(method, "eth_sendRawTransaction")
            return await self.local(method, *args)

        self.e.rpc = no_send
        for name, (invalid, voucher, selected) in cases.items():
            with self.subTest(case=name), self.assertRaises(eth.Refused):
                eth.record(dest / "claim.json", **invalid)
                (dest / "earned").write_bytes(voucher)
                await eth.relay_claim(self.e, dest, selected)
        eth.record(dest / "claim.json", **journal)
        with patch.object(self.e, "code_hash", bytes(32)), self.assertRaises(eth.Refused):
            await eth.relay_claim(self.e, dest, pin)
        self.assertFalse((dest / "settled.json").exists())
        self.assertEqual(self.rpc("eth_getTransactionCount", self.e.signer, "latest"), "0x0")

    async def test_only_worker_can_reconstruct_legacy_claim(self):
        channel, path, _ = await self.prepare("before")
        saved = json.loads((path / "claim.json").read_bytes())
        wire = saved.pop("wire")
        eth.record(path / "claim.json", **saved)
        dest = self.cold / channel.hex()
        with self.assertRaises(eth.Refused):
            eth.export_claim(path, dest)
        self.assertFalse(dest.exists())
        worker = await self.restart()
        sent = []

        async def capture(method, *args):
            if method == "eth_sendRawTransaction":
                sent.append(args == (wire,))
            return await self.local(method, *args)

        worker.bank.rpc = capture
        await worker.collect(path)
        self.assertEqual(sent, [True])
        self.assertEqual(json.loads((path / "settled.json").read_bytes())["hash"], saved["hash"])
        self.assertEqual((await worker.bank.lease(channel, "latest")).paid, 5)

    async def test_uncertain_export_blocks_nonce_reuse(self):
        channel, path, _ = await self.prepare("before")
        dest = self.cold / channel.hex()
        original = eth.bw.sync_dir

        def lost(directory):
            if directory == dest.parent and dest.exists():
                raise OSError("publication visible before directory sync")
            original(directory)

        with patch.object(eth.bw, "sync_dir", side_effect=lost), self.assertRaises(OSError):
            eth.export_claim(path, dest)
        self.assertTrue((dest / "claim.json").is_file())
        self.assertEqual(self.rpc("eth_getTransactionCount", self.e.signer, "latest"), "0x0")
        self.rpc("evm_increaseTime", 7250)
        self.rpc("evm_mine")
        worker = await self.restart()
        with self.assertRaises(eth.Refused):
            await worker.collect(path)
        self.assertFalse((path / "expired.json").exists())
        self.assertEqual(worker.issued(), 1)
        with patch.object(worker.bank, "chain", 11155111), self.assertRaises(eth.Refused):
            await worker.capacity(1)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] in ("before", "included", "relay"):
        asyncio.run(child(sys.argv[1], Path(sys.argv[2])))
    else:
        unittest.main()
