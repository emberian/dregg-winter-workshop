"""Local test chain only. Uses the real lease contract and signer with synthetic DPW frames."""
import asyncio
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

from eth_account import Account

from bonsai_eth import (BUDGET, MAX_FEE, MAX_GAS, Escrow, Operator, Progress, RPC,
                        Refused, bw, digest, encode, record, turbo, unhex, word)

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/"scripts"))
from row_effects import compile_control, local_osaka, transaction_sender


class UnitTests(unittest.TestCase):
    def test_isolated_rpc(self):
        for chain, url in [(1, "https://example.net"), (31337, "https://example.net"),
                           (11155111, "http://example.net"), (11155111, "file:///dev/null")]:
            with self.assertRaises(Refused):
                RPC(url, chain)
        self.assertTrue(RPC("http://127.0.0.1:8545", 31337).local)

    def test_split_dpw_and_rejected_replies(self):
        p = Progress()
        wire = lambda n: struct.pack("<4sIQ", b"DPW1", n, 3) + b"abc"
        for byte in wire(1) + wire(18) + wire(14) + wire(19)*2:
            p.request(bytes([byte]))
        p.reply(wire(100)*4 + wire(100)[:-1])
        self.assertEqual(p.answered, 1)
        p.reply(b"x")
        self.assertEqual(p.answered, 2)
        with self.assertRaises(Refused):
            p.request(wire(13))
        p.request(wire(19))
        with self.assertRaises(Refused):
            p.reply(wire(101))
        self.assertEqual(p.answered, 2)

    def test_cross_chain_gpu_exclusion(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root/"sol").mkdir()
            (root/"eth").mkdir()
            sol = bw.Operator(root/"sol", root/"model")
            eth = Operator(root/"eth", root/"model")
            sol.key.touch()
            os.link(sol.key, eth.key)
            with sol.key.open("rb") as gpu:
                fcntl.flock(gpu, fcntl.LOCK_EX | fcntl.LOCK_NB)
                self.assertTrue(eth.occupied())
            self.assertFalse(eth.occupied())
            with eth.key.open("rb") as gpu:
                fcntl.flock(gpu, fcntl.LOCK_EX | fcntl.LOCK_NB)
                self.assertTrue(sol.occupied())


class SepoliaReplay(unittest.IsolatedAsyncioTestCase):
    async def test_public_opening_includes_a_protocol_transfer(self):
        # Retain only the public fields checked at inclusion. No private
        # admission secret or network access is needed to replay this step.
        txid = "0x8a761798d9716d8081c371f8e9e8ad2b49b5229763f4662bce03394cf1cc906d"
        block = "0x53b818f24425e133d365f50f2ebfa0b2c89fa4ef401b54f44c0cc68084d4fe6d"
        address = "0xddaae4ac5fc18a6710cd44b6b15d6eb23de051af"
        payer = "0xcffa81f7541bb9c92eea5074bbb858bbc0fc5500"
        nonce = bytes.fromhex("c88bb356654b78a6c114a7da0f779de4f07d0b5a913156cda5f585e6867623f4")
        channel = "0xe18d1621d0cc31076f8a6da759e86a126a60674f3be63d316aefb45487728b02"
        root = bytes.fromhex("e4d51195c9049361c4e86d6fba74d213e0b94ef3b7bf62d6c33774fb4263d5f7")
        scope = bytes.fromhex("243d75910af8f73738471062c21039601a2be3c38bf1dd41c0c1f499a6fc6343")
        terms = word(4) + word(1797405708)
        sender = word(int(payer, 16))
        inclusion = dict(blockHash=block, blockNumber="0xbc68a7", transactionIndex="0xc6")
        shared = {**inclusion, "from": payer, "to": address}
        transfer = dict(address="0xfffffffffffffffffffffffffffffffffffffffe")
        opened = dict(**inclusion, address=address, transactionHash=txid, removed=False,
                      data=encode(terms), topics=[
                          "0x775e76df3bcbddb437ea19585c557f6fc8c0c6118e060606bb2ff34e7ad16c53",
                          channel, encode(sender)])
        receipt = dict(**shared, status="0x1", transactionHash=txid, logs=[transfer, opened])
        tx = dict(**shared, hash=txid, chainId="0xaa36a7", nonce="0x18", value="0x3a352944000",
                  input="0xdfdc8a74" + (nonce + root + terms).hex())
        header = dict(number="0xbc68a7", hash=block, timestamp="0x6b222004", transactions=[None]*198 + [txid])
        e = Escrow(dict(chain_id=11155111, rpc="http://127.0.0.1:1", worker="0x"+"01"*20,
                        p12="0x"+"02"*20, worker_owner="03"*32, code_hash="0x"+"04"*32,
                        escrow=address, unit_price="1000000000000", early_ticks=4))

        async def replay(method, *args):
            return {"eth_getTransactionReceipt": receipt, "eth_getTransactionByHash": tx,
                    "eth_getBlockByNumber": header, "eth_call":
                    encode(sender + terms + scope + root + bytes(96))}[method]

        e.rpc = replay
        lease, _ = await e.inclusion(txid, unhex(channel), nonce)
        self.assertEqual(lease.ticks, 4)
        header["timestamp"] = hex(lease.expiry - 7200)
        await e.inclusion(txid, unhex(channel), nonce)
        header["timestamp"] = hex(lease.expiry - 7201)
        with self.assertRaises(Refused):
            await e.inclusion(txid, unhex(channel), nonce)
        header["timestamp"] = "0x6b222004"
        receipt["logs"].append(opened)
        with self.assertRaises(Refused):
            await e.inclusion(txid, unhex(channel), nonce)


@unittest.skipUnless(shutil.which("forge") and shutil.which("anvil"), "requires local Foundry")
class AnvilTests(unittest.IsolatedAsyncioTestCase):
    @classmethod
    def setUpClass(cls):
        cls.code = compile_control((ROOT/"evm/script/InferenceLease.sol").read_text(), "InferenceLease")
        cls.kernel = (ROOT/"evm/artifacts/Zku1SemVmVerifier.init.bin").read_bytes()

    async def asyncSetUp(self):
        self.rpc = self.enterContext(local_osaka())
        self.assertEqual(self.rpc("eth_chainId"), "0x7a69")
        self.send = transaction_sender(self.rpc)
        self.payer = self.rpc("eth_accounts")[0]
        worker = Account.create()
        self.rpc("anvil_setBalance", worker.address, hex(10**18))
        p12 = self.send(self.kernel)["contractAddress"]
        owner = os.urandom(32)
        price = 10**12
        args = word(int(p12, 16)) + word(int(worker.address, 16)) + owner + bytes.fromhex(bw.MODEL_SHA) + word(price)
        address = self.send(self.code + args)["contractAddress"]
        runtime = unhex(self.rpc("eth_getCode", address, "latest"))
        tmp = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.root = tmp/"operator"
        (tmp/"bin").mkdir()
        self.root.mkdir()
        for path in [tmp/"bin/llama-dark-pouw-worker", tmp/"model"]:
            path.touch()
        for name, data in (("worker.key", os.urandom(57)), ("signer.key", worker.key)):
            (self.root/name).write_bytes(data)
            (self.root/name).chmod(0o600)
        record(self.root/"deployment.json", chain_id=31337, rpc="http://127.0.0.1:1",
               worker=worker.address, worker_owner=owner.hex(), p12=p12,
               escrow=address, code_hash=encode(digest(runtime)), unit_price=str(price))
        self.s = await self.restart()
        self.e = self.s.bank
        await self.e.pin(getters=True)

    async def local(self, method, *args):
        return await asyncio.to_thread(self.rpc, method, *args)

    async def restart(self):
        s = Operator(self.root, self.root.parent/"model")
        with patch.object(s, "identify", return_value={}):
            await s.prepare()
        s.bank.rpc = self.local
        return s

    def open(self, ticks=8, remaining=7200, *, early=False):
        e = self.e
        secret = os.urandom(32)
        nonce = hashlib.sha256(secret).digest()
        # After evm_revert the restored chain can lag wall time. The
        # two-hour provisional cap is measured from the inclusion block.
        expiry = int(self.rpc("eth_getBlockByNumber", "latest", False)["timestamp"], 16) + remaining
        scope = digest(b"DRGFI/ETH/DTIK/v1".ljust(32, b"\0") + word(31337) + e.contract
                       + word(int(self.payer, 16)) + e.worker + e.owner + e.model + nonce + word(e.price))
        domain = turbo(b"DRGPWDOM/1" + struct.pack("<QQQ", ticks, 1, expiry) + e.owner + scope)
        words = [os.urandom(32)]
        for _ in range(ticks):
            words.insert(0, turbo(b"DRGPW12\x01" + domain + words[0]))
        tag = turbo(b"DRGPAYW/v1" + words[0] + domain)
        frames = [b"DTIK0001" + tag + scope + struct.pack("<I", n) + words[n] for n in range(1, ticks+1)]
        data = digest(b"open(bytes32,bytes32,uint64,uint64)")[:4] + nonce + words[0] + word(ticks) + word(expiry)
        receipt = self.send(data, e.address, value=e.price*ticks)
        channel = digest(scope + words[0])
        self.assertEqual(receipt["logs"][0]["topics"][1], encode(channel))
        grant = dict(version=1, network=e.network, escrow=e.address, channel=encode(channel),
                     admissionSecret=encode(secret))
        if early:
            grant["fundingTx"] = receipt["transactionHash"]
        return channel, frames, json.dumps(grant).encode()

    async def enable_early(self):
        path = self.root/"deployment.json"
        record(path, **json.loads(path.read_bytes()), early_ticks=4)
        self.s = await self.restart()
        self.e = self.s.bank
        self.s.ready_at = int(time.time())
        self.assertEqual(self.s.offer()["early_ticks"], 4)

    async def test_early_is_explicit_one_token_only(self):
        self.s.ready_at = int(time.time())
        self.assertNotIn("early_ticks", self.s.offer())
        channel, _, grant = self.open(4, early=True)
        with self.assertRaises(Refused):
            await self.s.admit(grant)
        await self.enable_early()
        for cap in (8, 12, 16):
            _, _, wrong = self.open(cap, early=True)
            with self.assertRaises(Refused):
                await self.s.admit(wrong)
        _, _, too_long = self.open(4, remaining=86400, early=True)
        with self.assertRaises(Refused):
            await self.s.admit(too_long)
        # Older buyers can still use ordinary safe admission.
        _, _, ordinary = self.open(4)
        path, _ = await self.s.admit(ordinary)
        self.assertFalse((path/"early.json").exists())
        path, ticks = await self.s.admit(grant)
        self.assertEqual((path.name, ticks), (channel.hex(), 4))
        self.assertNotIn(json.loads(grant)["admissionSecret"], (path/"early.json").read_text())

    async def test_early_inclusion_rejects_contradictory_rpc(self):
        await self.enable_early()
        channel, _, grant = self.open(4, early=True)
        receipt = "eth_getTransactionReceipt"
        tx = "eth_getTransactionByHash"
        block = "eth_getBlockByNumber"
        for method, key, value in [
                (receipt, "status", "0x0"), (receipt, "transactionHash", encode(bytes(32))),
                (receipt, "from", self.e.signer), (receipt, "to", self.e.signer),
                (receipt, "logs", []), ("log", "address", self.e.signer),
                ("log", "removed", True), ("log", "topics", []), ("log", "data", "0x"),
                (tx, "input", "0x"), (tx, "value", "0x0"), (tx, "chainId", "0x1"),
                (tx, "from", self.e.signer), (tx, "to", self.e.signer),
                (tx, "transactionIndex", "0x1"), (block, "hash", encode(bytes(32))),
                (block, "transactions", [])]:
            async def altered(call, *args):
                result = await self.local(call, *args)
                if call == receipt and method == "log":
                    result["logs"][0][key] = value
                elif call == method and args[0] != "latest":
                    result[key] = value
                return result

            self.e.rpc = altered
            with self.subTest(method=method, key=key), self.assertRaises(Refused):
                await self.s.admit(grant)
            self.assertFalse((self.s.leases/channel.hex()).exists())

    async def test_early_provider_lag_restart_and_no_gas_until_safe(self):
        await self.enable_early()
        before = self.rpc("eth_blockNumber")
        channel, frames, grant = self.open(4, early=True)
        funding = self.rpc("eth_blockNumber")
        receipts = []

        async def lagging(method, *args):
            if method == "eth_getTransactionReceipt":
                receipts.append(args)
                if len(receipts) < 3:
                    return None
            return await self.local(method, *args)

        self.e.rpc = lagging
        self.e.safe = before
        with patch("bonsai_eth.asyncio.sleep"):
            path, _ = await self.s.admit(grant)
        self.assertEqual(len(receipts), 3)
        for tick, frame in enumerate(frames, 1):
            self.s.progress.answered = tick*24
            await self.s.deliver(path, frame, tick)
        restarted = await self.restart()
        restarted.bank.safe = before
        _, _, next_grant = self.open(4, early=True)
        with self.assertRaises(Refused):
            await restarted.admit(next_grant)
        with patch.object(restarted, "sign") as signer, self.assertRaises(Refused):
            await restarted.collect(path)
        signer.assert_not_called()
        self.assertEqual(restarted.reserved(), 0)
        self.assertFalse((path/"claim.json").exists())
        restarted.bank.safe = funding
        with self.assertRaises(Refused):
            await restarted.collect(path)  # payment sent, collection still unsafe
        self.assertTrue((path/"claim.json").exists())
        self.assertFalse((path/"settled.json").exists())
        with self.assertRaises(Refused):
            await restarted.admit(next_grant)
        restarted.bank.safe = "latest"
        await restarted.collect(path)
        self.assertTrue((path/"settled.json").exists())
        self.assertEqual((await self.e.lease(channel, "latest")).paid, 4)
        await restarted.admit(next_grant)

    async def test_early_zero_tick_disconnect_stays_reserved_until_safe(self):
        await self.enable_early()
        self.e.safe = self.rpc("eth_blockNumber")
        _, _, grant = self.open(4, early=True)
        path, _ = await self.s.admit(grant)
        _, _, other = self.open(4, early=True)
        with self.assertRaises(Refused):
            await self.s.collect(path)
        with self.assertRaises(Refused):
            await self.s.admit(other)
        self.e.safe = "latest"
        await self.s.collect(path)
        self.assertTrue((path/"unearned.json").exists())
        self.assertEqual(self.s.reserved(), 0)
        await self.s.admit(other)

    async def test_early_reorg_requires_proven_replacement(self):
        await self.enable_early()
        snapshot = self.rpc("evm_snapshot")
        _, frames, grant = self.open(4, early=True)
        path, _ = await self.s.admit(grant)
        self.s.progress.answered = 24
        await self.s.deliver(path, frames[0], 1)
        self.assertTrue(self.rpc("evm_revert", snapshot))
        self.rpc("evm_mine")
        restarted = await self.restart()
        with self.assertRaises(Refused):
            await restarted.collect(path)  # original opening can still reappear
        self.assertFalse((path/"orphaned.json").exists())
        self.send(b"", self.payer)  # consume the payer nonce in the new chain
        await restarted.collect(path)
        self.assertTrue((path/"orphaned.json").exists())
        self.assertFalse((path/"settled.json").exists())
        self.assertEqual(restarted.reserved(), 0)
        self.assertEqual(await restarted.idle_nonce(), 0)
        _, _, other = self.open(4, early=True)
        await restarted.admit(other)

    async def test_early_disappearance_without_replacement_expires(self):
        await self.enable_early()
        snapshot = self.rpc("evm_snapshot")
        _, _, grant = self.open(4, early=True)
        path, _ = await self.s.admit(grant)
        self.assertTrue(self.rpc("evm_revert", snapshot))
        self.rpc("evm_setNextBlockTimestamp", self.s.lease.expiry)
        self.rpc("evm_mine")
        await self.s.collect(path)
        self.assertTrue((path/"orphaned.json").exists())
        self.assertFalse((path/"claim.json").exists())

    async def test_reincluded_channel_must_preserve_expiry(self):
        await self.enable_early()
        for change in (1, 0):
            snapshot = self.rpc("evm_snapshot")
            channel, frames, grant = self.open(4, early=True)
            path, _ = await self.s.admit(grant)
            self.s.progress.answered = 24
            await self.s.deliver(path, frames[0], 1)
            tx = self.rpc("eth_getTransactionByHash", json.loads(grant)["fundingTx"])
            self.assertTrue(self.rpc("evm_revert", snapshot))
            self.rpc("evm_mine")
            # The same channel can be opened with a different expiry
            # following a reorg. These vouchers cannot pay for that lease.
            data = unhex(tx["input"])[:-32] + word(self.s.lease.expiry + change)
            self.send(data, self.e.address, value=4*self.e.price)
            await self.s.collect(path)
            self.assertEqual((path/"orphaned.json").exists(), bool(change))
            self.assertEqual((path/"settled.json").exists(), not change)
            self.assertEqual((await self.e.lease(channel, "latest")).paid, 1-change)

    async def test_grant_and_pins(self):
        s, e = self.s, self.e
        channel, frames, grant = self.open()
        for key, value in [("network", "ethereum-sepolia"), ("version", True),
                           ("channel", encode(os.urandom(32))), ("admissionSecret", encode(os.urandom(32))),
                           ("escrow", e.signer)]:
            bad = {**json.loads(grant), key: value}
            with self.assertRaises(Refused):
                await s.admit(json.dumps(bad).encode())
        _, _, late = self.open(remaining=120)
        with self.assertRaises(Refused):
            await s.admit(late)
        for key, value in [("code_hash", bytes(32)), ("price", 5), ("model", bytes(32)),
                           ("owner", bytes(32)), ("chain", 11155111)]:
            with patch.object(e, key, value), self.assertRaises(Refused):
                await s.admit(grant)
        with patch.object(s, "accounting", return_value=(BUDGET - MAX_GAS*MAX_FEE + 1, 0)), self.assertRaises(Refused):
            await s.admit(grant)
        with s.key.open("rb") as other, s.key.open("rb") as gpu:
            fcntl.flock(other, fcntl.LOCK_EX | fcntl.LOCK_NB)
            with self.assertRaises(BlockingIOError):
                await s.admit(grant, gpu)
            self.assertFalse((s.leases/channel.hex()).exists())
        path, _ = await s.admit(grant)
        with self.assertRaises(Refused):
            await s.admit(grant)
        self.assertEqual((path/"credit").read_bytes(), channel + bytes([0]))
        with self.assertRaises(Refused):
            await s.deliver(path, frames[0], 1)  # no child answers
        s.progress.answered = 24
        for i in (0, 8, 40, 72, 76, 107):
            corrupted = bytearray(frames[0])
            corrupted[i] ^= 1
            with self.assertRaises(Refused):
                await s.deliver(path, corrupted, 1)
        with self.assertRaises(Refused):
            await s.deliver(path, frames[1], 1)
        await s.collect(path)
        self.assertEqual([f.name for f in path.iterdir()], ["credit"])
        self.assertEqual(s.reserved(), 0)
        self.assertFalse((await e.lease(channel, "latest")).closed)

    async def test_safe_catchup_never_admits_latest_only(self):
        s, e = self.s, self.e
        channel, _, grant = self.open()
        seen = []
        valid = await e.lease(channel, "latest")

        async def lagging(key, block):
            self.assertEqual(key, channel)
            seen.append(block)
            if block == "safe" and seen.count("safe") != 8:
                raise Refused
            return valid

        with (patch.object(e, "safe", "safe"), patch.object(e, "pin", return_value=(int(time.time()), 1)),
              patch.object(e, "lease", side_effect=lagging), patch("bonsai_eth.asyncio.sleep")):
            with self.assertRaises(Refused):
                await s.admit(grant)
            self.assertEqual(seen.count("safe"), 6)
            self.assertFalse((s.leases/channel.hex()).exists())
            await s.admit(grant)
            self.assertEqual(seen[-4:], ["latest", "safe", "safe", "latest"])

    async def test_restart_partial_repayment_no_double_send(self):
        s, e = self.s, self.e
        channel, frames, grant = self.open()
        path, ticks = await s.admit(grant)
        self.assertEqual(ticks, 8)
        for tick in range(1, 6):
            s.progress.answered = tick * 24
            self.assertEqual(await s.deliver(path, frames[tick-1], tick), bytes([tick]))
            with self.assertRaises(Refused):
                await s.deliver(path, frames[tick-1], tick)
        self.assertEqual((path/"credit").read_bytes(), channel + bytes([5]))
        self.assertEqual((path/"earned").read_bytes(), frames[4])
        # Recover from a power cut between voucher and credit publication.
        (path/"credit").write_bytes(channel + bytes([4]))
        attempts = []

        async def lost(method, *args):
            if method == "eth_sendRawTransaction":
                attempts.append(args)
                if len(attempts) == 1:
                    raise TimeoutError  # did not reach the node
                await self.local(method, *args)
                raise TimeoutError  # reached the node but no reply
            return await self.local(method, *args)

        for _ in range(2):
            restarted = await self.restart()
            restarted.bank.rpc = lost
            with self.assertRaises(TimeoutError):
                await restarted.collect(path)
            journal = json.loads((path/"claim.json").read_bytes())
            self.assertEqual(restarted.reserved(), journal["gas"]*MAX_FEE)
            self.assertFalse((path/"settled.json").exists())
        self.assertEqual(attempts[0], attempts[1])
        last = await self.restart()
        await last.collect(path)
        await last.collect(path)
        receipt = json.loads((path/"settled.json").read_bytes())
        self.assertEqual(receipt, dict(hash=journal["hash"], tick=5, wei=str(5*e.price)))
        self.assertEqual(int(self.rpc("eth_getTransactionCount", e.signer, "latest"), 16), 1)
        self.assertEqual(int(self.rpc("eth_getBalance", e.address, "latest"), 16), 3*e.price)
        self.send(digest(b"refund(bytes32)")[:4] + channel, e.address)
        self.assertEqual(int(self.rpc("eth_getBalance", e.address, "latest"), 16), 0)
        lease = await e.lease(channel, "latest")
        self.assertTrue(lease.closed and lease.refunded and lease.paid == 5)
        with self.assertRaises(Refused):
            await last.admit(grant)

    async def test_full_lease_gas_and_lifetime_limits(self):
        s, e = self.s, self.e
        channel, frames, grant = self.open(16)
        path, _ = await s.admit(grant)
        for tick, frame in enumerate(frames, 1):
            s.progress.answered = tick * 24
            await s.deliver(path, frame, tick)
        with self.assertRaises(Refused):
            await s.capacity(MAX_FEE)
        with self.assertRaises(Refused):
            s.sign(b"", MAX_GAS+1, 0)
        await s.collect(path)
        journal = json.loads((path/"claim.json").read_bytes())
        tx = self.rpc("eth_getTransactionByHash", journal["hash"])
        self.assertEqual(tx["to"], e.address)
        self.assertEqual(tx["from"], e.signer)
        self.assertEqual(int(tx["value"], 16), 0)
        self.assertEqual(int(tx["maxFeePerGas"], 16), MAX_FEE)
        self.assertLessEqual(int(tx["gas"], 16), MAX_GAS)
        self.assertEqual((await e.lease(channel, "latest")).paid, 16)

    async def test_refusing_payer_does_not_consume_refund(self):
        channel, _, _ = self.open(ticks=4, remaining=600)
        # Model a payer that acquires rejecting code after opening a lease.
        self.rpc("anvil_setCode", self.payer, "0x60006000fd")
        self.rpc("evm_increaseTime", 601)
        self.rpc("evm_mine")
        refund = digest(b"refund(bytes32)")[:4] + channel
        send = transaction_sender(self.rpc, account=1)
        send(refund, self.e.address, success=False)
        self.assertEqual(int(self.rpc("eth_getBalance", self.e.address, "latest"), 16), 4*self.e.price)
        self.assertFalse((await self.e.lease(channel, "latest")).refunded)
        self.rpc("anvil_setCode", self.payer, "0x")
        send(refund, self.e.address)
        self.assertTrue((await self.e.lease(channel, "latest")).refunded)

    async def test_expiry_before_submission_and_payer_refund(self):
        s = self.s
        channel, frames, grant = self.open()
        path, _ = await s.admit(grant)
        s.progress.answered = 24
        await s.deliver(path, frames[0], 1)
        with patch("bonsai_eth.time.time", return_value=s.lease.expiry + 1):
            with self.assertRaises(Refused):
                await s.collect(path)
        self.assertFalse((path/"claim.json").exists())
        self.assertFalse((path/"expired.json").exists())
        self.rpc("evm_increaseTime", 7250)
        self.rpc("evm_mine")
        self.send(digest(b"refund(bytes32)")[:4]+channel, self.e.address)
        restarted = await self.restart()
        await restarted.collect(path)
        self.assertFalse(json.loads((path/"expired.json").read_bytes())["nonce_used"])
        self.assertFalse((path/"settled.json").exists())
        self.assertEqual(await restarted.capacity(1), 0)

    async def test_lost_claim_at_expiry_waits_for_pending_nonce(self):
        s, e = self.s, self.e
        _, frames, grant = self.open()
        path, _ = await s.admit(grant)
        s.progress.answered = 24
        await s.deliver(path, frames[0], 1)

        async def lost(method, *args):
            if method == "eth_sendRawTransaction":
                raise TimeoutError
            return await self.local(method, *args)

        e.rpc = lost
        with self.assertRaises(TimeoutError):
            await s.collect(path)
        held = s.reserved()
        self.assertGreater(held, 0)
        self.assertEqual(s.issued(), 1)
        self.rpc("evm_increaseTime", 7250)
        self.rpc("evm_mine")

        async def pending(method, *args):
            if method == "eth_getTransactionCount" and args[-1] == "pending":
                return "0x1"
            return await self.local(method, *args)

        restarted = await self.restart()
        restarted.bank.rpc = pending
        with self.assertRaises(Refused):
            await restarted.collect(path)
        with self.assertRaises(Refused):
            await restarted.capacity(1)
        self.assertFalse((path/"expired.json").exists())
        restarted.bank.rpc = self.local
        await restarted.collect(path)
        self.assertFalse(json.loads((path/"expired.json").read_bytes())["nonce_used"])
        self.assertEqual(restarted.reserved(), held)
        self.assertEqual(restarted.issued(), 0)

    async def test_signer_history_must_be_present(self):
        with patch.object(self.e, "chain", 11155111):
            self.assertEqual(await self.s.capacity(1), 0)
            self.rpc("anvil_setNonce", self.e.signer, "0x1")
            with self.assertRaises(Refused):
                await self.s.capacity(1)

    async def test_reverted_collection_counts_the_consumed_nonce(self):
        s = self.s
        _, frames, grant = self.open()
        path, _ = await s.admit(grant)
        s.progress.answered = 24
        await s.deliver(path, frames[0], 1)

        async def late_block(method, *args):
            if method == "eth_sendRawTransaction":
                self.rpc("evm_setNextBlockTimestamp", s.lease.expiry)
            return await self.local(method, *args)

        s.bank.rpc = late_block
        with self.assertRaises(Refused):
            await s.collect(path)
        restarted = await self.restart()
        await restarted.collect(path)
        self.assertTrue(json.loads((path/"expired.json").read_bytes())["nonce_used"])
        self.assertFalse((path/"settled.json").exists())
        self.assertEqual(restarted.issued(), 1)
        self.assertEqual(await restarted.capacity(1), 1)


if __name__ == "__main__":
    unittest.main()
