"""Isolated ETH testnet adapter for bonsai_worker. See docs/notes/eth-operator.md."""
import argparse
import asyncio
from collections import deque
import fcntl
import hashlib
import hmac
import http.client
import json
import logging
import os
from pathlib import Path
import re
import resource
import struct
import sys
import tempfile
import time
from typing import NamedTuple
from urllib.parse import urlsplit

from Crypto.Hash import TurboSHAKE256, keccak
from eth_account import Account

# Support python -I with a private, operator-owned sibling module.
sys.path.insert(0, str(Path(__file__).resolve().parent))
import bonsai_worker as bw
from bonsai_worker import Refused, require

NETWORKS = {31337: "ethereum-anvil", 11155111: "ethereum-sepolia"}
P12_HASH = bytes.fromhex("85ebc83ab3f0120f07335bee6314ba852ffbfefc3971dfde7eea04f5d84fdbc3")
MAX_GAS = 2_000_000
MAX_FEE = 1_000_000_000
BUDGET = 20_000_000_000_000_000
MIN_REMAINING = 3600
SUBMIT_MARGIN = 60
ZERO = bytes(32)


def turbo(data):
    return TurboSHAKE256.new(domain=0x1f, data=data).read(32)


def digest(data):
    return keccak.new(digest_bits=256, data=data).digest()


def word(n):
    return n.to_bytes(32, "big")


def encode(b):
    return "0x" + b.hex()


def unhex(s, size=None):
    require(isinstance(s, str) and re.fullmatch("0x(?:[a-fA-F0-9]{2})*", s))
    b = bytes.fromhex(s[2:])
    require(size is None or len(b) == size)
    return b


def qty(s):
    require(isinstance(s, str) and re.fullmatch("0x[0-9a-fA-F]{1,64}", s))
    return int(s, 16)


def persist(path, data):
    # Replace at the same mount, fsync before publishing and before returning.
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
        tmp.write(data)
        tmp.flush()
        os.fsync(tmp.fileno())
    os.replace(tmp.name, path)
    bw.sync_dir(path.parent)


def record(path, **fields):
    persist(path, json.dumps(fields, sort_keys=True).encode())


class Progress:
    """Pair successful child replies with DPW1 opcodes. Keep no query data."""
    def __init__(self):
        self.pending = deque()
        self.answered = 0
        self.up = self.frames()
        self.down = self.frames()

    @staticmethod
    def frames():
        header = bytearray()
        remaining = 0
        opcode = None

        def feed(data):
            nonlocal remaining, opcode
            while data:
                if remaining == 0:
                    n = min(16 - len(header), len(data))
                    header.extend(data[:n])
                    data = data[n:]
                    if len(header) < 16:
                        return
                    magic, opcode, remaining = struct.unpack("<4sIQ", header)
                    require(magic == b"DPW1" and remaining <= 8 << 20)
                    header.clear()
                n = min(remaining, len(data))
                remaining -= n
                data = data[n:]
                if remaining == 0:
                    yield opcode

        return feed

    def request(self, data):
        for op in self.up(data):
            # HELLO, STAGE_PACKED_KSK, REGISTER_PACKED_GROUP, QUERY_PACKED_MULTI.
            # These four opcodes always have exactly one reply.
            require(op in (1, 14, 18, 19) and len(self.pending) < 128)
            self.pending.append(op)

    def reply(self, data):
        for op in self.down(data):
            require(op == 100 and self.pending)
            if self.pending.popleft() == 19:
                self.answered += 1


class RPC:
    """One configured operator RPC. No redirects, proxy discovery or frame logging."""
    def __init__(self, url, chain):
        u = urlsplit(url)
        local = u.hostname == "127.0.0.1" and u.scheme == "http"
        require(chain in NETWORKS and (local or (chain == 11155111 and u.scheme == "https")))
        require(u.hostname and not (u.fragment or u.username or u.password))
        self.uri = u
        self.local = local

    def request(self, method, params):
        conn = http.client.HTTPConnection if self.local else http.client.HTTPSConnection
        u = self.uri
        httpc = conn(u.hostname, u.port, timeout=8)
        try:
            body = json.dumps(dict(jsonrpc="2.0", id=1, method=method, params=params))
            target = (u.path or "/") + ("?" + u.query if u.query else "")
            httpc.request("POST", target, body, {"Content-Type": "application/json"})
            response = httpc.getresponse()
            require(response.status == 200)
            data = response.read(524289)
            require(len(data) <= 524288)
            reply = json.loads(data)
            require(reply["id"] == 1 and "error" not in reply)
            return reply["result"]
        except (http.client.HTTPException, OSError, TypeError, ValueError, RecursionError, KeyError):
            raise Refused from None
        finally:
            httpc.close()

    async def __call__(self, method, *params):
        async with asyncio.timeout(12):
            return await asyncio.to_thread(self.request, method, params)


class Lease(NamedTuple):
    payer: bytes
    ticks: int
    expiry: int
    scope: bytes
    root: bytes
    paid: int
    closed: bool
    refunded: bool

    def verify(self, frame, tick, owner):
        require(len(frame) == 108 and 1 <= tick <= self.ticks)
        domain = turbo(b"DRGPWDOM/1" + struct.pack("<QQQ", self.ticks, 1, self.expiry) +
                       owner + self.scope)
        app = turbo(b"DRGPAYW/v1" + self.root + domain)
        require(frame[:76] == b"DTIK0001" + app + self.scope + struct.pack("<I", tick))
        preimage = frame[76:]
        for _ in range(tick):
            preimage = turbo(b"DRGPW12\x01" + domain + preimage)
        require(hmac.compare_digest(preimage, self.root))


class Escrow:
    def __init__(self, config):
        self.chain = config["chain_id"]
        self.rpc = RPC(config["rpc"], self.chain)
        self.network = NETWORKS[self.chain]
        self.safe = "safe" if self.chain == 11155111 else "latest"
        self.early_ticks = config.get("early_ticks", 0)
        require(type(self.early_ticks) is int and self.early_ticks in (0, 4))
        self.worker = unhex(config["worker"], 20).rjust(32, b"\x00")
        self.p12 = unhex(config["p12"], 20).rjust(32, b"\x00")
        self.contract = unhex(config["escrow"], 20).rjust(32, b"\x00")
        self.code_hash = unhex(config["code_hash"], 32)
        self.price = int(config["unit_price"])
        self.owner = unhex("0x" + config["worker_owner"], 32)
        require(self.owner != ZERO and 0 < self.price <= (2**256-1) // 16)
        self.model = bytes.fromhex(bw.MODEL_SHA)
        self.address = encode(self.contract[12:])
        self.signer = encode(self.worker[12:])

    async def call(self, signature, arg=b"", block="latest", size=32):
        payload = digest(signature.encode())[:4] + arg
        tx = dict(to=self.address, data=encode(payload))
        return unhex(await self.rpc("eth_call", tx, block), size)

    async def pin(self, getters=False):
        require(qty(await self.rpc("eth_chainId")) == self.chain)
        tag = self.safe
        for address, expected in ((self.address, self.code_hash), (encode(self.p12[12:]), P12_HASH)):
            code = unhex(await self.rpc("eth_getCode", address, tag))
            require(code and digest(code) == expected)
        if getters:
            for name, expected in (("worker", self.worker), ("workerOwner", self.owner),
                                   ("p12", self.p12), ("modelSha256", self.model),
                                   ("weiPerTick", word(self.price))):
                require(await self.call(name+"()", block=tag) == expected)
        latest = await self.rpc("eth_getBlockByNumber", "latest", False)
        stamp = qty(latest["timestamp"])
        if self.chain == 11155111:
            require(-60 <= time.time() - stamp <= 180)
        return stamp, qty(latest["baseFeePerGas"])

    async def lease(self, channel, block, *, allow_missing=False):
        raw = await self.call("leases(bytes32)", channel, block, 256)
        if allow_missing and raw == bytes(256):
            return None
        payer, ticks, expiry, scope, root, paid, closed, refunded = struct.unpack("32s"*8, raw)
        require(payer[:12] == bytes(12) and payer not in (ZERO, self.worker))
        require(scope != ZERO and root != ZERO and digest(scope + root) == channel)
        require(closed in (ZERO, word(1)) and refunded in (ZERO, word(1)))
        cap, until, earned = (int.from_bytes(v, "big") for v in (ticks, expiry, paid))
        require(cap in bw.TICK_CAPS and until < 2**64 and earned <= cap)
        return Lease(payer, cap, until, scope, root, earned, closed != ZERO, refunded != ZERO)

    async def inclusion(self, txid, channel, nonce):
        # A wallet may see an inclusion one slot before our own provider.
        # Never fall back to evidence supplied by the buyer.
        for attempt in range(7):
            receipt = await self.rpc("eth_getTransactionReceipt", txid)
            if receipt is not None:
                tx = await self.rpc("eth_getTransactionByHash", txid)
                if tx is not None:
                    break
            require(attempt < 6)
            await asyncio.sleep(2)
        require(receipt["transactionHash"] == txid and qty(receipt["status"]) == 1)
        height = receipt["blockNumber"]
        block_hash = receipt["blockHash"]
        index = qty(receipt["transactionIndex"])
        require(qty(height) > 0 and unhex(block_hash, 32) != ZERO)
        lease = await self.lease(channel, height)
        # Sepolia can also emit a protocol-level native transfer log.
        logs = [log for log in receipt["logs"] if unhex(log["address"], 20) == self.contract[12:]]
        require(lease.ticks == 4 and len(logs) == 1)
        require(tx and tx["hash"] == txid and qty(tx["chainId"]) == self.chain)
        for obj in (tx, receipt):
            require(unhex(obj["from"], 20) == lease.payer[12:] and obj["to"] == self.address)
        terms = word(lease.ticks) + word(lease.expiry)
        selector = digest(b"open(bytes32,bytes32,uint64,uint64)")[:4]
        require(qty(tx["value"]) == self.price * lease.ticks
                and unhex(tx["input"]) == selector + nonce + lease.root + terms)
        log = logs[0]
        topics = [digest(b"Opened(bytes32,address,uint64,uint64)"), channel, lease.payer]
        require(log["removed"] is False and log["transactionHash"] == txid
                and log["address"] == self.address and log["topics"] == list(map(encode, topics))
                and unhex(log["data"]) == terms)
        for obj in (tx, log):
            require(obj["blockHash"] == block_hash and obj["blockNumber"] == height
                    and qty(obj["transactionIndex"]) == index)
        require(await self.lease(channel, "latest") == lease)
        block = await self.rpc("eth_getBlockByNumber", height, False)
        require(block and block["number"] == height and block["hash"] == block_hash
                and index < len(block["transactions"]) and block["transactions"][index] == txid)
        # Bound the wait for a safe expiry if a reorg removes the deposit.
        require(lease.expiry <= qty(block["timestamp"]) + 7200)
        return lease, dict(tx=txid, height=height, block=block_hash, payer=encode(lease.payer[12:]),
                           nonce=qty(tx["nonce"]), expiry=lease.expiry)

    async def authenticate(self, grant):
        g = json.loads(grant)
        require(type(g) is dict)
        txid = None
        if self.early_ticks and "fundingTx" in g:
            txid = encode(unhex(g.pop("fundingTx"), 32))
        require(set(g) == {"version", "network", "escrow", "channel", "admissionSecret"})
        require(type(g["version"]) is int and g["version"] == 1 and g["network"] == self.network
                and unhex(g["escrow"], 20) == self.contract[12:])
        secret = unhex(g["admissionSecret"], 32)
        channel = unhex(g["channel"], 32)
        require(secret != ZERO and channel != ZERO)
        stamp, base = await self.pin()
        early = None
        nonce = hashlib.sha256(secret).digest()
        if txid:
            lease, early = await self.inclusion(txid, channel, nonce)
        else:
            lease = await self.lease(channel, "latest")
        require(not (lease.closed or lease.refunded or lease.paid)
                and lease.expiry >= max(stamp, int(time.time())) + MIN_REMAINING)
        # Never pass the bearer secret to RPC or disk. Authenticate independent
        # of the publicly visible transaction, against the pinned runtime.
        scope = digest(b"DRGFI/ETH/DTIK/v1".ljust(32, b"\x00") + word(self.chain) +
                       self.contract + lease.payer + self.worker + self.owner + self.model +
                       nonce + word(self.price))
        require(hmac.compare_digest(lease.scope, scope))
        # The wallet and operator can use different RPC nodes. After proof
        # of the bearer secret, allow a short bounded catch-up of the safe
        # view. A wallet receipt or a latest-only read cannot admit work.
        if not early and self.safe != "latest":
            for attempt in range(6):
                try:
                    safe = await self.lease(channel, self.safe)
                    break
                except Refused:
                    if attempt == 5:
                        raise
                    await asyncio.sleep(4)
            require(safe == lease and await self.lease(channel, "latest") == lease)
            require(lease.expiry >= int(time.time()) + MIN_REMAINING)
        return channel, lease, base, early

    async def confirm_early(self, channel, admitted):
        # A channel commits to the scope and payment root, but the contract
        # also accepts different tick counts or deadlines at the same key.
        head = await self.rpc("eth_getBlockByNumber", self.safe, False)
        require(qty(head["number"]) >= qty(admitted["height"]))
        safe = await self.lease(channel, self.safe, allow_missing=True)
        latest = await self.lease(channel, "latest", allow_missing=True)
        if safe is not None:
            require(latest == safe)
            if (safe.ticks == 4 and safe.expiry == admitted["expiry"]
                    and encode(safe.payer[12:]) == admitted["payer"]):
                return latest
            # A different safe opening has permanently consumed this key.
        else:
            require(latest is None)
            # No receipt or an empty read alone is not evidence of loss.
            # A pending transaction can still be re-included after a reorg.
            if qty(head["timestamp"]) < admitted["expiry"]:
                nonce = await self.rpc("eth_getTransactionCount", admitted["payer"], self.safe)
                require(qty(nonce) > admitted["nonce"])
        original = await self.rpc("eth_getBlockByNumber", admitted["height"], False)
        require(original and original["number"] == admitted["height"]
                and unhex(original["hash"], 32) != ZERO and original["hash"] != admitted["block"]
                and admitted["tx"] not in original["transactions"])
        return None


class Operator(bw.Operator):
    control_path = "/eth/bonsai/control"
    compute_path = "/eth/bonsai/compute"
    offer_paths = ("/offer", "/v1/eth/inference/offer")

    def pinned_files(self):
        return [bw.fingerprint(p) for p in (self.key, self.model, self.worker,
                                           self.root/"signer.key", self.root/"deployment.json")]

    async def prepare(self):
        bw.private(self.key, 57)
        bw.private(self.root/"signer.key", 32)
        self.files = self.pinned_files()
        self.leases.mkdir(mode=0o700, exist_ok=True)
        bw.sync_dir(self.root)
        self.pins = await self.identify()
        self.bank = e = Escrow(json.loads((self.root/"deployment.json").read_bytes()))
        self.account = Account.from_key((self.root/"signer.key").read_bytes())
        require(self.account.address.lower() == e.signer)
        require(self.bind is None or e.chain == 11155111)

    def status(self):
        try:
            if self.files != self.pinned_files():
                return "offline"
        except OSError:
            return "offline"
        if self.pending_claim:
            return "settlement_pending"
        if self.occupied():
            return "busy"
        return "ready" if 0 <= time.time() - self.ready_at < 60 else "offline"

    def offer(self):
        status = self.status()
        public = dict(version=1, status=status, available=status == "ready",
                      observed_unix_s=int(time.time()))
        if not public["available"]:
            return public
        e = self.bank
        if e.early_ticks:
            public["early_ticks"] = e.early_ticks
        return dict(**public, checked_unix_s=self.ready_at, **self.pins,
                    model="Ternary-Bonsai-2-2B", model_sha256=bw.MODEL_SHA,
                    network=e.network, chain_id=e.chain, pool=e.address, worker=e.signer,
                    p12=encode(e.p12[12:]), worker_owner=e.owner.hex(),
                    unit_price=str(e.price), max_ticks=max(bw.TICK_CAPS),
                    ticks_per_token=bw.TICKS_PER_TOKEN, asset=ZERO.hex(),
                    endpoint="wss://fi-demo.dregg.pro/eth/bonsai")

    def reserved(self):
        # Never release a reservation. Bound *lifetime* spend even if a
        # process is lost mid-submission, a transaction fails or ETH returns.
        total = 0
        for path in self.leases.glob("*/claim.json"):
            gas = json.loads(path.read_bytes())["gas"]
            require(type(gas) is int and 21000 <= gas <= MAX_GAS)
            total += gas * MAX_FEE
        return total

    def issued(self):
        # The dedicated Sepolia signer starts at zero. Refuse to authorize
        # fresh spending after a rolled-back snapshot or unrelated signing.
        nonces = []
        for path in self.leases.glob("*/claim.json"):
            loss = path.parent / "expired.json"
            if loss.exists() and json.loads(loss.read_bytes())["nonce_used"] is False:
                continue
            nonces.append(json.loads(path.read_bytes())["nonce"])
        require(sorted(nonces) == list(range(len(nonces))))
        return len(nonces)

    async def idle_nonce(self):
        e = self.bank
        nonce = qty(await e.rpc("eth_getTransactionCount", e.signer, "latest"))
        require(qty(await e.rpc("eth_getTransactionCount", e.signer, "pending")) == nonce)
        return nonce

    async def capacity(self, base):
        e = self.bank
        next_cost = MAX_GAS * MAX_FEE
        require(base < MAX_FEE and self.reserved() + next_cost <= BUDGET)
        require(qty(await e.rpc("eth_getBalance", e.signer, "latest")) >= next_cost)
        nonce = await self.idle_nonce()
        if e.chain == 11155111:
            require(self.issued() == nonce)
        return nonce

    async def stage(self, grant, staging):
        async with asyncio.timeout(45):
            channel, lease, base, early = await self.bank.authenticate(grant)
            await self.capacity(base)
        # The supervisor holds its exclusive operator lock and single job
        # slot. No yield between this durable gate and the directory rename.
        require(not any((d/"early.json").exists() and not self.finished(d)
                        for d in self.leases.iterdir() if bw.HEX.fullmatch(d.name)))
        directory = staging/channel.hex()
        require(self.files == self.pinned_files())
        self.lease = lease
        self.progress = Progress()
        # Even a zero-tick disconnect consumes this admission. Never store
        # the bearer credential. Publish the risk record with zero credit.
        directory.mkdir(mode=0o700)
        if early:
            record(directory/"early.json", **early)
        persist(directory/"credit", channel + bytes([0]))
        return directory, self.lease.ticks

    async def deliver(self, directory, voucher, tick):
        require(self.progress.answered == tick * 24 and time.time() < self.lease.expiry)
        self.lease.verify(voucher, tick, self.bank.owner)
        channel = bytes.fromhex(directory.name)
        require((directory/"credit").read_bytes() == channel + bytes([tick-1]))
        persist(directory/"earned", voucher)
        persist(directory/"credit", channel + bytes([tick]))
        return bytes([tick])

    def sign(self, data, gas, nonce):
        # No general transaction signing interface. Always pay zero value and
        # call only the pinned contract on the pinned test chain.
        require(type(gas) is int and 21000 <= gas <= MAX_GAS)
        require(type(nonce) is int and 0 <= nonce < 2**64)
        return self.account.sign_transaction(dict(
            type=2, chainId=self.bank.chain, nonce=nonce, to=self.bank.contract[12:],
            value=0, data=data, gas=gas, maxFeePerGas=MAX_FEE,
            maxPriorityFeePerGas=10_000_000))

    async def expire(self, directory, channel, lease):
        # A missing receipt alone cannot retire work. Prove the collection
        # window has actually closed and the worker received nothing.
        e = self.bank
        head = await e.rpc("eth_getBlockByNumber", e.safe, False)
        require(qty(head["timestamp"]) >= lease.expiry)
        observed = await e.lease(channel, e.safe)
        require(observed.expiry == lease.expiry and observed.paid == 0)
        journal = directory/"claim.json"
        used = False
        if journal.exists():
            entry = json.loads(journal.read_bytes())
            nonce = await self.idle_nonce()
            txid = entry["hash"]
            receipt = await e.rpc("eth_getTransactionReceipt", txid)
            if receipt is None:
                require(nonce == entry["nonce"])
                require(await e.rpc("eth_getTransactionByHash", txid) is None)
            else:
                require(nonce == entry["nonce"] + 1 and receipt["transactionHash"] == txid
                        and qty(receipt["status"]) == 0
                        and qty(receipt["blockNumber"]) <= qty(head["number"]))
                used = True
        # Never return the gas reservation, even for a lost submission.
        record(directory/"expired.json", nonce_used=used, observed_block=head["number"])
        self.ready_at = 0
        bw.LOG.warning("ETH collection expired unpaid")

    @staticmethod
    def finished(directory):
        return any((directory/name).exists() for name in
                   ("settled.json", "expired.json", "orphaned.json", "unearned.json"))

    async def collect(self, directory):
        early = directory/"early.json"
        if self.finished(directory) or not (early.exists() or (directory/"earned").exists()):
            return
        e = self.bank
        channel = bytes.fromhex(directory.name)
        journal = directory/"claim.json"
        stamp, base = await e.pin()
        if early.exists():
            lease = await e.confirm_early(channel, json.loads(early.read_bytes()))
            if lease is None:
                require(not journal.exists())
                record(directory/"orphaned.json", paid=False)
                bw.LOG.warning("Early ETH funding displaced before safe confirmation")
                return
            if not (directory/"earned").exists():
                record(directory/"unearned.json", paid=False)
                return
        else:
            lease = await e.lease(channel, "latest")
        voucher = (directory/"earned").read_bytes()
        tick = int.from_bytes(voucher[72:76], "little")
        lease.verify(voucher, tick, e.owner)
        if not lease.paid and stamp >= lease.expiry:
            await self.expire(directory, channel, lease)
            return
        data = digest(b"collect(bytes32,bytes)")[:4] + channel + word(64) + word(108) + voucher.ljust(128, b"\x00")
        require(self.files == self.pinned_files())
        if journal.exists():
            entry = json.loads(journal.read_bytes())
        else:
            require(not lease.closed and max(stamp, time.time()) + SUBMIT_MARGIN < lease.expiry)
            nonce = await self.capacity(base)
            tx = dict(to=e.address, data=encode(data), **{"from": e.signer})
            estimate = qty(await e.rpc("eth_estimateGas", tx))
            gas = (estimate*5 + 3)//4
            require(time.time() + SUBMIT_MARGIN < lease.expiry)
            signed = self.sign(data, gas, nonce)
            entry = dict(gas=gas, nonce=nonce, hash=encode(signed.hash))
            record(journal, **entry)

        # Replay the same signed bytes across timeouts, never a new nonce.
        txid = entry["hash"]
        receipt = await e.rpc("eth_getTransactionReceipt", txid)
        if receipt is None:
            require(not lease.closed and stamp < lease.expiry)
            known = await e.rpc("eth_getTransactionByHash", txid)
            if known is None:
                require(await self.idle_nonce() == entry["nonce"])
                latest = await e.rpc("eth_getBlockByNumber", "latest", False)
                require(max(time.time(), qty(latest["timestamp"])) + SUBMIT_MARGIN < lease.expiry)
                signed = self.sign(data, entry["gas"], entry["nonce"])
                require(encode(signed.hash) == txid)
                require(await e.rpc("eth_sendRawTransaction", encode(signed.raw_transaction)) == txid)
                # Propagation isn't inclusion, even on Anvil. Try once after
                # a short delay, then let refresh reconcile the same claim.
                await asyncio.sleep(0.2 if e.chain == 31337 else 10)
            receipt = await e.rpc("eth_getTransactionReceipt", txid)
        require(receipt and receipt["transactionHash"] == txid and qty(receipt["status"]) == 1)
        paid = await e.lease(channel, e.safe)
        require(paid.closed and paid.paid == tick)
        record(directory/"settled.json", hash=txid, tick=tick, wei=str(tick*e.price))
        self.ready_at = 0
        bw.LOG.info("Confirmed ETH collection")


    async def refresh(self):
        pinned = False
        while True:
            try:
                async with asyncio.timeout(60):
                    if not pinned:
                        await self.bank.pin(getters=True)
                        pinned = True
                    if self.pending_claim:
                        async with self.job:
                            for directory in self.leases.iterdir():
                                if bw.HEX.fullmatch(directory.name):
                                    await self.collect(directory)
                            self.pending_claim = False
                    _, base = await self.bank.pin()
                    await self.capacity(base)
                    self.ready_at = int(time.time())
            except (OSError, Refused, TimeoutError, TypeError, ValueError, KeyError):
                self.ready_at = 0
                bw.LOG.warning("ETH collection or readiness check pending")
            await asyncio.sleep(10 if not self.ready_at else 30)


async def main():
    os.umask(0o077)
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("check", "serve"))
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--port", type=int, default=47925)
    parser.add_argument("--tailnet", action="store_true")
    args = parser.parse_args()
    root = args.root.resolve(strict=True)
    require(root.stat().st_uid == os.getuid() and not root.stat().st_mode & 0o077)
    addresses = ("100.64.0.1", "100.64.0.3") if args.tailnet else ()
    service = Operator(root, args.model.resolve(strict=True), *addresses)
    with (root/"operator.lock").open("a") as lock:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        if args.action == "check":
            await service.prepare()
            _, base = await service.bank.pin(getters=True)
            await service.capacity(base)
            print(json.dumps(service.pins))
        else:
            await service.run(args.port)


if __name__ == "__main__":
    logging.basicConfig(level=logging.INFO)
    logging.getLogger("websockets").setLevel(logging.CRITICAL)
    asyncio.run(main())
