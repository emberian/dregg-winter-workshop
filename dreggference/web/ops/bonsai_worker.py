"""Serve one funded R1 lease of 1–4 tokens per isolated Vulkan process. Python 3.11+, websockets 15."""
import argparse
import asyncio
from contextlib import asynccontextmanager
import fcntl
import hashlib
import hmac
from http import HTTPStatus
import json
import logging
import os
from pathlib import Path
import re
import resource
import signal
import socket
import stat
import struct
import tempfile
import time

from websockets.asyncio.server import serve
from websockets.exceptions import ConnectionClosed

MODEL_SHA = "36061ad406df8a4903a6db005be350c50fabfaf717f9ef0acf4b76adcd9929fa"
POOL = "BYu5TXc1CJLw1Z5GjFmAauyXVNuQ7CrpGx6PH4HY5Bwc"
POOL_ID = "5b44915c71bb70797d952473313475f8e4a501cfdc8ca508d14c5358d21b047a"
CONTROL = "/bonsai/control"
COMPUTE = "/bonsai/compute"
# Native clients omit Origin. Browser connections must come from this exact site.
WS_ORIGINS = (None, "https://fi-demo.dregg.pro")
TICKS_PER_TOKEN = 4
TICK_CAPS = (4, 8, 12, 16)
HEX = re.compile("[0-9a-f]{64}")
LOG = logging.getLogger("bonsai")


class Refused(Exception):
    pass


def require(ok):
    if not ok:
        raise Refused


def private(path, size):
    st = path.lstat()
    require(st.st_uid == os.getuid() and stat.S_ISREG(st.st_mode)
            and not st.st_mode & 0o077 and st.st_size == size)


def sponsor_record(path):
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as f:
        meta = os.fstat(f.fileno())
        require(meta.st_uid == os.getuid() and stat.S_ISREG(meta.st_mode)
                and not meta.st_mode & 0o077 and meta.st_size <= 100)
        return f.read(101), meta.st_mtime_ns


def sync_dir(path):
    fd = os.open(path, os.O_DIRECTORY | os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


async def stop(child):
    if child.returncode is None:
        try:
            await asyncio.wait_for(child.wait(), 2)
        except TimeoutError:
            child.kill()
            await child.wait()


@asynccontextmanager
async def worker(binary, model, key, credit=None, ticks=None):
    # The GPU process has no TCP listener. Pass a connected Unix stream and
    # only public model data, worker identity, and a private operator credit path.
    args = [binary, "--private-socket", "--model", model, "--key-file", key,
            "--mode", "stream", "--model-id", "1", "--threads", "2",
            "--max-packed-groups", "96", "--max-frame-mb", "8",
            "--handshake-timeout-ms", "60000"]
    if credit is not None:
        require(ticks in TICK_CAPS)
        args += ["--pool5-window", credit, "--pool5-ticks", str(ticks)]
    parent, child = socket.socketpair()
    with parent, child:
        process = await asyncio.create_subprocess_exec(
            *args, stdin=child, stdout=asyncio.subprocess.DEVNULL)
        child.close()
        try:
            reader, writer = await asyncio.open_unix_connection(sock=parent)
            try:
                yield reader, writer
            finally:
                writer.close()
        finally:
            await stop(process)


async def hello(reader, writer):
    # A local HELLO probes the linked Vulkan build and returns only public
    # verification material. No query, sketch, payment or signing is needed.
    writer.write(struct.pack("<4sIQI", b"DPW1", 1, 4, 1))
    await writer.drain()
    magic, code, size = struct.unpack("<4sIQ", await reader.readexactly(16))
    require(magic == b"DPW1" and code == 100 and 1437 <= size <= 4096)
    reply = await reader.readexactly(size)
    n, = struct.unpack_from("<I", reply)
    require(n + 1437 == size and b"vulkan" in reply[4:n + 4].lower())
    ed, manifest, digest, pq = struct.unpack("<57s32s32s1312s", reply[n + 4:])
    require(hashlib.sha256(pq).digest() == digest and manifest == bytes(32))
    return dict(worker_ed448_pk=ed.hex(), worker_mldsa44_hash=digest.hex())


async def tab(binary, action, directory, payload=b""):
    # Only inference-tab parses wallet openings and publishes credit. Keep all
    # of its inputs and diagnostics off the access log, including failed grants.
    proc = await asyncio.create_subprocess_exec(
        binary, action, directory, stdin=asyncio.subprocess.PIPE,
        stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.DEVNULL)
    try:
        async with asyncio.timeout(180 if action == "collect" else 45):
            out, _ = await proc.communicate(payload)
        require(proc.returncode == 0)
        return out
    finally:
        await stop(proc)


async def message(ws, timeout=15):
    async with asyncio.timeout(timeout):
        body = await ws.recv()
        require(isinstance(body, bytes))
        return body


async def bridge(ws, reader, writer, tokens, progress=None):
    # The Rust and C++ ends enforce DPW1 framing. Cap aggregate traffic as
    # well as message sizes; a complete R1 pass uses <3 MiB up, <5 MiB down.
    async def upstream():
        remaining = (4 << 20) * tokens
        async for data in ws:
            require(isinstance(data, bytes) and 0 < len(data) <= remaining)
            remaining -= len(data)
            if progress:
                progress.request(data)
            writer.write(data)
            await writer.drain()

    async def downstream():
        remaining = (8 << 20) * tokens
        while data := await reader.read(65536):
            remaining -= len(data)
            require(remaining >= 0)
            if progress:
                progress.reply(data)
            await ws.send(data)

    tasks = [asyncio.create_task(pump()) for pump in (upstream, downstream)]
    try:
        done, _ = await asyncio.wait(tasks, return_when=asyncio.FIRST_COMPLETED)
        for task in done:
            task.result()
    finally:
        for task in tasks:
            task.cancel()
        await asyncio.gather(*tasks, return_exceptions=True)


def fingerprint(path):
    st = path.stat()
    return st.st_dev, st.st_ino, st.st_size, st.st_ctime_ns


class Operator:
    control_path = CONTROL
    compute_path = COMPUTE
    offer_paths = ("/offer", "/v1/inference/offer")
    progress = None

    def __init__(self, root, model, bind=None, peer=None):
        self.root = root
        self.leases = root / "leases"
        self.key = root / "worker.key"
        self.model = model
        self.worker = root.parent / "bin" / "llama-dark-pouw-worker"
        self.tab = root.parent / "bin" / "inference-tab"
        self.bind = bind
        self.peer = peer
        self.job = asyncio.Lock()
        self.pending = None
        self.compute_ws = None
        self.ready_at = 0
        self.pending_claim = False
        self.outstanding = set()

    def pinned_files(self):
        return [fingerprint(path) for path in (
            self.model, self.key, self.worker, self.tab, self.root / "deployment.json")]

    async def identify(self):
        original = fingerprint(self.model)
        with self.model.open("rb") as f:
            require(hashlib.file_digest(f, "sha256").hexdigest() == MODEL_SHA)
        require(original == fingerprint(self.model))
        async with asyncio.timeout(30):
            async with worker(self.worker, self.model, self.key) as stream:
                pins = await hello(*stream)
        private(self.key, 57)
        return pins

    async def prepare(self):
        private(self.key, 57)
        private(self.root / "owner.prf", 32)
        self.leases.mkdir(mode=0o700, exist_ok=True)
        self.files = self.pinned_files()
        self.owner = self.owner_id()
        self.pins = await self.identify()
        self.config = json.loads((self.root / "deployment.json").read_bytes())
        require(self.config["pool_id"] == POOL_ID
                and type(self.config["max_ticks"]) is int and self.config["max_ticks"] in TICK_CAPS
                and HEX.fullmatch(self.config["worker_owner"])
                and type(self.config["unit_price"]) is int and self.config["unit_price"] == 1)

    def ready(self):
        return self.status() == "ready"

    def status(self):
        # Report the service state, never a lease, balance, tick or purchaser.
        try:
            if self.files != self.pinned_files() or self.owner != self.owner_id():
                return "offline"
        except OSError:
            return "offline"
        if self.pending_claim:
            return "settlement_pending"
        if self.occupied():
            return "busy"
        sponsor = self.sponsor_status()
        if sponsor != "ready":
            return sponsor
        return "ready" if 0 <= time.time() - self.ready_at < 60 else "offline"

    def occupied(self):
        # Isolated payment supervisors sharing the same GPU identity use
        # hard links to worker.key. A probe never waits on another lease.
        if self.job.locked():
            return True
        try:
            with self.key.open("rb") as gpu:
                fcntl.flock(gpu, fcntl.LOCK_SH | fcntl.LOCK_NB)
        except OSError:
            return True
        return False

    def sponsor_status(self):
        # The next delivery index may move after settlement. Observe the
        # previous spend first, even if its sponsor stopped heartbeating.
        try:
            latest = 0
            for directory in self.outstanding:
                receipt, settled_time = sponsor_record(directory / "settled.signature")
                require(re.fullmatch(rb"[1-9A-HJ-NP-Za-km-z]{80,88}\n", receipt))
                latest = max(latest, settled_time)
        except (OSError, Refused):
            return "settlement_pending"
        try:
            record, ready_time = sponsor_record(self.root / "sponsor.ready")
            require(re.fullmatch(rb"[0-9]{10}\n", record))
            require(0 <= time.time() - int(record) < 60)
            # A fast settlement can exhaust the remaining budget before the
            # previous heartbeat expires. Require a fresh capacity decision.
            require(ready_time > latest)
        except (OSError, Refused):
            return "sponsor_waiting"
        self.outstanding.clear()
        return "ready"

    def owner_id(self):
        # New lease hard links change ctime, but never file contents or identity.
        st = (self.root / "owner.prf").stat()
        return st.st_dev, st.st_ino, st.st_mode, st.st_uid, st.st_size, st.st_mtime_ns

    def offer(self):
        status = self.status()
        public = dict(version=1, status=status, available=status == "ready",
                      observed_unix_s=int(time.time()))
        if not public["available"]:
            return public
        return dict(**public, checked_unix_s=self.ready_at,
                    model="Ternary-Bonsai-2-2B", model_sha256=MODEL_SHA,
                    **self.pins, worker_owner=self.config["worker_owner"],
                    unit_price=str(self.config["unit_price"]), max_ticks=self.config["max_ticks"],
                    ticks_per_token=TICKS_PER_TOKEN, asset="0" * 64, network="solana-devnet",
                    pool=POOL, endpoint="wss://fi-demo.dregg.pro/bonsai")

    async def stage(self, grant, staging):
        # Commitment is only a directory key here. The Rust admission check
        # independently recomputes it and authenticates the live bank leaf.
        request = json.loads(grant)["request"]
        commitment = request["commitment"]
        require(HEX.fullmatch(commitment))
        # The configured cap can exceed the amount actually reserved. The
        # mailbox checks the exact terms and funded amount of this grant.
        require(request["max_ticks"] in tuple(map(str, TICK_CAPS)))
        ticks = int(request["max_ticks"])
        require(ticks <= self.config["max_ticks"])
        require(not (self.leases / commitment).exists())
        directory = staging / commitment
        directory.mkdir(mode=0o700)
        (directory / "deployment.json").write_bytes((self.root / "deployment.json").read_bytes())
        os.link(self.root / "owner.prf", directory / "owner.prf")
        require(await tab(self.tab, "admit", directory, grant) == bytes([0]))
        return directory, ticks

    async def admit(self, grant, gpu=None):
        # Do the bank check before holding the other chain's GPU slot. The
        # first authenticated request reserves the GPU and publishes its
        # one-use commitment. Losing the race leaves the grant retryable.
        with tempfile.TemporaryDirectory(dir=self.root) as staging:
            directory, ticks = await self.stage(grant, Path(staging))
            dest = self.leases / directory.name
            require(not dest.exists())
            require((directory / "credit").read_bytes() == bytes.fromhex(directory.name) + bytes([0]))
            if gpu is not None:
                fcntl.flock(gpu, fcntl.LOCK_EX | fcntl.LOCK_NB)
            sync_dir(directory)
            directory.rename(dest)
            sync_dir(self.leases)
        return dest, ticks

    async def collect(self, directory):
        if (directory / "earned").exists() and not (directory / "settlement.json").exists():
            await tab(self.tab, "collect", directory)
            require((directory / "settlement.json").is_file())
            LOG.info("Stored a settlement package")
        if (directory / "settlement.json").exists():
            self.outstanding.add(directory)

    async def refresh(self):
        # Restart after an interrupted collection without reopening paid work.
        while True:
            try:
                if self.pending_claim:
                    async with self.job:
                        for directory in self.leases.iterdir():
                            if HEX.fullmatch(directory.name):
                                await self.collect(directory)
                        self.pending_claim = False
                # The registered verifier can be several MiB. Don't poll it
                # without a sponsor. The check only reads the operator root,
                # while an active buyer uses a distinct, per-lease lock.
                if self.sponsor_status() != "ready":
                    self.ready_at = 0
                    await asyncio.sleep(5)
                    continue
                await tab(self.tab, "check", self.root)
                self.ready_at = int(time.time())
            except (OSError, Refused, TimeoutError):
                self.ready_at = 0
                LOG.warning("Settlement or readiness check pending")
            await asyncio.sleep(45)

    async def deliver(self, directory, voucher, tick):
        return await tab(self.tab, "deliver", directory, voucher)

    async def control(self, ws):
        request = await message(ws)
        require(32 < len(request) <= 16384 + 32 and self.ready())
        grant, nonce = request[:-32], request[-32:]
        require(nonce != bytes(32))
        async with self.job:
            directory = None
            try:
                with self.key.open("rb") as gpu:
                    directory, ticks = await self.admit(grant, gpu)
                    await self.stream(ws, directory, ticks, nonce)
            finally:
                if directory is not None:
                    # A timeout during collect also leaves the retry gate closed.
                    self.pending_claim = True
                    try:
                        await self.collect(directory)
                        self.pending_claim = False
                    except (OSError, Refused, TimeoutError):
                        LOG.warning("Collection pending, admissions suspended")

    async def stream(self, ws, directory, ticks, nonce):
        credit = directory / "credit"
        async with worker(self.worker, self.model, self.key, credit, ticks) as stream:
            async with asyncio.timeout(30):
                require(await hello(*stream) == self.pins)
            self.pending = nonce, stream, ticks // TICKS_PER_TOKEN
            try:
                await ws.send(bytes([0]))
                for tick in range(1, ticks + 1):
                    voucher = await message(ws, timeout=300)
                    require(len(voucher) == 108 and self.pending is None)
                    ack = await self.deliver(directory, voucher, tick)
                    require(ack == bytes([tick]))
                    require(credit.read_bytes() == bytes.fromhex(directory.name) + ack)
                    await ws.send(ack)
            finally:
                self.pending = None
                if self.compute_ws is not None:
                    await self.compute_ws.close()

    async def compute(self, ws):
        supplied = await message(ws)
        require(self.pending is not None and hmac.compare_digest(supplied, self.pending[0]))
        _, (reader, writer), tokens = self.pending
        self.pending = None
        self.compute_ws = ws
        try:
            await bridge(ws, reader, writer, tokens, self.progress)
        finally:
            writer.close()
            if self.compute_ws is ws:
                self.compute_ws = None

    async def request(self, ws, request):
        # Match the socket peer directly; never trust forwarding headers.
        local = ws.local_address[0] == ws.remote_address[0] == "127.0.0.1"
        private_link = ws.local_address[0] == self.bind and ws.remote_address[0] == self.peer
        if not (local or private_link):
            return ws.respond(HTTPStatus.FORBIDDEN, "Forbidden")
        if request.path in self.offer_paths:
            response = ws.respond(HTTPStatus.OK, json.dumps(self.offer()))
            response.headers["Cache-Control"] = "no-store"
            del response.headers["Content-Type"]  # websockets appends on assignment
            response.headers["Content-Type"] = "application/json"
            return response
        if request.path not in (self.control_path, self.compute_path):
            return ws.respond(HTTPStatus.NOT_FOUND, "Not found")
        if ((request.path == self.control_path and not self.ready())
                or (request.path == self.compute_path and self.pending is None)):
            return ws.respond(HTTPStatus.SERVICE_UNAVAILABLE, "Unavailable")

    async def handle(self, ws):
        try:
            async with asyncio.timeout(600):
                if ws.request.path == self.control_path:
                    await self.control(ws)
                else:
                    await self.compute(ws)
        except ConnectionClosed:
            pass
        except (OSError, ValueError, TypeError, KeyError, RecursionError, Refused, TimeoutError,
                asyncio.IncompleteReadError):
            await ws.close(1008, "Request refused")

    async def run(self, port):
        await self.prepare()
        stop_event = asyncio.Event()
        for sig in (signal.SIGINT, signal.SIGTERM):
            asyncio.get_running_loop().add_signal_handler(sig, stop_event.set)
        hosts = ["127.0.0.1"]
        if self.bind is not None:
            hosts.append(self.bind)
        self.pending_claim = True
        async with serve(self.handle, hosts, port, process_request=self.request,
                         origins=WS_ORIGINS, compression=None, max_size=65536, max_queue=8,
                         open_timeout=5, close_timeout=3, server_header=None):
            refresh = asyncio.create_task(self.refresh())
            try:
                await stop_event.wait()
            finally:
                refresh.cancel()
                await asyncio.gather(refresh, return_exceptions=True)


async def main():
    os.umask(0o077)
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("identity", "serve"))
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--port", type=int, default=47924)
    parser.add_argument("--tailnet", action="store_true",
                        help="also accept connections from the workshop gateway")
    args = parser.parse_args()
    root = args.root.resolve(strict=True)
    require(root.stat().st_uid == os.getuid() and not root.stat().st_mode & 0o077)
    addresses = ("100.64.0.1", "100.64.0.3") if args.tailnet else ()
    service = Operator(root, args.model.resolve(strict=True), *addresses)
    with (root / "operator.lock").open("a") as lock:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        if args.action == "identity":
            print(json.dumps(await service.identify()))
        else:
            await service.run(args.port)


if __name__ == "__main__":
    logging.basicConfig(level=logging.INFO)
    logging.getLogger("websockets").setLevel(logging.CRITICAL)
    asyncio.run(main())
