"""Pinned private-LAN transport for the workshop compute roles (Python 3.11+).

One invocation per TLS connection. No fallback, address discovery or retries.
Only the caller can decide whether a lost response is safe to retry.
"""
from __future__ import annotations

import asyncio as aio
from collections.abc import Awaitable, Callable
from contextlib import asynccontextmanager, suppress
from dataclasses import dataclass, field
import hashlib
import ipaddress
import os
from pathlib import Path
import re
import secrets
import socket
import ssl
import stat
import struct
import subprocess
import tempfile
import time

ALPN = "dregg-compute/1"
RPC_MAX = 4 << 20
CHUNK = 65536
STREAM_MAX = 128 << 20
LENGTH = struct.Struct("!I")
_ALLOWED = tuple(map(ipaddress.ip_network, ("127.0.0.0/8", "10.0.0.0/8",
                                             "172.16.0.0/12", "192.168.0.0/16")))


def private_host(host: str) -> str:
    if not isinstance(host, str) or not any(ipaddress.IPv4Address(host) in n for n in _ALLOWED):
        raise ValueError("expected a private IPv4 literal")
    return host


def cert_pin(pem: str) -> str:
    if not isinstance(pem, str) or len(pem) > 8192:
        raise ValueError("invalid certificate")
    der = ssl.PEM_cert_to_DER_cert(pem)
    if ssl.DER_cert_to_PEM_cert(der).strip() != pem.strip():
        raise ValueError("expected one PEM certificate")
    return hashlib.sha256(der).hexdigest()


@dataclass(frozen=True)
class Peer:
    host: str
    port: int
    pem: str = field(repr=False)
    pin: str

    def __post_init__(self):
        private_host(self.host)
        if type(self.port) is not int or not 1 <= self.port <= 65535:
            raise ValueError("expected private service port")
        if self.pin != cert_pin(self.pem):
            raise ValueError("peer certificate differs from pin")


@dataclass(frozen=True)
class Identity:
    directory: Path
    pem: str = field(repr=False)
    pin: str


def _private(path, kind):
    m = path.lstat()
    if not kind(m.st_mode) or m.st_uid != os.geteuid() or m.st_mode & 0o077:
        raise ValueError("expected private owner-only state")
    if kind is stat.S_ISREG and (m.st_nlink != 1 or m.st_size > 8192):
        raise ValueError("invalid identity file")


def load_identity(directory) -> Identity:
    directory = Path(directory).absolute()
    _private(directory, stat.S_ISDIR)
    for name in ("cert.pem", "key.pem"):
        _private(directory / name, stat.S_ISREG)
    pem = (directory / "cert.pem").read_text("ascii")
    return Identity(directory, pem, cert_pin(pem))


def new_identity(directory) -> Identity:
    """Create once in a trusted directory. A lost pin is never silently replaced."""
    directory = Path(directory).absolute()
    directory.mkdir(mode=0o700, exist_ok=True)
    _private(directory, stat.S_ISDIR)
    names = ("cert.pem", "key.pem")
    if any(os.path.lexists(directory / n) for n in names):
        raise FileExistsError("identity already provisioned")
    with tempfile.TemporaryDirectory(dir=directory) as temp:
        subprocess.run(["openssl", "req", "-x509", "-newkey", "ec",
                        "-pkeyopt", "ec_paramgen_curve:prime256v1", "-nodes",
                        "-days", "30", "-subj", "/CN=workshop-" + secrets.token_hex(16),
                        "-addext", "basicConstraints=critical,CA:FALSE",
                        "-addext", "keyUsage=critical,digitalSignature",
                        "-addext", "extendedKeyUsage=serverAuth,clientAuth",
                        "-out", "cert.pem", "-keyout", "key.pem"], cwd=temp,
                       stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                       stderr=subprocess.DEVNULL, check=True, timeout=15)
        for n in names:
            p = Path(temp) / n
            p.chmod(0o600)
            with p.open("rb") as f:
                os.fsync(f.fileno())
            os.link(p, directory / n)
    fd = os.open(directory, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)
    return load_identity(directory)


def _context(identity, trusted, server):
    if not trusted or len(trusted) > 256:
        raise ValueError("expected 1–256 pinned peers")
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER if server else ssl.PROTOCOL_TLS_CLIENT)
    ctx.minimum_version = ssl.TLSVersion.TLSv1_3
    ctx.check_hostname = False  # Exact certificate pinned independently below.
    ctx.verify_mode = ssl.CERT_REQUIRED
    ctx.verify_flags |= ssl.VERIFY_X509_PARTIAL_CHAIN
    if server:
        ctx.num_tickets = 0
    ctx.set_alpn_protocols([ALPN])
    for pin, pem in trusted.items():
        if cert_pin(pem) != pin:
            raise ValueError("untrusted certificate")
        ctx.load_verify_locations(cadata=pem)
    if load_identity(identity.directory) != identity:
        raise ValueError("identity changed")
    ctx.load_cert_chain(identity.directory / "cert.pem", identity.directory / "key.pem",
                        password=lambda: b"")
    return ctx


def _authenticate(writer, pins):
    private_host(writer.get_extra_info("peername")[0])
    tls = writer.get_extra_info("ssl_object")
    pin = hashlib.sha256(tls.getpeercert(binary_form=True)).hexdigest()
    if tls.selected_alpn_protocol() != ALPN or pin not in pins:
        raise ValueError("unexpected TLS endpoint")
    return pin


def _op(name):
    if not re.fullmatch(r"[a-z][a-z0-9_./-]{0,47}", name):
        raise ValueError("invalid operation")
    return name.encode("ascii")


async def _send(writer, body, limit):
    if not isinstance(body, bytes) or len(body) > limit:
        raise ValueError("invalid response size")
    writer.write(LENGTH.pack(len(body)) + body)
    await writer.drain()


async def _read(reader, limit):
    n, = LENGTH.unpack(await reader.readexactly(4))
    if n > limit:
        raise ValueError("frame limit")
    return await reader.readexactly(n)


async def _close(writer):
    writer.close()
    with suppress(OSError, TimeoutError):
        await aio.wait_for(writer.wait_closed(), 2)


@asynccontextmanager
async def _connect(ctx, peer, mode, op):
    async with aio.timeout(8):
        reader, writer = await aio.open_connection(
            peer.host, peer.port, family=socket.AF_INET, flags=socket.AI_NUMERICHOST,
            ssl=ctx, server_hostname="", ssl_handshake_timeout=5, ssl_shutdown_timeout=2)
    try:
        _authenticate(writer, {peer.pin})
        writer.write(mode)
        await _send(writer, _op(op), 48)
        yield reader, writer
    finally:
        await _close(writer)


async def call(identity: Identity, peer: Peer, op: str, body: bytes, timeout=30) -> bytes:
    """A failed call has unknown application effect. The link does not retry it."""
    async with aio.timeout(timeout):
        ctx = _context(identity, {peer.pin: peer.pem}, False)
        async with _connect(ctx, peer, b"Q", op) as (reader, writer):
            await _send(writer, body, RPC_MAX)
            return await _read(reader, RPC_MAX)


@dataclass
class Signer:
    """Compact Rust signer. Release final bytes only after the durable checkpoint."""
    path: Path
    checkpoint: Callable[[], Awaitable[None]] | None = None
    lock: aio.Lock = field(default_factory=aio.Lock)
    allowed: frozenset[str] | None = None
    admit: Callable[[], Awaitable[None]] | None = None
    healthy: Callable[[], bool] | None = None

    def __post_init__(self):
        if self.allowed is not None:
            self.allowed = frozenset(self.allowed)


async def _sign(signer, reader, writer):
    # Buffer a complete request through TLS FIN before forwarding bytes
    # whose Unix EOF triggers a state mutation. The opening challenge is
    # non-mutating and must reach the peer before the channel can be sent.
    request = bytearray()
    while len(request) < 8:
        part = await _read(reader, 8192 - len(request))
        if not part:
            raise ValueError("short signer request")
        request.extend(part)
    tag = bytes(request[:8])
    expected = {b"DRGTND01": 4000, b"DRGHLD02": 2420,
                b"DRGGRN01": 2420, b"DRGPAY02": 2420}.get(tag)
    if not expected:
        raise ValueError("unknown compact signer operation")
    async with signer.lock:
        if signer.healthy is not None and not signer.healthy():
            raise ValueError("operator state unavailable")
        # Directory expiry closes new work, not delivery of earned vouchers.
        if signer.admit is not None and tag != b"DRGPAY02":
            await signer.admit()
        src, dst = await aio.open_unix_connection(signer.path)
        try:
            if tag == b"DRGGRN01":
                while len(request) < 72:
                    part = await _read(reader, 72 - len(request))
                    if not part:
                        raise ValueError("short opening challenge")
                    request.extend(part)
                if len(request) != 72:
                    raise ValueError("early opening")
                dst.write(request)
                await dst.drain()
                await _send(writer, await src.readexactly(2420), CHUNK)
                request.clear()
            while part := await _read(reader, 8192 - len(request)):
                request.extend(part)
            if tag == b"DRGGRN01" and len(request) != 92:
                raise ValueError("invalid opening")
            dst.write(request)
            dst.write_eof()
            # A short read is not EOF. Bound the complete response.
            answer = bytearray()
            while part := await src.read(expected + 1 - len(answer)):
                answer.extend(part)
                if len(answer) > expected:
                    raise ValueError("oversize signer response")
            if len(answer) != expected and not (tag == b"DRGHLD02" and answer == b"DRGBUSY1"):
                raise ValueError("invalid signer response")
            if signer.checkpoint is not None:
                # Cancellation must not release the shared lock while a
                # background store can still publish a vault generation.
                saving = aio.create_task(signer.checkpoint())
                try:
                    await aio.shield(saving)
                except aio.CancelledError:
                    await saving
                    raise
            await _send(writer, bytes(answer), CHUNK)
            await _send(writer, b"", CHUNK)
        finally:
            await _close(dst)


async def _relay(local, net):
    """Zero-length frames are directional TLS-protected FINs, never TCP EOF."""
    async def outbound():
        sent = 0
        while True:
            async with aio.timeout(100):
                part = await local[0].read(CHUNK)
                sent += len(part)
                if sent > STREAM_MAX:
                    raise ValueError("stream limit")
                await _send(net[1], part, CHUNK)
                if not part:
                    return

    async def inbound():
        received = 0
        while True:
            async with aio.timeout(100):
                part = await _read(net[0], CHUNK)
                received += len(part)
                if received > STREAM_MAX:
                    raise ValueError("stream limit")
                if not part:
                    local[1].write_eof()
                    return
                local[1].write(part)
                await local[1].drain()

    tasks = [aio.create_task(fn()) for fn in (outbound, inbound)]
    try:
        await aio.gather(*tasks)
    finally:
        for task in tasks:
            task.cancel()
        await aio.gather(*tasks, return_exceptions=True)


async def _stream(target, pin, reader, writer):
    if isinstance(target, Signer):
        if target.allowed is not None and pin not in target.allowed:
            raise ValueError("peer not authorized to use signer")
        async with aio.timeout(15):
            await _sign(target, reader, writer)
        return
    async with aio.timeout(10):
        initial = bytearray()
        if isinstance(target, tuple):
            count, factory = target
            if type(count) is not int or not 1 <= count <= CHUNK:
                raise ValueError("invalid first record size")
            while len(initial) < count:
                part = await _read(reader, CHUNK)
                if not part:
                    raise ValueError("incomplete stream hello")
                initial.extend(part)
            local = await factory(pin, bytes(initial[:count]))
        else:
            local = await aio.open_unix_connection(target)
    try:
        local[1].write(initial)
        await local[1].drain()
        await _relay(local, (reader, writer))
    finally:
        await _close(local[1])


def _listener(handler, limit):
    active = 0

    async def handle(reader, writer):
        nonlocal active
        try:
            if active >= limit:
                return
            active += 1
            try:
                async with aio.timeout(600):
                    await handler(reader, writer)
            finally:
                active -= 1
        except Exception:
            # Neither arbitrary handler exceptions nor peer bytes go on wire.
            pass
        finally:
            await _close(writer)

    return handle


async def serve(identity: Identity, host: str, port: int, trusted: dict[str, str],
                rpc=None, streams=None, *, limit=32) -> aio.Server:
    """Dispatch one RPC or allowlisted stream per authenticated LAN connection."""
    rpc, streams, trusted = dict(rpc or {}), dict(streams or {}), dict(trusted)
    for op in (*rpc, *streams):
        _op(op)
    if not 0 <= port <= 65535 or limit < 1:
        raise ValueError("invalid listener parameters")
    ctx = _context(identity, trusted, True)

    async def handler(reader, writer):
        pin = _authenticate(writer, trusted)
        async with aio.timeout(10):
            kind = await reader.readexactly(1)
            op = (await _read(reader, 48)).decode("ascii")
        if kind == b"Q" and op in rpc:
            async with aio.timeout(30):
                response = await rpc[op](pin, await _read(reader, RPC_MAX))
                await _send(writer, response, RPC_MAX)
        elif kind == b"S" and op in streams:
            await _stream(streams[op], pin, reader, writer)
        else:
            raise ValueError("unavailable operation")

    return await aio.start_server(
        _listener(handler, limit), private_host(host), port, family=socket.AF_INET,
        flags=socket.AI_NUMERICHOST, ssl=ctx, ssl_handshake_timeout=5, ssl_shutdown_timeout=2,
        backlog=limit)


async def proxy(identity: Identity, peer: Peer, op: str, path, *, limit=16, expires=None) -> aio.Server:
    """Local Unix listener. No remote connection until actual client data arrives."""
    _op(op)
    if limit < 1 or (expires is not None and type(expires) is not int):
        raise ValueError("invalid proxy admission parameters")
    path = Path(path).absolute()
    _private(path.parent, stat.S_ISDIR)
    ctx = _context(identity, {peer.pin: peer.pem}, False)

    async def handler(reader, writer):
        async with aio.timeout(10):
            first = await reader.read(CHUNK)
            if not first or (expires is not None and time.time() >= expires and op != "signer"):
                return
        async with _connect(ctx, peer, b"S", op) as (net_in, net_out):
            if expires is not None and time.time() >= expires and op != "signer":
                return
            await _send(net_out, first, CHUNK)
            await _relay((reader, writer), (net_in, net_out))

    sock = socket.socket(socket.AF_UNIX)
    try:
        # start_unix_server(path=...) otherwise unlinks an existing socket.
        sock.bind(str(path))
        path.chmod(0o600)
        sock.listen(limit)
        sock.setblocking(False)
        return await aio.start_unix_server(_listener(handler, limit), sock=sock)
    except BaseException:
        sock.close()
        raise
