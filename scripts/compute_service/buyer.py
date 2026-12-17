#!/usr/bin/env python3
"""One private compact order with signed discovery and automatic payout replay.

The native node remains the funding and delivery authority.  Its exit 75
means both authorizations are durable and only settlement is outstanding.
The buyer persists the accepted public roster outside the order so it can
verify an already-issued order even after the directory goes offline.
"""
import asyncio
import contextlib
import fcntl
import hashlib
import json
import os
from pathlib import Path
import stat
import sys
import tempfile
import time

HERE = Path(__file__).resolve()
BRIDGE = HERE.parents[1] / "compute-private-link"


def _bridge():
    if sys.argv[1:] == ["--check-adapter"]:
        os.execve(sys.executable, [sys.executable, str(BRIDGE), "--check-adapter"], {})
    # Called as the native controller's worker launcher. Restrict the child
    # to public per-lease inputs and its own authenticated local socket.
    worker = os.environ.get("DREGG_OPERATOR_ID")
    if worker not in ("43", "45") or "--key-file" in sys.argv:
        raise ValueError("expected a pinned external operator")
    endpoint = Path(os.environ["DREGG_SERVICE_SOCKETS"]) / f"{worker}.dpw"
    os.execve(sys.executable, [sys.executable, str(BRIDGE), *sys.argv[1:]], {
        "DREGG_COMPACT_ORDER": "1", "DREGG_TENDER_DIR_REMOTE": str(endpoint),
    })


if __name__ == "__main__":
    _bridge()
else:
    from . import directory, link


class OrderError(RuntimeError):
    pass


def _require(condition, reason):
    if not condition:
        raise OrderError(reason)


def _private(path):
    path.mkdir(mode=0o700, exist_ok=True)
    info = path.lstat()
    _require(stat.S_ISDIR(info.st_mode) and info.st_uid == os.geteuid()
             and not info.st_mode & 0o077, "expected private buyer state")


def _save(path, raw):
    # Publish only complete records. A concurrent publication cannot replace
    # a previous order's directory binding.
    with tempfile.NamedTemporaryFile(dir=path.parent) as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())
        os.link(f.name, path)
        fd = os.open(path.parent, os.O_DIRECTORY | os.O_RDONLY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)


@contextlib.contextmanager
def _consent(state, order):
    root = state / "consent"
    _private(state)
    _private(root)
    job = root / hashlib.sha256(os.fsencode(order)).hexdigest()
    _private(job)
    fd = os.open(job, os.O_DIRECTORY | os.O_RDONLY | os.O_NOFOLLOW)
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as e:
            raise OrderError("another customer action owns this order") from e
        yield job
    finally:
        os.close(fd)


def _environment(config, sockets, live):
    # Never open the fixture withdrawal path, even if inherited settings
    # request one. The buyer has no role in operating the remote workers.
    keep = ("PATH", "HOME", "LANG", "LD_LIBRARY_PATH", "TMPDIR", "RAYON_NUM_THREADS",
            "DSIG_THREADS", "PRIVATE_BUYER", "PRIVATE_PURCHASE", "DREGG_BONSAI_2B_GGUF",
            "PRIVATE_SKETCH_DIR", "DPW_REGISTRATION_WINDOW", "AUDIT_PROJECTIONS")
    env = {k: config[k] for k in keep if k in config}
    env.update(DREGG_TENDER_DIR=str(sockets), DREGG_WALLET_ROSTER=str(sockets),
               DREGG_COMPACT_ORDER="1", DREGG_AUCTION_TIER="Everyday80")
    if live:
        _require(os.access(HERE, os.X_OK) and BRIDGE.is_file(), "missing private adapter")
        env.update(DREGG_SERVICE_SOCKETS=str(sockets), DPW_LIVE_WORKER_BIN=str(HERE))
    return env


def _retained(path):
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as f:
        m = os.fstat(fd)
        _require(stat.S_ISREG(m.st_mode) and m.st_size <= directory.MAX_WIRE + 32
                 and m.st_uid == os.geteuid() and not m.st_mode & 0o077,
                 "invalid private discovery record")
        raw = f.read(directory.MAX_WIRE + 33)
    _require(len(raw) == m.st_size, "roster changed during read")
    return raw


def _archive(job, authority):
    raw = _retained(job / "roster")
    digest, wire = raw[:32], raw[32:]
    _require(hashlib.sha256(wire).digest() == digest, "wrong retained directory pin")
    return directory.archive(authority, wire)


@contextlib.asynccontextmanager
async def _routes(identity, roster, sockets, live):
    # All socket names are short and private to this invocation, never reused
    # after interruption. Market-node verifies its own retained roster too.
    directory.materialize(sockets, roster)
    async with contextlib.AsyncExitStack() as stack:
        if live:
            for i, r in roster.items():
                peer = link.Peer(r["host"], r["port"], r["pem"], r["tls"])
                for op, ext in (("signer", "sock"), ("dpw", "dpw")):
                    server = await link.proxy(identity, peer, op, sockets / f"{i}.{ext}",
                                              expires=r["expires"])
                    # Python 3.12 closes the listener but leaves its name.
                    # Confirmation must see no activation endpoint.
                    stack.callback((sockets / f"{i}.{ext}").unlink, missing_ok=True)
                    await stack.enter_async_context(server)
        yield


async def _node(args, env):
    proc = await asyncio.create_subprocess_exec(
        *args, env=env, stdin=asyncio.subprocess.DEVNULL,
        stdout=asyncio.subprocess.PIPE, limit=16384)
    try:
        out = bytearray()
        while block := await proc.stdout.read(16384):
            out.extend(block)
            _require(len(out) <= 32768, "oversize node response")
        code = await proc.wait()
    finally:
        if proc.returncode is None:
            with contextlib.suppress(ProcessLookupError):
                proc.kill()
            await proc.wait()
    if code == 75 and not out:
        return None
    _require(code == 0, f"market-node stopped ({code}); keep the same order")
    reply = json.loads(out)
    _require(isinstance(reply, dict) and isinstance(reply.get("tokens"), list)
             and len(reply["tokens"]) == 2 and "worker_quote" in reply,
             "malformed completed purchase")
    return reply


def _confirm_only(order, job):
    if (job / "pending").exists() or (order / "complete.json").exists():
        return True
    # The node may have returned 75 before we saved our local hint. Complete
    # lease checkpoints permit offline confirmation. Only the native verifier
    # is allowed to decide if the order actually completed.
    if (order / "replacement/state").is_file():
        return True
    first = order / "initial/state"
    if first.is_file():
        with first.open("rb") as f:
            return f.read(2) == bytes([43, 4])
    return False


async def buy(order: Path, *, identity, service, authority: bytes, state: Path,
              prompt=None, ids=False, pending=None, timeout=600, env=None):
    """Issue one purchase. The native private order path is the idempotency key.

    On pending settlement call await pending(order, roster, attempt), with
    attempts starting at 1. The callback can wait for a notification but
    cannot authorize payment. On timeout retain state and retry the same path.
    A pending/completed restart uses no discovery or compute connections.
    """
    order, state = Path(order).absolute(), Path(state).resolve()
    order = order.parent.resolve(strict=True) / order.name
    _require(order.name not in ("", ".", "..") and not order.is_symlink()
             and not state.is_relative_to(order), "expected separate order and buyer state")
    _require(not ids or prompt is not None, "missing token ID file")
    config = os.environ if env is None else env
    command = [config.get("MARKET_NODE", "market-node"), "buy-encrypted", order]
    options = [] if prompt is None else ["--ids" if ids else "--prompt", Path(prompt).absolute()]
    with _consent(state, order) as job, tempfile.TemporaryDirectory(
            prefix="r1-", dir="/tmp") as tmp:
        sockets = Path(tmp)
        archived = (job / "roster").exists()
        _require(archived == order.is_dir(), "missing original order or discovery record")
        previous = _archive(job, authority) if archived else None
        live = not _confirm_only(order, job)
        if live:
            wire = await link.call(identity, service, "directory", b"")
            roster = directory.accept(state / "directory", authority, wire)
            if previous:
                # An authority can move the route of a pinned participant.
                # A different operator or payout owner needs a new purchase.
                for i, old in previous.items():
                    _require(all(old[k] == roster[i][k] for k in ("wallet", "pin")),
                             "operator changed on unfinished purchase")
        else:
            _require(previous is not None, "missing retained roster")
            roster = previous

        async with _routes(identity, roster, sockets, live):
            node_env = _environment(config, sockets, live)
            if live:
                probe = await asyncio.create_subprocess_exec(
                    HERE, "--check-adapter", stdin=asyncio.subprocess.DEVNULL,
                    stdout=asyncio.subprocess.DEVNULL, env=node_env)
                _require(await probe.wait() == 0, "private adapter preflight failed")
            if not archived:
                _save(job / "roster", hashlib.sha256(wire).digest() + wire)
            result = await _node(command + options, node_env)
        if result is not None:
            return result

        # Once pending, no new execution admission is permitted. The compact
        # order only needs public pins to check the exact accepted terminals.
        if not (job / "pending").exists():
            _save(job / "pending", b"1")
        node_env = _environment(config, sockets, False)
        deadline = time.monotonic() + timeout
        attempt = 0
        while result is None:
            attempt += 1
            left = deadline - time.monotonic()
            if left <= 0:
                raise TimeoutError("operator payout pending; reopen this purchase")
            async with asyncio.timeout(left):
                if pending is not None:
                    await pending(order, roster, attempt)
                await asyncio.sleep(min(2, .25 * attempt))
            _require((order / "initial").is_dir() and not order.is_symlink(),
                     "lost funded order; refusing another purchase")
            result = await _node(command, node_env)
        return result
