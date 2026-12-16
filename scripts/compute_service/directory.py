"""Signed discovery for two private R1 providers. Unix, Python 3.11+, OpenSSL 3+.

Pin the authority outside discovery. Use accept at admission and archive for
a previously funded order with an independently retained roster digest.
The private writer, verifier cache and host clock must resist rollback.
"""
from contextlib import contextmanager
import base64
import fcntl
import hashlib
import json
import os
from pathlib import Path
import ssl
import stat
import subprocess
import tempfile
import time

from .link import Peer

MODEL = "36061ad406df8a4903a6db005be350c50fabfaf717f9ef0acf4b76adcd9929fa"
PROFILE = "PTQ1/R1/Everyday80/D12/compact/v2"
DOMAIN = b"dreggference/private-directory/v1\0"
MAGIC = b"DRGDIR01"
MAX_WIRE = 32768
MAX_TTL = 3600
WORKERS = (43, 45)
FIELDS = {"worker", "pin", "wallet", "host", "port", "pem", "tls"}
META = {"model", "profile", "epoch", "valid_from", "expires"}


def _require(ok, reason):
    if not ok:
        raise ValueError(reason)


def _clock(now):
    value = int(time.time()) if now is None else now
    _require(type(value) is int and 0 <= value < 2**63, "expected Unix seconds")
    return value


def _canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("ascii")


def _sha(blob):
    return hashlib.sha256(blob).hexdigest()


def _openssl(*args):
    result = subprocess.run(["openssl", *args], stdin=subprocess.DEVNULL,
                            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=5)
    _require(result.returncode == 0, "directory signature or key verification failed")
    return result.stdout


@contextmanager
def _locked(path, create=True):
    path = Path(path)
    if create:
        try:
            path.mkdir(mode=0o700)
        except FileExistsError:
            pass
        else:
            parent = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
            try:
                os.fsync(parent)
            finally:
                os.close(parent)
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        meta = os.fstat(fd)
        _require(meta.st_uid == os.geteuid() and not meta.st_mode & 0o077,
                 "expected a private owner-only directory")
        # A service may already hold the directory itself for single-writer
        # ownership. Use an independent, durable lock for roster publication.
        lock = os.open(".directory-lock", os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW
                       | os.O_NONBLOCK, 0o600, dir_fd=fd)
        with os.fdopen(lock, "r+b") as f:
            meta = os.fstat(f.fileno())
            _require(stat.S_ISREG(meta.st_mode) and meta.st_nlink == 1
                     and meta.st_uid == os.geteuid() and not meta.st_mode & 0o077,
                     "invalid directory lock")
            fcntl.flock(f.fileno(), fcntl.LOCK_EX)
            yield path
            os.fsync(fd)
    finally:
        os.close(fd)


def _read(path, limit=MAX_WIRE):
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as f:
        meta = os.fstat(fd)
        _require(stat.S_ISREG(meta.st_mode) and meta.st_nlink == 1
                 and meta.st_uid == os.geteuid() and not meta.st_mode & 0o077
                 and 0 < meta.st_size <= limit, "invalid directory state")
        data = f.read(limit + 1)
        _require(len(data) == meta.st_size, "changed directory state")
        return data


def _publish(path, data):
    # Caller owns the directory lock. Old readers see the prior complete file.
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    os.replace(f.name, path)
    fd = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def _public(key):
    _read(key, 512)
    return _openssl("pkey", "-in", key, "-pubout")


def generate(private_dir):
    """Provision once, or recover the identical public anchor after reply loss."""
    with _locked(private_dir) as path:
        key = path / "authority.pem"
        if not os.path.lexists(key):
            _require(not os.path.lexists(path / "latest") and not os.path.lexists(path / "issued"),
                     "missing existing directory authority")
            _publish(key, _openssl("genpkey", "-algorithm", "Ed25519"))
        authority = _public(key)
        if os.path.lexists(path / "issued"):
            _require(os.path.lexists(path / "latest"), "lost issuer state")
            _parse(authority, _read(path / "latest"))
        return authority


def _signature(authority, body, key=None, signature=None):
    # OpenSSL's Ed25519 one-shot operation needs a seekable message file.
    _require(isinstance(authority, bytes) and len(authority) <= 512, "invalid public anchor")
    with tempfile.TemporaryDirectory() as tmp:
        msg, pub, sig = (Path(tmp) / name for name in ("msg", "pub", "sig"))
        msg.write_bytes(DOMAIN + body)
        if key is not None:
            return _openssl("pkeyutl", "-sign", "-rawin", "-inkey", key, "-in", msg)
        pub.write_bytes(authority)
        der = _openssl("pkey", "-pubin", "-in", pub, "-outform", "DER")
        _require(len(der) == 44 and der[:12] == bytes.fromhex("302a300506032b6570032100"),
                 "expected Ed25519 authority")
        sig.write_bytes(signature)
        _openssl("pkeyutl", "-verify", "-pubin", "-rawin", "-inkey", pub,
                 "-in", msg, "-sigfile", sig)


def _entries(entries):
    _require(type(entries) is list and len(entries) == 2, "expected two providers")
    out = {}
    for x in entries:
        _require(type(x) is dict and set(x) == FIELDS, "invalid provider fields")
        worker = x["worker"]
        _require(type(worker) is int and worker in WORKERS and worker not in out,
                 "duplicate or unknown provider")
        pin, wallet = x["pin"], x["wallet"]
        _require(isinstance(pin, bytes) and len(pin) == 89 and any(pin[:57]) and any(pin[57:]),
                 "invalid operator pin")
        # The Rust purchase and signer verify the full descriptor cryptographically.
        _require(isinstance(wallet, bytes) and len(wallet) == 1705
                 and wallet[:9] == b"R1WAL001" + bytes([worker])
                 and wallet[41:73] == bytes(32) and any(wallet[73:105]) and any(wallet[105:137]),
                 "invalid wallet descriptor")
        peer = Peer(x["host"], x["port"], x["pem"], x["tls"])
        ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT).load_verify_locations(cadata=peer.pem)
        out[worker] = dict(x)
    a, b = (out[i] for i in WORKERS)
    _require(a["tls"] != b["tls"] and (a["host"], a["port"]) != (b["host"], b["port"])
             and a["pin"][:57] != b["pin"][:57] and a["pin"][57:] != b["pin"][57:]
             and a["wallet"][73:105] != b["wallet"][73:105]
             and a["wallet"][105:137] != b["wallet"][105:137], "shared provider identity or route")
    return out


def _pack(entries):
    checked = _entries(entries)
    return [dict(x, pin=base64.b64encode(x["pin"]).decode(),
                 wallet=base64.b64encode(x["wallet"]).decode())
            for x in (checked[i] for i in WORKERS)]


def _parse(authority, wire):
    _require(isinstance(wire, bytes) and 72 < len(wire) <= MAX_WIRE and wire[:8] == MAGIC,
             "wrong roster size or version")
    body = wire[72:]
    _signature(authority, body, signature=wire[8:72])
    message = json.loads(body)
    _require(type(message) is dict and _canonical(message) == body and set(message) == META | {"entries"},
             "noncanonical roster")
    _require(message["model"] == MODEL and message["profile"] == PROFILE, "wrong model or profile")
    _require(type(message["epoch"]) is int and 1 <= message["epoch"] < 2**63, "invalid epoch")
    _require(0 < _clock(message["expires"]) - _clock(message["valid_from"]) <= MAX_TTL,
             "invalid validity interval")
    encoded = message.pop("entries")
    _require(type(encoded) is list and len(encoded) == 2, "missing provider")
    raw = []
    for x in encoded:
        _require(type(x) is dict and set(x) == FIELDS, "invalid provider fields")
        _require(isinstance(x["pin"], str) and isinstance(x["wallet"], str), "wrong pin encoding")
        raw.append(dict(x, pin=base64.b64decode(x["pin"], validate=True),
                        wallet=base64.b64decode(x["wallet"], validate=True)))
    _require(_pack(raw) == encoded, "invalid provider order or encoding")
    return message, raw


def latest(private_dir):
    """Read one complete signed snapshot. Readers must call accept themselves."""
    with _locked(private_dir, create=False) as path:
        return _read(path / "latest")


def issue(private_dir, entries, epoch, ttl=600, *, now=None):
    """An exact live epoch retry returns its original bytes and expiry."""
    packed = _pack(entries)
    _require(type(epoch) is int and 1 <= epoch < 2**63, "invalid epoch")
    _require(type(ttl) is int and 0 < ttl <= MAX_TTL, "invalid TTL")
    with _locked(private_dir, create=False) as path:
        start = _clock(now)
        _clock(start + ttl)
        key = path / "authority.pem"
        pub = _public(key)
        current = path / "latest"
        if os.path.lexists(current):
            original = _read(current)
            m, old = _parse(pub, original)
            _require(epoch >= m["epoch"] and start >= m["valid_from"], "issuer rollback")
            if epoch == m["epoch"]:
                _require(packed == _pack(old) and ttl == m["expires"] - m["valid_from"]
                         and start < m["expires"], "conflicting or expired epoch")
                return original
        else:
            _require(not os.path.lexists(path / "issued"), "lost issuer state")
        body = _canonical(dict(entries=packed, epoch=epoch, valid_from=start, expires=start+ttl,
                               model=MODEL, profile=PROFILE))
        sig = _signature(pub, body, key=key)
        wire = MAGIC + sig + body
        _parse(pub, wire)
        _publish(current, wire)
        if not os.path.lexists(path / "issued"):
            _publish(path / "issued", b"1")
        return wire


def archive(authority, wire):
    """Historical verification only. The caller must also pin the order's digest."""
    m, raw = _parse(authority, wire)
    return {x["worker"]: dict(x, **m) for x in raw}


def _head(path, state):
    data = _canonical(state)
    _publish(path, hashlib.sha256(data).digest() + data)


def accept(state, authority, wire, *, now=None):
    """Verify both providers and atomically ratchet the local admission floor."""
    m, raw = _parse(authority, wire)
    with _locked(state) as path:
        head = path / "head"
        when = _clock(now)
        if os.path.lexists(head):
            saved = _read(head, 512)
            _require(hashlib.sha256(saved[32:]).digest() == saved[:32], "damaged roster head")
            prior = json.loads(saved[32:])
            _require(set(prior) == {"anchor", "epoch", "digest", "clock"}
                     and prior["anchor"] == _sha(authority), "directory anchor changed")
            _clock(prior["clock"])
            _require(when >= prior["clock"], "local clock moved backwards")
            _require(type(prior["epoch"]) is int and (m["epoch"] > prior["epoch"]
                     or m["epoch"] == prior["epoch"] and prior["digest"] == _sha(wire)),
                     "stale or conflicting roster")
            if when >= m["expires"] and when > prior["clock"]:
                # Do not revive an observed-expired grant by rewinding time.
                _head(head, dict(prior, clock=when))
        else:
            _require(not os.path.lexists(path / "initialized"), "missing roster high-water mark")
        _require(m["valid_from"] <= when < m["expires"], "roster outside admission window")
        updated = dict(anchor=_sha(authority), epoch=m["epoch"], digest=_sha(wire), clock=when)
        _head(head, updated)
        if not os.path.lexists(path / "initialized"):
            _publish(path / "initialized", b"1")
    return {x["worker"]: dict(x, **m) for x in raw}


def materialize(roster_dir, accepted):
    """Stage pins and descriptors in a private immutable directory per identity set."""
    _require(set(accepted) == set(WORKERS), "missing provider")
    entries = _entries([{k: x[k] for k in FIELDS} for x in accepted.values()])
    with _locked(roster_dir) as path:
        files = [(path / f"{i}.{ext}", entries[i][key])
                 for i in WORKERS for key, ext in (("pin", "pin"), ("wallet", "wallet"))]
        for dest, data in files:
            if os.path.lexists(dest):
                _require(_read(dest) == data, "existing order identity differs")
        for dest, data in files:
            if not os.path.lexists(dest):
                _publish(dest, data)
