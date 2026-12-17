"""Covered archive purchases on the private press.

The editor computes the route privately. A trusted press reader gets both
the issue and the maintenance material under one key. Providers can pool
their bills and request shapes. The first placement is public. Subsequent
placements rely on fresh AES-GCM nonces, a secret 32-byte key, equal sizes
and reading every purchased block. Hashes and ciphertexts vary every time.

This is a local filesystem transport. Host access, timing, deliberate
failures, reader reactions, and replacement-editor access are outside this
claim. The editor is trusted to follow the votes and send useful blocks.
Payment buys a committed slot. It precedes delivery and proves no retention.
Dispatch and reading require a trusted node receipt. Preserve the exact
encrypted outbox across interruptions until both stores acknowledge it.
"""

import hashlib
import os
import tempfile
from pathlib import Path

from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives.ciphers.aead import AESGCM

from .kernel import canonical

CAPACITY = 1 << 20
BLOCK_BYTES = 12 + 5 + CAPACITY + 16


def _require(ok):
    if not ok:
        raise ValueError("invalid archive purchase or block")


def _hex(value):
    return (type(value) is str and len(value) == 64
            and all(c in "0123456789abcdef" for c in value))


def _schedule(name, issue, providers):
    _require(type(name) is str and name and type(issue) is int and issue >= 1)
    _require(type(providers) is list and len(providers) == 2
             and all(map(_hex, providers)) and providers[0] < providers[1])
    return providers[:1] if issue == 1 else providers


def _slots(command):
    _require(type(command) is dict and set(command) == {"name", "issue", "providers", "hashes"})
    active = _schedule(command["name"], command["issue"], command["providers"])
    hashes = command["hashes"]
    _require(type(hashes) is list and len(hashes) == len(active)
             and all(map(_hex, hashes)) and len(set(hashes)) == len(active))
    return [{"provider": who, "hash": h, "size": BLOCK_BYTES} for who, h in zip(active, hashes)]


def decide(state, command, signers):
    effects = _slots(command)
    editor = state["editor"]
    _require(editor in signers and state["name"] == command["name"]
             and editor not in command["providers"])
    history = state["apps"].get("archive", {})
    _require(command["issue"] == history.get("issue", 0) + 1
             and history.get("providers", command["providers"]) == command["providers"])
    state["apps"]["archive"] = {"issue": command["issue"], "providers": command["providers"][:]}
    return command.copy(), effects, [[editor, slot["provider"], 1] for slot in effects]


def _aad(command, who):
    return canonical(["press/slot/v1", command["name"], command["issue"], command["providers"], who])


def _cipher(key):
    _require(type(key) is bytes and len(key) == 32)
    return AESGCM(key)


def pack(name, issue, providers, votes, reader_key, payload_bytes, maintenance_bytes):
    """True switches provider. The private vote prefix excludes issue one."""
    active = _schedule(name, issue, providers)
    _require(type(votes) is list and len(votes) == issue - 1 and all(type(v) is bool for v in votes))
    data = (payload_bytes, maintenance_bytes)
    _require(all(type(b) is bytes and len(b) <= CAPACITY for b in data))
    cipher = _cipher(reader_key)
    command = {"name": name, "issue": issue, "providers": providers[:], "hashes": []}
    blocks = {}
    primary = sum(votes) % 2
    for i, who in enumerate(active):
        kind = i ^ primary
        value = data[kind]
        frame = bytes([kind]) + len(value).to_bytes(4, "big") + value.ljust(CAPACITY, b"\0")
        nonce = os.urandom(12)
        blocks[who] = nonce + cipher.encrypt(nonce, frame, _aad(command, who))
        command["hashes"].append(hashlib.sha256(blocks[who]).hexdigest())
    return command, blocks


def _targets(stores, receipt):
    _require(receipt.get("app") == "archive")
    command = receipt.get("result")
    slots = _slots(command)
    _require(receipt.get("effects") == slots and set(stores) == set(command["providers"]))
    roots = {who: Path(path).resolve() for who, path in stores.items()}
    _require(len(set(roots.values())) == 2)
    return [(slot["provider"], roots[slot["provider"]] / slot["hash"]) for slot in slots]


def _check(block, target):
    _require(type(block) is bytes and len(block) == BLOCK_BYTES
             and hashlib.sha256(block).hexdigest() == target.name)


def _store(target, block):
    target.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    with tempfile.NamedTemporaryFile(dir=target.parent, delete=False) as f:
        try:
            f.write(block)
            f.flush()
            os.fsync(f.fileno())
            try:
                os.link(f.name, target)
            except FileExistsError:
                _require(target.read_bytes() == block)
        finally:
            os.unlink(f.name)
    directory = os.open(target.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(directory)
    finally:
        os.close(directory)


def stage(outbox, command, blocks):
    """Persist ciphertexts *before* signing. Retry uses only a receipt and this directory."""
    slots = _slots(command)
    _require(set(blocks) == {slot["provider"] for slot in slots})
    for slot in slots:
        target = Path(outbox) / slot["hash"]
        block = blocks[slot["provider"]]
        _check(block, target)
        _store(target, block)


def resume(stores, receipt, outbox, *, trace=None):
    """A courier can finish the original delivery without the editor or reader keys."""
    blocks = {who: (Path(outbox) / path.name).read_bytes()
              for who, path in _targets(stores, receipt)}
    deliver(stores, receipt, blocks, trace=trace)


def deliver(stores, receipt, blocks, *, trace=None):
    targets = _targets(stores, receipt)
    _require(set(blocks) == {who for who, _ in targets})
    for who, path in targets:
        _check(blocks[who], path)
    for who, path in targets:
        _store(path, blocks[who])
        if trace is not None:
            trace.append(("put", who, len(blocks[who])))


def read_pair(stores, receipt, reader_key, *, trace=None):
    """Return (issue, maintenance). The first purchase has no maintenance."""
    cipher = _cipher(reader_key)
    fetched = {}
    # Always fetch both before authentication or content-dependent work.
    for who, path in _targets(stores, receipt):
        try:
            fetched[who] = (path, path.read_bytes())
        except OSError:
            fetched[who] = (path, b"")
        if trace is not None:
            trace.append(("get", who, len(fetched[who][1])))
    values = {}
    for who, (path, block) in fetched.items():
        _check(block, path)
        try:
            frame = cipher.decrypt(block[:12], block[12:], _aad(receipt["result"], who))
        except InvalidTag:
            raise ValueError("invalid archive purchase or block") from None
        kind, length = frame[0], int.from_bytes(frame[1:5], "big")
        _require(kind in range(len(fetched)) and kind not in values and length <= CAPACITY)
        values[kind] = frame[5:5 + length]
    return values[0], values.get(1)


def read(stores, receipt, reader_key, *, trace=None):
    return read_pair(stores, receipt, reader_key, trace=trace)[0]
