"""Checkpoint local operator files using a caller-held random master and head.

The service must serialize writers and checkpoint *before* acknowledging
a change. Context exit discards uncommitted work. No plaintext disk fallback.
"""
import fcntl
import hashlib
import os
from pathlib import Path
import secrets
import stat
import struct
import tempfile
import threading
from contextlib import ExitStack

from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.hkdf import HKDF


class VaultError(RuntimeError):
    pass


_MAGIC = b"DRGVLT01"
_HEADER = struct.Struct(">8sQ16s12s")  # version, generation, KDF salt, nonce
_HEAD = struct.Struct(">Q32s")        # generation and SHA-256 of entire envelope
_ENTRY = struct.Struct(">BHI")        # directory flag, path length, payload length
_MAX_BYTES = 32 * 1024 * 1024
_MAX_ENTRIES = 8192
_MAX_PATH = 1024


def _require(ok, reason):
    if not ok:
        raise VaultError(reason)


def _private(path):
    m = path.lstat()
    _require(stat.S_ISDIR(m.st_mode) and m.st_uid == os.geteuid()
             and stat.S_IMODE(m.st_mode) == 0o700, "expected owner-only directory")


def _sync(path):
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def _write(path, data):
    # Temp and target share a directory. No plaintext ever reaches this helper.
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as out:
        out.write(data)
        out.flush()
        os.fsync(out.fileno())
    os.replace(out.name, path)
    _sync(path.parent)


def _read(path, bound):
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as source:
        m = os.fstat(fd)
        _require(stat.S_ISREG(m.st_mode) and m.st_nlink == 1 and m.st_uid == os.geteuid()
                 and not m.st_mode & 0o077 and m.st_size <= bound, "invalid vault file")
        data = source.read(m.st_size + 1)
        _require(len(data) == m.st_size, "file changed during read")
        return data


def _pack(root):
    out = bytearray()
    count = 0

    def visit(directory):
        nonlocal count
        _private(directory)
        for path in sorted(directory.iterdir()):
            m = path.lstat()
            if stat.S_ISSOCK(m.st_mode):  # Rebind live endpoints on restart.
                continue
            count += 1
            name = os.fsencode(path.relative_to(root))
            _require(count <= _MAX_ENTRIES and len(name) <= _MAX_PATH, "vault entry limit")
            folder = stat.S_ISDIR(m.st_mode)
            _require(folder or stat.S_ISREG(m.st_mode), "unsupported vault entry")
            room = _MAX_BYTES - len(out) - len(name) - _ENTRY.size
            _require(room >= 0, "vault size limit")
            data = b"" if folder else _read(path, room)
            out.extend(_ENTRY.pack(folder, len(name), len(data)))
            out.extend(name)
            out.extend(data)
            if folder:
                visit(path)

    visit(root)
    return bytes(out)


def _restore(root, payload):
    # Parent-before-child records, exclusive creation, no link or metadata
    # extraction. Even a valid envelope cannot redirect writes outside root.
    offset = count = 0
    while offset < len(payload):
        count += 1
        _require(count <= _MAX_ENTRIES and len(payload) - offset >= _ENTRY.size,
                 "invalid vault archive")
        folder, size, length = _ENTRY.unpack_from(payload, offset)
        offset += _ENTRY.size
        end = offset + size
        _require(folder in (0, 1) and not (folder and length)
                 and 0 < size <= _MAX_PATH and end + length <= len(payload),
                 "invalid vault entry")
        name = payload[offset:end]
        _require(b"\0" not in name and not any(part in (b"", b".", b"..")
                 for part in name.split(b"/")), "invalid vault path")
        path = root / os.fsdecode(name)
        if folder:
            path.mkdir(mode=0o700)
        else:
            fd = os.open(path, os.O_CREAT | os.O_WRONLY | os.O_EXCL | os.O_NOFOLLOW, 0o600)
            with os.fdopen(fd, "wb") as dest:
                dest.write(payload[end:end + length])
        offset = end + length


def _scratch():
    # Refuse a symlink, an ordinary on-disk directory or an absent mount.
    with open("/proc/self/mountinfo", "rb") as info:
        mounted = any(line.split()[4] == b"/dev/shm"
                      and line.split(b" - ", 1)[1].startswith(b"tmpfs ") for line in info)
    _require(mounted and Path("/dev/shm").resolve() == Path("/dev/shm"),
             "operator vault requires a private tmpfs workspace on /dev/shm")
    return tempfile.TemporaryDirectory(dir="/dev/shm", prefix="r1-")


def _cipher(master, salt):
    key = HKDF(algorithm=hashes.SHA256(), length=32, salt=salt, info=_MAGIC).derive(master)
    return AESGCM(key)


class Vault:
    """One synchronous supervisor. The caller owns and closes master_fd.

    Use with Vault(store_dir, head_file, master_fd, create=...) as v.
    v.path is the active tree, v.checkpoint() returns the committed generation.
    """

    def __init__(self, store_dir, head_file, master_fd, *, create=False):
        self.store = Path(store_dir).absolute()
        self.head = Path(head_file).absolute()
        self.create = create
        self.generation = 0
        self._expected = None
        self._lock = threading.Lock()
        self._master = bytearray()
        while len(self._master) < 32:
            chunk = os.read(master_fd, 32 - len(self._master))
            _require(chunk, "short master record")
            self._master.extend(chunk)
        _require(any(self._master), "zero master")

    def __enter__(self):
        _require(not hasattr(self, "_stack"), "vault is single-use")
        self._stack = ExitStack()
        try:
            _private(self.head.parent)
            _require(not self.head.resolve().is_relative_to(self.store.resolve()),
                     "protect the head outside the snapshot directory")
            if self.create and not self.store.exists():
                self.store.mkdir(mode=0o700)
                _sync(self.store.parent)
            _private(self.store)
            # The head changes inode on every commit. Lock stable directories.
            for directory in (self.store, self.head.parent):
                fd = os.open(directory, os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY)
                self._stack.callback(os.close, fd)
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            self.path = Path(self._stack.enter_context(_scratch()))
            if self.create:
                _require(not os.path.lexists(self.head) and not any(self.store.iterdir()),
                         "refusing to initialize over existing vault state")
                self.checkpoint()
            else:
                self._open()
            return self
        except BaseException:
            self.__exit__(None, None, None)
            raise

    def _slot(self, generation):
        return self.store / ("sealed-" + str(generation % 2))

    def _open(self):
        head = _read(self.head, _HEAD.size)
        _require(len(head) == _HEAD.size, "invalid vault head")
        generation, digest = _HEAD.unpack(head)
        sealed = _read(self._slot(generation), _MAX_BYTES + _HEADER.size + 16)
        _require(len(sealed) >= _HEADER.size + 16 and hashlib.sha256(sealed).digest() == digest,
                 "sealed snapshot differs from retained head")
        magic, serial, salt, nonce = _HEADER.unpack_from(sealed)
        _require(magic == _MAGIC and serial == generation > 0, "wrong snapshot generation")
        try:
            plain = _cipher(self._master, salt).decrypt(
                nonce, sealed[_HEADER.size:], sealed[:_HEADER.size])
        except InvalidTag:
            raise VaultError("vault authentication failed") from None
        _restore(self.path, plain)
        self.generation, self._expected = generation, head

    def checkpoint(self):
        with self._lock:
            _require(hasattr(self, "path"), "inactive vault")
            if self._expected is None:
                _require(not os.path.lexists(self.head), "head appeared during initialization")
            else:
                _require(_read(self.head, _HEAD.size) == self._expected, "head changed")
            plain = _pack(self.path)
            generation = self.generation + 1
            salt, nonce = secrets.token_bytes(16), secrets.token_bytes(12)
            header = _HEADER.pack(_MAGIC, generation, salt, nonce)
            sealed = header + _cipher(self._master, salt).encrypt(nonce, plain, header)
            _write(self._slot(generation), sealed)
            _require(_pack(self.path) == plain, "state changed during checkpoint")
            head = _HEAD.pack(generation, hashlib.sha256(sealed).digest())
            _write(self.head, head)
            self.generation, self._expected = generation, head
            return generation

    def __exit__(self, *_):
        with self._lock:
            self._master[:] = bytes(32)
            self._stack.close()
            if hasattr(self, "path"):
                del self.path
