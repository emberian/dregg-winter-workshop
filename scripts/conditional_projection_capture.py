"""Record the exact DPW1 request and answer at R1 projections 23 and 24.

Call request(chunk) before forwarding buyer TCP bytes, reply(chunk) before
forwarding worker bytes. Both accept arbitrary transport chunks. The selected
records are synced to a private directory before the bytes are forwarded.
"""
import hashlib
import json
import os
from pathlib import Path
import struct
import tempfile
from collections import deque

MAX_FRAME = 8 << 20
QAUTH = 291
WORKER_RECEIPT = 315
STREAM_BODY = 289
ED448_SIG = 114
PQ_KEY = 1312
STREAM_COMPACT = 2823


def require(ok, problem):
    if not ok:
        raise ValueError(problem)


def u32(b, p):
    require(len(b) >= p + 4, "short u32")
    return struct.unpack_from("<I", b, p)[0]


def u64(b, p):
    require(len(b) >= p + 8, "short u64")
    return struct.unpack_from("<Q", b, p)[0]


def durable_json(path, obj):
    directory = path.parent
    require(directory.is_dir() and directory.stat().st_mode & 0o077 == 0,
            "capture directory must be private")
    data = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()
    with tempfile.NamedTemporaryFile(dir=directory, prefix=".dpw-", delete=False) as f:
        stage = Path(f.name)
        os.fchmod(f.fileno(), 0o600)
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    os.replace(stage, path)
    fd = os.open(directory, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


class Frames:
    def __init__(self):
        self.buffer = bytearray()

    def feed(self, chunk):
        require(type(chunk) is bytes and chunk, "expected binary DPW bytes")
        self.buffer.extend(chunk)
        require(len(self.buffer) <= MAX_FRAME + 16, "oversize DPW frame")
        out = []
        while len(self.buffer) >= 16:
            magic, opcode, size = struct.unpack_from("<4sIQ", self.buffer)
            require(magic == b"DPW1" and 0 < size <= MAX_FRAME, "invalid DPW header")
            if len(self.buffer) < 16 + size:
                break
            out.append((opcode, bytes(self.buffer[16:16 + size]),
                        bytes(self.buffer[:16 + size])))
            del self.buffer[:16 + size]
        return out


class Capture:
    def __init__(self, directory, index=24):
        self.directory = Path(directory)
        require(self.directory.is_dir() and self.directory.stat().st_mode & 0o077 == 0,
                "private capture directory required")
        require(type(index) is int and index >= 2, "target must have a predecessor")
        self.index = index
        self.up = Frames()
        self.down = Frames()
        self.pending = deque()
        self.queries = 0
        self.sessions = {}
        self.pq_key = None
        self.requests = {}
        self.receipts = {}

    def _name(self, kind, index):
        return kind + ("" if index == self.index else f"-{index}") + ".json"

    def request(self, chunk):
        """Return True if the target request was saved in this call."""
        target = False
        for opcode, body, frame in self.up.feed(chunk):
            require(opcode in (1, 14, 18, 19), "unexpected DPW request")
            index = None
            if opcode == 14:
                sid = u64(body, 0)
                require(len(body) >= 61 and sid not in self.sessions, "invalid KSK stage")
                self.sessions[sid] = body
            if opcode == 19:
                self.queries += 1
                index = self.queries
                if index in (self.index - 1, self.index):
                    record = self._query(body, index)
                    record["request_frame_hex"] = frame.hex()
                    durable_json(self.directory / self._name("request", index), record)
                    self.requests[index] = record
                    target |= index == self.index
            self.pending.append((opcode, index))
            require(len(self.pending) <= 128, "too many outstanding DPW requests")
        return target

    def reply(self, chunk):
        """Return True if the target signed response was saved in this call."""
        target = False
        for opcode, body, frame in self.down.feed(chunk):
            require(self.pending, "unsolicited DPW reply")
            request_opcode, index = self.pending.popleft()
            require(opcode == 100, "DPW request failed")
            if request_opcode == 1:
                n = u32(body, 0)
                require(self.pq_key is None and len(body) == n + 1437,
                        "invalid HELLO response")
                start = n + 4 + 57 + 32
                digest, self.pq_key = body[start:start + 32], body[start + 32:]
                require(len(self.pq_key) == PQ_KEY
                        and hashlib.sha256(self.pq_key).digest() == digest,
                        "HELLO ML-DSA key mismatch")
            if index in self.requests:
                record = self._answer(body, index)
                record["reply_frame_hex"] = frame.hex()
                durable_json(self.directory / self._name("receipt", index), record)
                self.receipts[index] = record
                target |= index == self.index
        return target

    def _query(self, body, index):
        require(len(body) >= 16 and body[:4] == b"\0\x01\0\0",
                "expected one query and zero piggybacked ticks")
        fee = u64(body, 4)
        length = u32(body, 12)
        require(len(body) == 16 + length, "wrong multi query length")
        inner = body[16:]
        require(len(inner) >= 32 + QAUTH and inner[19] & 3 == 3,
                "expected inline QAUTH and row slice")
        sid, gid = u64(inner, 0), u64(inner, 8)
        qauth = inner[20:20 + QAUTH]
        offset, rows, query_len = (u32(inner, 20 + QAUTH), u32(inner, 24 + QAUTH),
                                   u32(inner, 28 + QAUTH))
        require(offset == 0 and rows == 1 and 32 + QAUTH + query_len == len(inner)
                and sid in self.sessions, "unexpected R1 query shape or session")
        stage = self.sessions[sid]
        return dict(format="DRGPKEV1", index=index, sid=sid, gid=gid, fee=fee,
                    qauth_wire_hex=qauth.hex(),
                    query_wire_hex=inner[32 + QAUTH:].hex(),
                    ksk_wire_hex=stage[61:].hex(),
                    request_payload_hex=inner.hex(),
                    request_sha256_hex=hashlib.sha256(inner).hexdigest(),
                    stage_payload_hex=stage.hex())

    def _answer(self, body, index):
        require(self.pq_key is not None and len(body) >= 24
                and body[:4] == b"\0\x01\0\0", "wrong multi answer echo")
        off = 20
        length = u32(body, off)
        off += 4
        require(off + length == len(body), "wrong multi answer length")
        sub = body[off:]
        pos = 24
        response_len = u32(sub, pos)
        pos += 4
        require(pos + response_len + 2 + 32 + WORKER_RECEIPT + 1 <= len(sub),
                "short packed answer")
        response = sub[pos:pos + response_len]
        pos += response_len
        root_count = int.from_bytes(sub[pos:pos + 2], "little")
        pos += 2
        require(root_count == 1, "wrong row root count")
        pos += 32
        worker = sub[pos:pos + WORKER_RECEIPT]
        pos += WORKER_RECEIPT
        mode = sub[pos]
        pos += 1
        require(mode == 2 and len(sub) - pos == STREAM_COMPACT,
                "expected compact signed R1 receipt")
        compact = sub[pos:]
        split = STREAM_BODY + ED448_SIG
        full = compact[:split] + self.pq_key + compact[split:]
        require(len(full) == STREAM_COMPACT + PQ_KEY, "bad expanded receipt")
        return dict(format="DRGPKEV1", index=index,
                    response_wire_hex=response.hex(),
                    worker_receipt_wire_hex=worker.hex(),
                    receipt_wire_hex=full.hex(),
                    receipt_compact_wire_hex=compact.hex(),
                    hello_mldsa44_pk_hex=self.pq_key.hex())
