#!/usr/bin/env python3
"""Offline 27B transport discriminator. Run with python3 -B transport.py.

The inner fields follow WorkerQueryAuth, SignedStreamReceipt and Dispute58.
The two outer DPW1 opcodes and additional authorization are experimental.
No live endpoint, negotiation, retries, sketch check, court or payment here.
Uses Python cryptography with Ed448, Ed25519 and ML-DSA-44 support.
"""
import hashlib
import io
import struct
import unittest
from dataclasses import dataclass, replace

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import ed25519, ed448, mldsa
from plan import BONSAI, N, FEATURES, KSK, Q_BITS, UPLOAD, SLOTS

P = 288230373735792641
MODEL = bytes.fromhex("e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431")
HEADER = struct.Struct("<4sIQ")
QUERY, REPLY = 0x7F270001, 0x7F270002
AUTH = struct.Struct("<32sQ32s32sQQ")
RECEIPT = struct.Struct("<32s32sQIIQQ32s32s32s32sQ")
OUTER = b"epoch27/buyer-intent/test/v1"
PQ_CONTEXT = b"dreggference/stream-receipt"
SIGNED = RECEIPT.size + 64 + 1312 + 2420
ZERO = bytes(32)


def require(ok, why):
    if not ok:
        raise ValueError(why)


def sha(data):
    return hashlib.sha256(data).digest()


def words(raw):
    """Unsigned canonical packed residues; for signed B_in use x modulo P."""
    require(len(raw) % 116 == 0, "partial chunk")
    for pos in range(0, len(raw), 116):
        block = int.from_bytes(raw[pos:pos+116], "little")
        for _ in range(16):
            v = block & ((1 << Q_BITS) - 1)
            require(v < P, "noncanonical 58-bit residue")
            yield v
            block >>= Q_BITS


def tree(tag, leaves):
    leaves.extend([ZERO] * ((1 << (len(leaves)-1).bit_length()) - len(leaves)))
    while len(leaves) > 1:
        leaves = [sha(tag + leaves[i] + leaves[i+1]) for i in range(0, len(leaves), 2)]
    return leaves[0]


def chunks(raw, k, tag):
    for _ in words(raw):
        pass
    return tree(tag + b"/NODE/v1", [
        sha(tag + b"/CHUNK/v1" + struct.pack("<II", *divmod(i, k//16))
            + raw[i*116:(i+1)*116]) for i in range(len(raw)//116)
    ])


def upload_root(raw):
    require(len(raw) == UPLOAD, "wrong KSK size or S4 key")
    return sha(b"DPW/KROW/ROW/v1" + bytes(4) + chunks(raw, KSK, b"DPW/KSK58"))


def answer_root(raw):
    return tree(b"DPW/B58/NODE/v1", [
        sha(b"DPW/B58/CELL/v1" + struct.pack("<IQ", i, v))
        for i, v in enumerate(words(raw))
    ])


@dataclass(frozen=True)
class Slice:
    matrix: int
    key: int
    offset: int
    rows: int

    def shape(self):
        require(0 <= self.matrix < len(BONSAI), "wrong projection")
        require(self.key == self.matrix // 128, "wrong key shard")
        require((self.offset, self.rows) == (0, 5) or
                (5 <= self.offset < 9 and self.rows == 1), "not a live slice")
        return BONSAI[self.matrix]

    def shifted(self):
        self.shape()
        return (N.bit_length()-1) << 27 | (FEATURES//16) << 21 | self.offset << 10 | self.rows

    def size(self, kind):
        k, n = self.shape()
        if kind == QUERY:
            # Four bytes as in epoch.rs, QAUTH, then Ed448 intent signature.
            return 4 + AUTH.size + 57 + 114 + 114 + k*self.rows*Q_BITS//8
        require(kind == REPLY, "unsupported transport")
        return SIGNED + n*self.rows*Q_BITS//8


@dataclass(frozen=True)
class Pins:
    # An independently pinned model registration and session, never peer-supplied.
    tab: bytes
    model_id: int
    worker: bytes
    pq_hash: bytes
    client: bytes
    key_root: bytes
    seq: int
    fee: int
    min_slot: int

    def intent(self, header, body):
        return (OUTER + MODEL + struct.pack("<Q", self.model_id)
                + self.worker + self.pq_hash + header + body)


def exact(reader, length):
    buf = bytearray()
    while len(buf) < length:
        piece = reader.read(min(length-len(buf), 65536))
        require(piece, "truncated frame")
        buf.extend(piece)
    return bytes(buf)


def read_frame(reader, kind, s):
    magic, op, size = HEADER.unpack(exact(reader, HEADER.size))
    require(magic == b"DPW1" and op == kind, "unsupported frame; never downgrade")
    require(size == s.size(kind), "wrong size for pinned matrix and slice")
    return exact(reader, size)


def read_query(reader, s, pins):
    payload = read_frame(reader, QUERY, s)
    header = payload[:4]
    require(Slice(*header) == s, "changed schedule")
    body, pk, auth, intent, raw = (payload[4:124], payload[124:181], payload[181:295],
                                   payload[295:409], payload[409:])
    require(pk == pins.client, "wrong buyer")
    key = ed448.Ed448PublicKey.from_public_bytes(pk)
    key.verify(auth, b"DRGCHN/QAUTH/v1" + body)
    key.verify(intent, pins.intent(header, body))
    root = chunks(raw, s.shape()[0], b"DPW/Q58")
    require(AUTH.unpack(body) == (pins.tab, pins.seq, root, pins.key_root,
                                  pins.min_slot, pins.fee), "wrong authorization")
    return root


def read_reply(reader, s, pins, pending_root, observed_slot):
    """Return ciphertext only. Verification and decryption still need the private buyer."""
    payload = read_frame(reader, REPLY, s)
    body, signature, pq, attestation = (payload[:232], payload[232:296],
                                        payload[296:1608], payload[1608:SIGNED])
    raw = payload[SIGNED:]
    tab, worker, model, matrix, shifted, seq, slot, q, k, y, b, fee = RECEIPT.unpack(body)
    require((tab, worker, model, matrix, shifted, seq, q, k, fee) ==
            (pins.tab, pins.worker, pins.model_id, s.matrix, s.shifted(),
             pins.seq, pending_root, pins.key_root, pins.fee), "receipt mismatch")
    require(slot >= pins.min_slot and abs(slot-observed_slot) <= 16, "stale slot")
    require(y != ZERO and b != ZERO and y != b, "invalid roots")
    require(sha(pq) == pins.pq_hash and pins.pq_hash != ZERO, "wrong operator PQ key")
    msg = b"DRGCHN/SATTS/v1" + sha(b"DRGCHN/SRCPT/v1" + body)
    ed25519.Ed25519PublicKey.from_public_bytes(worker).verify(signature, msg)
    mldsa.MLDSA44PublicKey.from_public_bytes(pq).verify(attestation, msg, PQ_CONTEXT)
    require(answer_root(raw) == b, "wrong ciphertext")
    return raw


def totals():
    slices = [Slice(i, i//128, off, rows) for off, rows in
              [(0, 5), (5, 1), (6, 1), (7, 1), (8, 1)] for i in range(256)]
    up, down = [sum(HEADER.size+s.size(op) for s in slices) for op in (QUERY, REPLY)]
    # Rust HTTP staging bills all slots of each eagerly or lazily staged matrix.
    charge = UPLOAD
    for i, (_, n) in enumerate(BONSAI):
        charge += n * SLOTS * 8
        if charge > 32 << 20:
            return dict(queries=len(slices), uploads=2*UPLOAD, up=up, down=down,
                        first_single_session_overflow=i, charged=charge,
                        largest_h0_bytes=max(n for _, n in BONSAI)*KSK*8)
    raise AssertionError("quota assumptions changed")


class TestWire(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.s = Slice(255, 1, 8, 1)
        cls.client = ed448.Ed448PrivateKey.generate()
        cls.worker = ed25519.Ed25519PrivateKey.generate()
        cls.pq = mldsa.MLDSA44PrivateKey.generate()
        cls.pk = cls.pq.public_key().public_bytes_raw()
        cls.p = Pins(sha(b"fixture"), 11, cls.worker.public_key().public_bytes_raw(),
                     sha(cls.pk), cls.client.public_key().public_bytes_raw(),
                     upload_root(bytes(UPLOAD-1) + b"\x01"), 1280, 1, 100)
        cls.x = bytes(cls.s.shape()[0] * 58 // 8)
        cls.y = bytes(cls.s.shape()[1] * 58 // 8)
        cls.root = chunks(cls.x, cls.s.shape()[0], b"DPW/Q58")

    def request(self):
        p, s = self.p, self.s
        body = AUTH.pack(p.tab, p.seq, self.root, p.key_root, p.min_slot, p.fee)
        h = bytes((s.matrix, s.key, s.offset, s.rows))
        return (HEADER.pack(b"DPW1", QUERY, s.size(QUERY)) + h + body + p.client
                + self.client.sign(b"DRGCHN/QAUTH/v1" + body)
                + self.client.sign(p.intent(h, body)) + self.x)

    def reply(self, shifted=None):
        p, s = self.p, self.s
        body = RECEIPT.pack(p.tab, p.worker, p.model_id, s.matrix,
                            s.shifted() if shifted is None else shifted, p.seq, 101,
                            self.root, p.key_root, sha(b"Y"), answer_root(self.y), p.fee)
        m = b"DRGCHN/SATTS/v1" + sha(b"DRGCHN/SRCPT/v1" + body)
        return (HEADER.pack(b"DPW1", REPLY, s.size(REPLY)) + body + self.worker.sign(m)
                + self.pk + self.pq.sign(m, PQ_CONTEXT) + self.y)

    def test_rust_wire_golden(self):
        # Independent hfhss_wire::col_dispute::dispute58::host builders.
        # The single-row KSK here has only its final residue set to 2^50.
        self.assertEqual(self.p.key_root.hex(),
                         "0836547fdf7421e33de5c64252ed52a6132f0d4d47fde2a98e0069643dc518f1")
        self.assertEqual(chunks(self.y, 5120, b"DPW/Q58").hex(),
                         "1d4519cb8a0c6fec4e62e2cce62db0f65711a8eea5008e585a5ce0fc10681bda")
        self.assertEqual(answer_root(self.y).hex(),
                         "8e169e54d6f50c2f051b3f3815f3dcb49b58242347d77389ebd8cb09177bd69b")

    def test_schedule_and_quota(self):
        self.assertEqual(totals()["queries"], 1280)
        self.assertEqual(totals()["first_single_session_overflow"], 4)
        self.assertEqual(totals()["charged"], 41449472)
        self.assertEqual(Slice(0, 0, 0, 5).shifted(), 0x58400005)
        with self.assertRaises(ValueError):
            upload_root(bytes(8 * 2048 * 58 // 8))

    def test_read_only_header_on_wrong_route_or_size(self):
        for op, n in [(15, self.s.size(QUERY)), (QUERY, 1 << 63), (QUERY, 0)]:
            stream = io.BytesIO(HEADER.pack(b"DPW1", op, n))
            with self.assertRaisesRegex(ValueError, "unsupported|wrong size"):
                read_query(stream, self.s, self.p)
            self.assertEqual(stream.tell(), 16)

    def test_canonical_auth_and_retargeting(self):
        request = self.request()
        self.assertEqual(read_query(io.BytesIO(request), self.s, self.p), self.root)
        # QAUTH is intact. A different matrix has the same shape and key shard.
        forged = bytearray(request)
        forged[16] = 251
        with self.assertRaises(InvalidSignature):
            read_query(io.BytesIO(forged), replace(self.s, matrix=251), self.p)
        forged = bytearray(request)
        forged[18] = 7
        with self.assertRaises(InvalidSignature):
            read_query(io.BytesIO(forged), replace(self.s, offset=7), self.p)
        with self.assertRaises(ValueError):
            read_query(io.BytesIO(request[:-116]+P.to_bytes(116, "little")), self.s, self.p)
        with self.assertRaises(ValueError):
            read_query(io.BytesIO(request), self.s, replace(self.p, key_root=sha(b"other")))

    def test_signed_shift_and_pins(self):
        r = self.reply()
        def accept(frame, pins=self.p, now=101):
            return read_reply(io.BytesIO(frame), self.s, pins, self.root, now)
        self.assertEqual(accept(r), self.y)
        for invalid in [r[:-1], r[:-1]+b"\x01", self.reply(1),
                        self.reply(replace(self.s, offset=7).shifted())]:
            with self.assertRaises(ValueError):
                accept(invalid)
        for i in (16+232, 16+1608):
            corrupt = bytearray(r)
            corrupt[i] ^= 1
            with self.assertRaises(InvalidSignature):
                accept(corrupt)
        for bad in (replace(self.p, model_id=12), replace(self.p, seq=5),
                    replace(self.p, pq_hash=sha(b"wrong")), replace(self.p, fee=2)):
            with self.assertRaises(ValueError):
                accept(r, bad)
        with self.assertRaises(ValueError):
            accept(r, now=118)


if __name__ == "__main__":
    print(totals())
    unittest.main()
