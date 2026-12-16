"""Two-sided standing positions. Local three-party simulation, honest clients only.

One unit per unique funded slot is assumed, never inferred from a signature.
The roster fixes keys, lifetime, LP flag and tie priority. All LP slots exit
at the final close. No intermediate private result is opened to any owner.
"""
from dataclasses import dataclass
from hashlib import sha256, shake_256
import hmac
from secrets import token_bytes
from struct import pack

import numpy as np
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey
from cryptography.hazmat.primitives.hpke import AEAD, KDF, KEM, Suite

from cross import MPC, U

HPKE = Suite(KEM.X25519, KDF.HKDF_SHA256, AEAD.CHACHA20_POLY1305)


@dataclass(frozen=True)
class Seat:
    key: object
    lp: bool
    start: int


@dataclass(frozen=True)
class Ticket:
    rank: int
    boxes: tuple
    signature: bytes


def setup(grid, roles, closes=2):
    """Test-only authenticated setup. Position indices are already assigned."""
    if not 2 <= grid < 2**31 or len(roles) >= 2**31:
        raise ValueError("book out of range")
    if any(not 0 <= start < closes for _, start in roles):
        raise ValueError("bad epoch")
    keys = [Ed25519PrivateKey.generate() for _ in roles]
    seats = [Seat(key.public_key(), lp, start)
             for key, (lp, start) in zip(keys, roles, strict=True)]
    sk = [X25519PrivateKey.generate() for _ in range(3)]
    recipients = [key.public_key() for key in sk]
    ctx = token_bytes(32) + manifest(grid, closes, seats, recipients)
    return ctx, seats, keys, sk, recipients


def manifest(grid, closes, seats, recipients):
    h = sha256(b"PositionCross/research/v1" + pack("<II", grid, closes))
    for pk in recipients:
        h.update(pk.public_bytes_raw())
    for s in seats:
        h.update(s.key.public_bytes_raw() + pack("<?I", s.lp, s.start))
    return h.digest()


def expand(seed, grid):
    # Two independently seeded random rows and one dense correction.
    data = shake_256(b"PositionCross/row/v1" + seed).digest(4 * (2*grid))
    return np.frombuffer(data, dtype=U)


def _mask(seed, root):
    return int.from_bytes(hmac.digest(seed, b"PositionCross/report/v1" + root, "sha256")[:4],
                          "little")


def wallet_mask(seeds, root):
    return _mask(seeds[0], root) ^ _mask(seeds[1], root) ^ _mask(seeds[2], root)


def submit(ctx, grid, rank, key, recipients, price, bid):
    if not 0 <= price < grid or bid not in (0, 1):
        raise ValueError("invalid client input")
    row = np.zeros(2*grid, dtype=U)
    row[int(bid)*grid + price] = 1
    return seal_row(ctx, rank, key, recipients, row)


def seal_row(ctx, rank, key, recipients, row):
    """Encode an even-width row. Each caller binds its own policy in ctx."""
    if row.dtype != U or row.ndim != 1 or len(row) % 2:
        raise ValueError("wrong row shape")
    seeds = (token_bytes(32), token_bytes(32), token_bytes(32))
    correction = row.copy()
    for seed in seeds[:2]:
        correction -= expand(seed, len(row)//2)
    header = ctx + pack("<I", rank)
    boxes = tuple(HPKE.encrypt(share, pk, header + bytes([party]))
                  for party, (share, pk) in enumerate(zip(
                      (seeds[0], seeds[1], seeds[2]+correction.tobytes()), recipients, strict=True)))
    return Ticket(rank, boxes, key.sign(header + b"".join(boxes))), seeds


def freeze(ctx, grid, roster, deliveries):
    """Verify one signed envelope per preassigned seat. No partial close."""
    ordered = [None] * len(roster)
    for t in deliveries:
        if not 0 <= t.rank < len(roster) or ordered[t.rank] is not None:
            raise ValueError("duplicate or unknown seat")
        if tuple(map(len, t.boxes)) != (80, 80, 80 + 8*grid):
            raise ValueError("noncanonical envelope")
        roster[t.rank].key.verify(t.signature, ctx + pack("<I", t.rank) + b"".join(t.boxes))
        ordered[t.rank] = t
    if None in ordered:
        raise ValueError("incomplete close")
    return book_root(ctx, ordered), ordered


def book_root(ctx, ordered):
    h = sha256(ctx)
    for t in ordered:
        h.update(pack("<I", t.rank))
        for box in t.boxes:
            h.update(box)
        h.update(t.signature)
    return h.digest()


def intake(ctx, grid, ordered, party, sk, root):
    """Each role decrypts its own column. None needs the other two keys."""
    matrix = np.empty((len(ordered), 2*grid+1), dtype=U)
    for i, t in enumerate(ordered):
        data = HPKE.decrypt(t.boxes[party], sk, ctx + pack("<IB", i, party))
        seed = data[:32]
        matrix[i, :-1] = expand(seed, grid) if party < 2 else np.frombuffer(data[32:], dtype=U)
        matrix[i, -1] = _mask(seed, root)
    return matrix


def sum32(x, axis):
    return x.sum(axis=axis, dtype=U)


class Venue:
    def __init__(self, roster, matrices, closes=2):
        self.lp = np.array([s.lp for s in roster], dtype=bool)
        self.start = np.array([s.start for s in roster])
        self.closes = closes
        self.epoch = 0
        self.rows = np.stack(matrices)
        self.ask, self.bid = np.split(self.rows[:, :, :-1], 2, axis=2)
        # Low bit is final quote-side membership. High bits store a filled
        # trader's tick. Each owner's pad is XOR-shared independently.
        self.output = self.rows[:, :, -1]
        self.output ^= sum32(self.bid, 2) & 1

    def advance(self):
        if self.epoch >= self.closes:
            raise ValueError("already closed")
        mpc = MPC()
        active = self.start <= self.epoch
        ask, bid = self.ask, self.bid
        # Preserve unopened seats. Fully filled trader rows sum to zero in
        # the ring and stay padded. Every LP lot remains in the ladder.
        bids = sum32(bid[:, active], 1)
        totals = bids + sum32(ask[:, active], 1)
        k = sum32(bids, 1)
        p = mpc.ladder(np.column_stack((totals, k)))["price"]
        budget = k - sum32(totals[:, :p], 1)
        a, b = ask[:, :, p].copy(), bid[:, :, p].copy()
        # Equal limits on the Y side: trader asks first, then LP edges
        # in their frozen order, then trader bids. Reversing the latter
        # priority would strand an equal-price pair. Compute both possible
        # ranks for every row without revealing a trader's side or tick.
        trader = active & ~self.lp
        sellers = np.cumsum(a * trader, axis=1, dtype=U)
        makers = np.cumsum((a + b) * (self.lp & active), axis=1, dtype=U)
        buyers = np.cumsum(b * trader, axis=1, dtype=U)
        makers += sellers[:, -1:]
        buyers += makers[:, -1:]
        after = np.concatenate((np.where(self.lp, makers, sellers),
                                np.where(self.lp, makers, buyers)), axis=1)
        take = mpc.negative(budget[:, None] - after)
        take[0] ^= 1
        both = np.concatenate((a, b), axis=1)
        qa, qb = np.split(mpc.mul_bit(take, both), 2, axis=1)
        # A moved ticket changes side. Its parity can be read locally on
        # additive shares as an XOR share, since the ring is mod 2^32.
        changed = (sum32(ask[:, :, :p], 2) + qa +
                   sum32(bid[:, :, p+1:], 2) + b - qb) & 1
        changed *= active
        self.output ^= changed
        self.output ^= (changed * ~self.lp) * np.uint32(p << 1)
        # Below p all lots finish on Y, above p on X. Absorb filled
        # traders. LPs instead return to the opposite side of the book.
        roll = self.lp & active
        bid[:, roll, :p] += ask[:, roll, :p]
        ask[:, roll, p+1:] += bid[:, roll, p+1:]
        ask[:, active, :p] = 0
        bid[:, active, p+1:] = 0
        ask[:, active, p] = (a - qa + (b - qb) * self.lp)[:, active]
        bid[:, active, p] = (qb + qa * self.lp)[:, active]
        self.epoch += 1
        return p, mpc

    def finish(self):
        if self.epoch != self.closes or self.output is None:
            raise ValueError("no terminal report")
        # Three masked words per ticket go to the output combiner.
        masked = np.bitwise_xor.reduce(self.output, axis=0)
        self.output = None
        return masked
