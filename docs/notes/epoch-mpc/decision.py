"""Single-slot admission safety fixture. Assumes four pinned verification keys."""
from hashlib import sha256
from struct import pack

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

from positions import book_root, intake, manifest, Venue


def record(ctx, digest):
    return b"PositionCross/closed/v1" + ctx + digest


class Voter:
    def __init__(self):
        self.key = Ed25519PrivateKey.generate()
        self.locks = {}

    def vote(self, ctx, digest):
        if self.locks.setdefault(ctx, digest) != digest:
            return None
        return self.key.sign(record(ctx, digest))


def gate(ctx, root, keys, votes):
    if len(keys) != 4 or len(votes) != 4 or len({k.public_bytes_raw() for k in keys}) != 4:
        return False
    count = 0
    for pk, sig in zip(keys, votes, strict=True):
        if sig is not None:
            try:
                pk.verify(sig, record(ctx, root))
            except InvalidSignature:
                continue
            count += 1
    return count >= 3


def decision_root(ctx, book, beacon):
    if len(beacon) != 32:
        raise ValueError("bad beacon")
    return sha256(b"PositionCross/ranked/v1" + book_root(ctx, book) + beacon).digest()


def priority(roster, root):
    # Order only public indices. Never permute active LPs out of ladder order.
    return sorted(range(len(roster)), key=lambda i: (
        roster[i].lp, b"" if roster[i].lp else sha256(root + pack("<I", i)).digest(), i))


def admitted(ctx, grid, roster, frozen, sk, closes, beacon, keys, votes):
    """The caller fixes the authenticated registry and runs freeze first."""
    if len(ctx) != 64 or ctx[32:] != manifest(grid, closes, roster, [s.public_key() for s in sk]):
        raise ValueError("registration mismatch")
    root = decision_root(ctx, frozen, beacon)
    if not gate(ctx, root, keys, votes):
        raise ValueError("unconfirmed decision")
    perm = priority(roster, root)
    matrices = [intake(ctx, grid, frozen, i, key, root)[perm] for i, key in enumerate(sk)]
    return Venue([roster[i] for i in perm], matrices, closes), perm
