#!/usr/bin/env python3
"""Three-share price crossing experiment. See README.md for the trust boundary."""
import argparse
import json
from math import prod
from pathlib import Path
from secrets import token_bytes
from time import perf_counter

import numpy as np

U = np.dtype("<u4")
B = np.uint8


def words(shape):
    return np.frombuffer(token_bytes(4 * prod(shape)), dtype=U).reshape(shape)


def bits(shape):
    n = prod(shape)
    return np.unpackbits(np.frombuffer(token_bytes((n + 7) // 8), dtype=B),
                         count=n).reshape(shape)


def share_word(x):
    a, b = words((2, *x.shape))
    return np.stack([a, b, x - a - b])


def share_bit(x):
    a, b = bits((2, *x.shape))
    return np.stack([a, b, x ^ a ^ b])


def unpack(x):
    """Little-endian bit order within a word, final axis = bit number."""
    return ((x[..., None] >> np.arange(32, dtype=U)) & 1).astype(B)


def packed_size(n):
    return (n + 7) // 8


class Dealer:
    """Independent trusted offline dealer, generating each correlation once."""

    def __init__(self):
        self.bytes = 0
        self.gates = 0
        self.masks = 0
        self.selectors = 0
        self.seconds = 0.0

    def mask(self, shape):
        start = perf_counter()
        r = words(shape)
        pair = share_word(r), share_bit(unpack(r))
        self.bytes += 3 * 8 * r.size
        self.masks += r.size
        self.seconds += perf_counter() - start
        return pair

    def triples(self, shape):
        start = perf_counter()
        a, b = bits((2, *shape))
        triple = share_bit(a), share_bit(b), share_bit(a & b)
        self.bytes += 3 * packed_size(3 * a.size)
        self.gates += a.size
        self.seconds += perf_counter() - start
        return triple

    def selector(self, shape):
        start = perf_counter()
        b, m = bits(shape), words(shape)
        corr = share_bit(b), share_word(b.astype(U)), share_word(m), share_word(b * m)
        self.bytes += 3 * (packed_size(b.size) + 12 * b.size)
        self.selectors += b.size
        self.seconds += perf_counter() - start
        return corr


class MPC:
    """Vectorize parties on axis 0. Only open() combines separate parties."""

    def __init__(self):
        self.dealer = Dealer()
        self.round_bytes = []

    def open(self, binary=None, arithmetic=None):
        # In one all-to-all exchange each party sends a packed copy to both peers.
        # Reduction simulates what each recipient does with the three messages.
        size = 0
        x = y = None
        if binary is not None:
            wire = np.packbits(binary.reshape(3, -1), axis=1)
            size += wire.shape[1]
            x = np.unpackbits(np.bitwise_xor.reduce(wire, axis=0),
                              count=binary[0].size).reshape(binary.shape[1:])
        if arithmetic is not None:
            size += arithmetic[0].nbytes
            y = np.add.reduce(arithmetic, axis=0, dtype=U)
        self.round_bytes.append(6 * size)
        return x, y

    def band(self, x, y):
        """One parallel batch of Beaver AND gates on XOR shares."""
        a, b, c = self.dealer.triples(x.shape[1:])
        (d, e), _ = self.open(binary=np.stack([x ^ a, y ^ b], axis=1))
        z = c ^ (d & b) ^ (e & a)
        z[0] ^= d & e
        return z

    def negative(self, x):
        """Shared MSB of ring word x via public (x - r) plus Boolean-shared r."""
        r, rb = self.dealer.mask(x.shape[1:])
        _, delta = self.open(arithmetic=x - r)
        db = unpack(delta)
        g = rb[..., :31] & db[..., :31]
        p = rb[..., :31].copy()
        p[0] ^= db[..., :31]
        # A block sends carry c to g XOR (p AND c). Compose adjacent low/high
        # blocks in parallel. When odd, carry the low singleton through.
        while g.shape[-1] > 1:
            odd = g.shape[-1] % 2
            low = slice(odd, None, 2)
            high = slice(odd + 1, None, 2)
            lhs = np.stack([p[..., high], p[..., high]], axis=1)
            rhs = np.stack([g[..., low], p[..., low]], axis=1)
            gp, pp = np.moveaxis(self.band(lhs, rhs), 1, 0)
            g = np.concatenate([g[..., :odd], g[..., high] ^ gp], axis=-1)
            p = np.concatenate([p[..., :odd], pp], axis=-1)
        msb = rb[..., 31] ^ g[..., 0]
        msb[0] ^= db[..., 31]
        return msb

    def price(self, onehot):
        """Locally XOR public addresses selected by a shared one-hot vector."""
        grid = onehot.shape[1]
        width = (grid - 1).bit_length()
        addresses = unpack(np.arange(grid, dtype=U))[:, :width]
        # Byte overflow preserves parity, including for grids wider than 255.
        shares = (onehot @ addresses) & 1
        out, _ = self.open(binary=shares)
        return sum(int(b) << i for i, b in enumerate(out))

    def mul_bit(self, x, y):
        """XOR-shared bit times ring-shared quantity, with one mixed triple."""
        rb, r, m, rm = self.dealer.selector(x.shape[1:])
        d, e = self.open(binary=x ^ rb, arithmetic=y - m)
        ry = rm + r * e
        return np.where(d, y - ry, ry)

    def ladder(self, rows):
        # Last word is the number K of Y-backed lots. For each tick except
        # the last, test cumulative count > K. Force last true for K == total.
        prefix = np.cumsum(rows[:, :-2], axis=1, dtype=U)
        above = self.negative(rows[:, -1:] - prefix)
        end = np.array([[1], [0], [0]], dtype=B)
        flags = np.concatenate([above, end], axis=1)
        flags[:, 1:] ^= above
        return dict(price=self.price(flags))

    def auction(self, rows):
        bid, ask = np.split(rows, 2, axis=1)
        demand = np.cumsum(bid[:, ::-1], axis=1, dtype=U)[:, ::-1]
        supply = np.cumsum(ask, axis=1, dtype=U)
        # Last strict rise of min(D,S), with tick 0 as the default.
        tests = np.concatenate([0 - ask, supply - ask - demand, supply - demand], axis=1)
        positive, room, short_supply = np.split(self.negative(tests), 3, axis=1)
        rise = self.band(positive, room)
        rise[:, 0] = [1, 0, 0]
        stride = 1
        while stride < rise.shape[1]:
            left, right = rise[:, :-stride], rise[:, stride:]
            rise[:, :-stride] = left ^ right ^ self.band(left, right)
            stride *= 2
        winner = rise.copy()
        winner[:, :-1] ^= rise[:, 1:]
        price = self.price(winner)
        # Price is public now. Secretly choose the smaller side at that tick.
        slot = slice(price, price + 1)
        d, s = demand[:, slot], supply[:, slot]
        v = d + self.mul_bit(short_supply[:, slot], s - d)
        _, volume = self.open(arithmetic=v)
        return dict(price=price, volume=int(volume[0]))


def cross(mode, rows):
    if mode not in ("ladder", "auction"):
        raise ValueError("expected ladder or auction")
    if rows.dtype != U or rows.ndim != 2 or rows.shape[0] != 3:
        raise ValueError("three rows of little-endian u32 shares required")
    width = rows.shape[1]
    grid = width - 1 if mode == "ladder" else width // 2
    if grid < 2 or (mode == "auction" and width % 2):
        raise ValueError("invalid share file length")
    mpc = MPC()
    start = perf_counter()
    result = mpc.ladder(rows) if mode == "ladder" else mpc.auction(rows)
    elapsed = perf_counter() - start
    dealer = mpc.dealer
    return dict(mode=mode, grid=grid, **result, masks=dealer.masks, ands=dealer.gates,
                selectors=dealer.selectors, offline_bytes=dealer.bytes,
                online_bytes=sum(mpc.round_bytes), rounds=len(mpc.round_bytes),
                round_bytes=mpc.round_bytes, dealer_ms=round(dealer.seconds * 1000, 3),
                online_ms=round((elapsed - dealer.seconds) * 1000, 3))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("ladder", "auction"))
    parser.add_argument("shares", type=Path, nargs=3)
    args = parser.parse_args()
    rows = np.stack([np.frombuffer(path.read_bytes(), dtype=U) for path in args.shares])
    print(json.dumps(cross(args.mode, rows)))
