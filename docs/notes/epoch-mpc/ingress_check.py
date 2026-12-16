"""Differential and negative controls for the factored intake."""
from dataclasses import replace
from itertools import product
from struct import pack

from cryptography.exceptions import InvalidSignature, InvalidTag
import numpy as np

from check_positions import refuse
from cross import MPC, U, share_word
from ingress import aggregate, factor_context, factor_ticket, measure, prepare, shape
import positions as pos


def algebra():
    for grid in (2, 3, 4, 5, 13, 16, 17, 64, 127, 128, 129, 256, 511, 1025):
        r, c = shape(grid)
        assert r * c >= 2 * grid and (r+c) % 2 == 0
        # Different multiplicities make transposition and ordering observable.
        flat = np.repeat(np.arange(2*grid), 1 + np.arange(2*grid) % 7)
        n = len(flat)
        x = np.zeros((n, r+c), dtype=U)
        x[np.arange(n), flat // c] = x[np.arange(n), r + flat % c] = 1
        shares = share_word(x)
        messages = prepare(n, r, c)
        mpc = MPC()
        result = aggregate(shares, r, c, messages, mpc)
        expected = np.bincount(flat, minlength=r*c)
        np.testing.assert_array_equal(pos.sum32(result, 0), expected)
        assert mpc.round_bytes == [24 * n * (r + c)]
        assert sum(map(len, messages)) == 160 + 4*r*c
        # The dealer is trusted. A corrupted correction silently changes totals.
        broken = messages[2][:32] + bytes([messages[2][32] ^ 1]) + messages[2][33:]
        wrong = aggregate(shares, r, c, messages[:2] + [broken], MPC())
        assert pos.sum32(wrong, 0)[0] != expected[0]


def envelopes():
    grid = 13
    r, c = shape(grid)
    width = (r + c) // 2
    ctx, seats, keys, sk, recipients = pos.setup(grid, [(False, 0)], closes=1)
    ctx = factor_context(ctx)
    args = (ctx, grid, 0, keys[0], recipients)
    for p, b in ((grid, 0), (-1, 1), (0, 2)):
        refuse(lambda: factor_ticket(*args, p, b))
    ticket = factor_ticket(*args, 0, 1)
    root, ordered = pos.freeze(ctx, width, seats, [ticket])
    refuse(lambda: pos.freeze(ctx, width, seats, [ticket, ticket]))
    refuse(lambda: pos.freeze(ctx, width, seats, []))
    refuse(lambda: pos.freeze(ctx, grid, seats, [ticket]))
    refuse(lambda: pos.freeze(ctx + b"x", width, seats, [ticket]), InvalidSignature)
    refuse(lambda: pos.intake(ctx, width, ordered, 0, sk[1], root), InvalidTag)
    bad = replace(ticket, signature=bytes(64))
    refuse(lambda: pos.freeze(ctx, width, seats, [bad]), InvalidSignature)

    # A malicious signer can add a second row coordinate. Both HPKE and
    # signature checks succeed. A deployed client needs a validity proof.
    header = ctx + pack("<I", 0)
    data = pos.HPKE.decrypt(ticket.boxes[2], sk[2], header + bytes([2]))
    correction = np.frombuffer(data[32:], dtype=U).copy()
    correction[0] += 1
    box = pos.HPKE.encrypt(data[:32] + correction.tobytes(), recipients[2], header + bytes([2]))
    boxes = ticket.boxes[:2] + (box,)
    evil = pos.Ticket(0, boxes, keys[0].sign(header + b"".join(boxes)))
    root, ordered = pos.freeze(ctx, width, seats, [evil])
    shares = np.stack([pos.intake(ctx, width, ordered, i, k, root)[:, :-1]
                       for i, k in enumerate(sk)])
    hist = aggregate(shares, r, c, prepare(1, r, c), MPC())
    assert int(pos.sum32(hist, 0)[:2*grid].sum()) == 2


def pipeline():
    for g in (2, 3, 13, 129):
        books = [[(0, 0)], [(g-1, 1)] * 11, [(0, 1)] * 5 + [(0, 0)] * 5,
                 list(product(range(g), (0, 1)))]
        for orders in books:
            n = len(orders)
            dense, factors = [measure(n, g, 7, flag, orders) for flag in (False, True)]
            assert dense["price"] == factors["price"]
            r, c = shape(g)
            assert dense["total_B"] == (308 + 8*g) * n
            assert factors["total_B"] == (308 + 28*(r+c)) * n + ((n+6)//7) * (160+4*r*c)


if __name__ == "__main__":
    algebra()
    envelopes()
    pipeline()
    print("14 matrix domains, 16 signed books and malformed envelopes checked")
