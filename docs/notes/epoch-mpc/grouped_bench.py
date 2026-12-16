"""Cost of a persistent call and of replacing positions, checked against sorting.

All synthetic. Each public slot has a distinct test owner. Entry uses real
signatures and sealed shares. The caller authorizes turnover and one final
release per registration. No consensus, input proof or custody in this test.
"""
import json
from hashlib import sha256
from itertools import groupby
from statistics import median
from struct import pack
from time import perf_counter

import numpy as np

from cross import MPC, U, share_word
from grouped import Book, total
import positions as pos


class Clear:
    """Independent sort by limit, category and owner rank with real balances."""

    def __init__(self, ticks):
        self.top = ticks-1
        self.orders = {}
        self.reserve = 0

    def enter(self, ids, orders, maker):
        for i, (p, bid, qty) in zip(ids, orders, strict=True):
            self.orders[maker, i] = [p, bid*qty, (1-bid)*qty, (1-bid)*qty, bid*p*qty]

    def exit(self, ids, maker):
        return np.array([self.orders.pop((maker, i))[-2:] for i in ids], dtype=U)

    def clear(self):
        rows = []
        k = 0
        for (maker, rank), row in self.orders.items():
            p, b, a, _, _ = row
            if a + b:
                rows.append((p, 1 if maker else 2 if b else 0, rank, row))
                k += b
        rows.sort()
        remain, price = k, self.top
        for limit, _, _, (_, b, a, _, _) in rows:
            if b + a > remain:
                price = limit
                break
            remain -= a + b
        for limit, kind, _, row in rows:
            _, b, a, _, _ = row
            y = min(k, a+b)
            k -= y
            maker = kind == 1
            sold = y - b
            if maker:
                self.reserve += (price-limit)*sold
            row[1] = y if maker or b else 0
            row[2] = a+b-y if maker or a else 0
            row[3] -= sold
            row[4] += sold * (limit if maker else price)
        assert k == 0
        return price


def encode(grid, orders):
    rows = np.zeros((len(orders), 2, grid), dtype=U)
    for row, (p, side, qty) in zip(rows, orders, strict=True):
        row[side, p] = qty
    return rows


def admit(orders, ids, maker, grid, cap, t):
    """One newly keyed cohort. No keys of surviving owners are needed here."""
    ctx, seats, keys, sk, recipients = pos.setup(grid, [(maker, 0)]*len(ids))
    binding = b"Group/lots/v1" + ctx + pack("<II", t, cap) + np.array(ids, dtype=U).tobytes()
    ctx = sha256(binding).digest()
    sealed, seeds = zip(*(pos.seal_row(ctx, i, keys[i], recipients, row.ravel())
                          for i, row in enumerate(encode(grid, orders))))
    root, frozen = pos.freeze(ctx, grid, seats, sealed)
    raw = np.stack([pos.intake(ctx, grid, frozen, role, key, root)
                    for role, key in enumerate(sk)])
    # This benchmark provisions the second output pad at admission. Its
    # release is authorized exactly once, without inconsistent history forks.
    extra = np.array([[pos._mask(s[role], b"Y" + root) for s in seeds]
                      for role in range(3)], dtype=U)
    masks = np.stack([raw[:, :, -1], extra], axis=2)
    return raw[:, :, :-1].reshape(3, len(ids), 2, grid), masks


def run(n, makers, grid, cap, edits, seed, signed):
    rng = np.random.default_rng(seed)
    venue = Book(n, makers, grid, len(edits)+1, cap)
    ref = Clear(grid)
    pads = {False: np.zeros((3, n, 2), dtype=U), True: np.zeros((3, makers, 2), dtype=U)}
    ms = lambda start: 1000*(perf_counter()-start)
    ingress = 0
    output = 0
    lots = 0
    balances = [0, 0]
    checks = 0

    def enter(ids, maker=False):
        nonlocal ingress, lots
        orders = [(int(rng.integers(grid)), int(rng.integers(2)), int(rng.integers(1,cap+1)))
                  for _ in ids]
        if maker:
            orders = [(p, int(p < grid//2), q) for p, _, q in orders]
        for p, bid, q in orders:
            balances[bid] += p*q if bid else q
            lots += q
        ref.enter(ids, orders, maker)
        start = perf_counter()
        if signed:
            rows, masks = admit(orders, ids, maker, grid, cap, venue.history.n)
            ingress += len(ids)*(308+8*grid)
        else:
            rows = share_word(encode(grid, orders))
            masks = share_word(np.zeros((len(ids), 2), dtype=U))
        pads[maker][:, ids] = masks
        network = ms(start)
        start = perf_counter()
        venue.enter(ids, rows, maker)
        return network, ms(start)

    def leave(ids, maker=False):
        nonlocal output, checks
        start = perf_counter()
        shares = venue.exit(ids, maker)
        mask = pads[maker][:, ids]
        # Private delivery by combining the three masked shares. Harness
        # simulates each wallet's recovery. Only the masked vector is posted.
        posted = np.add.reduce(shares+mask, axis=0, dtype=U)
        output += posted.nbytes
        result = posted - np.add.reduce(mask, axis=0, dtype=U)
        elapsed = ms(start)
        expected = ref.exit(ids, maker)
        assert np.array_equal(result, expected), (venue.history.n, maker, ids)
        checks += len(ids)
        for side in range(2):
            balances[side] -= int(result[:, side].sum())
        return elapsed

    def close():
        expected = ref.clear()
        mpc = MPC()
        start = perf_counter()
        p = venue.close(mpc)
        elapsed = ms(start)
        assert p == expected, (venue.history.n, p, expected)
        return dict(close_ms=elapsed, dealer_ms=mpc.dealer.seconds*1000,
                    price_B=sum(mpc.round_bytes[:7]), fill_B=sum(mpc.round_bytes[7:]),
                    rounds=len(mpc.round_bytes), offline_B=mpc.dealer.bytes)

    first = enter(np.arange(n))
    second = enter(np.arange(makers), True)
    initial = dict(intake_ms=first[0]+second[0], insert_ms=first[1]+second[1],
                   lots=lots, **close())
    events = []
    for d in edits:
        if d:
            ids = rng.choice(n, size=d, replace=False)
            exit_ms = leave(ids)
            intake, insert = enter(ids)
        else:
            exit_ms = intake = insert = 0
        events.append(dict(replaced=d, exit_ms=exit_ms, intake_ms=intake,
                           insert_ms=insert, **close()))
    final = leave(np.arange(n))+leave(np.arange(makers), True)
    reserve = sum(int(total(spread)) for spread in venue.spreads)
    assert balances == [0, reserve] and reserve == ref.reserve >= 0
    by_size = []
    for d, group in groupby(events, key=lambda e: e["replaced"]):
        group = list(group)
        by_size.append(dict(replaced=d, calls=len(group),
                            **{k: median(e[k] for e in group) for k in group[0] if k != "replaced"}))
    return dict(traders=n, makers=makers, ticks=grid, cap=cap, signed=signed, first=initial,
                groups=by_size, final_exit_ms=final, total_entered_lots=lots,
                recovered_wallets=checks, ticket_B=ingress, posted_B=output,
                quote_reserve=ref.reserve)


def controls():
    # Partial at limit 1 then 3 units sold at 4. The residual bid gets 4 Y back.
    book = Book(2, 1, 5, 4, 5)
    book.enter([0,1], share_word(encode(5, [(1,0,5), (2,1,2)])))
    assert book.close(MPC()) == 1
    assert np.array_equal(book.exit([1]).sum(axis=0, dtype=U), [[2,2]])
    book.enter([1], share_word(encode(5, [(4,1,4)])))
    assert book.close(MPC()) == 4
    assert np.array_equal(book.exit([0,1]).sum(axis=0, dtype=U), [[0,14], [3,4]])
    # A tap removes the pre-existing LP position without charging its value
    # to the next period's spread. A thin book can expose a trader's limit.
    book = Book(2, 1, 6, 3, 5)
    book.enter([0], share_word(encode(6, [(1,0,1)])), True)
    book.enter([0], share_word(encode(6, [(4,1,1)])))
    assert book.close(MPC()) == 4
    assert np.array_equal(book.exit([0], True).sum(axis=0, dtype=U), [[0,1]])
    book.enter([1], share_word(encode(6, [(3,0,4)])))
    assert book.close(MPC()) == 3
    assert [int(total(s)) for s in book.spreads] == [3,0]
    for seed in range(40):
        run(15, 4, 2 + seed % 8, 1 + seed % 100, [0, 1, 8, 0, 3, 15, 2, 0], seed, False)
    print("Partial, price improvement and 360 differential closes passed", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("the reference checks require asserts")
    controls()
    for cap, signed in [(1, False), (100, True)]:
        report = run(8000, 2000, 256, cap, [0]*8+[10]*8+[100]*8+[1000]*4+[5000], 73, signed)
        print(json.dumps(report), flush=True)
