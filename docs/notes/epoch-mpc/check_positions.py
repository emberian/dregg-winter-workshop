"""Reference model, negative controls and isolated local timing."""
import json
import random
from dataclasses import replace
from itertools import product
from secrets import token_bytes
from time import perf_counter

import numpy as np
from cryptography.exceptions import InvalidSignature, InvalidTag

from positions import U, freeze, intake, setup, submit, wallet_mask
from decision import Voter, admitted, decision_root


def oracle(grid, orders, closes):
    """The only sort of plaintext limits in this experiment, outside the MPC."""
    live = set()
    side = [int(bid) for _, bid, _, _ in orders]
    execution = [0] * len(orders)
    prices = []
    for epoch in range(closes):
        live.update(i for i, (_, _, _, first) in enumerate(orders) if first == epoch)
        queue = sorted(live, key=lambda i: (orders[i][0], 1 if orders[i][2]
                                           else 2*side[i], i))
        k = sum(side[i] for i in queue)
        p = orders[queue[k]][0] if k < len(queue) else grid-1
        prices.append(p)
        for rank, i in enumerate(queue):
            if side[i] != int(rank < k):
                side[i] = 1 - side[i]
                if not orders[i][2]:
                    live.remove(i)
                    execution[i] = p
    return prices, [s + 2*t for s, t in zip(side, execution)]


def refuse(fn, error=ValueError):
    try:
        fn()
    except error:
        return
    raise AssertionError("invalid operation accepted")


def check(grid, orders, closes=2, controls=False):
    roster = [(lp, first) for _, _, lp, first in orders]
    ctx, seats, keys, sk, recipients = setup(grid, roster, closes)
    t0 = perf_counter()
    tickets, seeds = zip(*(submit(ctx, grid, i, keys[i], recipients, price, bid)
                           for i, (price, bid, _, _) in enumerate(orders)))
    t1 = perf_counter()
    delivery = list(tickets)
    random.Random(791).shuffle(delivery)
    initial, frozen = freeze(ctx, grid, seats, delivery)
    # Ideal post-freeze randomness. No beacon protocol in this experiment.
    beacon = token_bytes(32)
    root = decision_root(ctx, frozen, beacon)
    voters = [Voter() for _ in range(4)]
    public = [v.key.public_key() for v in voters]
    votes = [v.vote(ctx, root) for v in voters[:3]] + [None]
    t2 = perf_counter()
    venue, perm = admitted(ctx, grid, seats, frozen, sk, closes, beacon, public, votes)
    t3 = perf_counter()
    if controls:
        assert initial == freeze(ctx, grid, seats, list(reversed(tickets)))[0]
        refuse(lambda: freeze(ctx, grid, seats, tickets[1:]))
        refuse(lambda: freeze(ctx, grid, seats, tickets + tickets[:1]))
        refuse(lambda: freeze(bytes(32), grid, seats, tickets), InvalidSignature)
        boxes = tickets[0].boxes
        broken = bytes([boxes[0][0] ^ 1]) + boxes[0][1:]
        changed = replace(tickets[0], boxes=(broken,) + boxes[1:])
        refuse(lambda: freeze(ctx, grid, seats, (changed,)+tickets[1:]), InvalidSignature)
        refuse(lambda: intake(ctx, grid, tickets, 0, sk[1], root), InvalidTag)
        refuse(lambda: admitted(ctx, grid, seats, frozen, sk, closes-1, beacon, public, votes))
        altered = [replace(seats[0], lp=not seats[0].lp)] + seats[1:]
        refuse(lambda: admitted(ctx, grid, altered, frozen, sk, closes, beacon, public, votes))
        refuse(venue.finish)
    prices, charges = [], []
    for _ in range(closes):
        before = perf_counter()
        price, mpc = venue.advance()
        elapsed = perf_counter() - before
        prices.append(price)
        charges.append(dict(ands=mpc.dealer.gates, selectors=mpc.dealer.selectors,
                            rounds=len(mpc.round_bytes), offline_B=mpc.dealer.bytes,
                            online_B=sum(mpc.round_bytes),
                            kernel_ms=round(1000*(elapsed-mpc.dealer.seconds), 2),
                            dealer_ms=round(1000*mpc.dealer.seconds, 2)))
    outputs = venue.finish() ^ np.asarray([wallet_mask(seeds[i], root) for i in perm], dtype=U)
    if controls:
        refuse(venue.finish)
        refuse(venue.advance)
    assert (prices, outputs.tolist()) == oracle(grid, [orders[i] for i in perm], closes)
    size = len(tickets) * (4 + 64 + sum(map(len, tickets[0].boxes)))
    return dict(grid=grid, seats=len(tickets), prices=prices, ticket_B=size,
                issue_ms=round((t1-t0)*1000, 2), freeze_ms=round((t2-t1)*1000, 2),
                decrypt_ms=round((t3-t2)*1000, 2), calls=charges,
                output_shares_B=12*len(tickets), publication_B=4*len(tickets))


def controls():
    # The two calls in PositionCross.lean. Tick 12 is the public fallback.
    fixture = [(2,1,1,0), (4,0,1,0), (8,0,1,0), (9,1,0,0),
               (7,1,0,0), (3,0,0,0), (1,1,0,0), (3,0,0,1)]
    assert check(13, fixture, controls=True)["prices"] == [7, 4]
    tied = [(2, 1, False, 0), (2, 0, False, 0)]
    assert oracle(4, tied, 1) == ([2], [4, 5])
    check(4, tied, closes=1)
    # A frozen LP prefix on a flat price persists without trader flow.
    same_lp = [(2, 1, True, 0), (2, 0, True, 0)]
    assert oracle(4, same_lp, 2) == ([2, 2], [1, 0])
    check(4, same_lp, closes=2)
    # Includes tied ranks, all bids, all asks, tick zero and an empty first call.
    for pair in product(product((0, 2), (0, 1), (False, True), (0, 1)), repeat=2):
        check(3, pair, closes=3)
    print("Lean fixture, 256 two-ticket histories and negative controls passed")


def differential():
    rng = random.Random(451)
    for _ in range(75):
        grid = rng.choice((2, 3, 4, 8, 17, 254))
        n = rng.randrange(1, 60)
        epochs = rng.randrange(1, 6)
        rows = []
        for _ in range(n):
            p = rng.randrange(grid)
            lp = bool(rng.getrandbits(1))
            rows.append((p, p < grid//2 if lp else rng.getrandbits(1),
                         lp, 0 if lp else rng.randrange(epochs)))
        check(grid, rows, closes=epochs)
    print("75 multi-close histories match oracle")


def synthetic(n, g):
    rng = random.Random(73 + n + g)
    rows = []
    for i in range(n):
        price = rng.randrange(1, g)
        lp = i % 5 == 0
        bid = price <= g//2 if lp else rng.getrandbits(1)
        start = int(not lp and i % 2 == 1)
        rows.append((price, bid, lp, start))
    return rows


if __name__ == "__main__":
    controls()
    differential()
    for n, g in [(1000, 64), (10000, 256)]:
        print(json.dumps(check(g, synthetic(n, g))))
