"""Private histogram via a batched Beaver matrix product. Synthetic tickets only.

Run from this directory. The local process sees every key, mask and share.
See ingress.md for costs, passive assumptions and limits.
"""
import argparse
import json
from hashlib import sha256, shake_256
from math import isqrt
from random import Random
from secrets import token_bytes
from struct import pack
from time import perf_counter

import numpy as np

import positions as pos
from cross import MPC, U


def shape(grid):
    # Flatten [asks, bids], pad only at the upper end. Even factor length
    # lets us reuse the original two-seed row codec unchanged.
    r = isqrt(2 * grid)
    c = (2 * grid + r - 1) // r
    return r, c + ((r + c) % 2)


def factor_context(ctx):
    return sha256(b"PositionCross/factored/v1" + ctx).digest()


def factor_ticket(ctx, grid, rank, key, recipients, price, bid):
    if not 0 <= price < grid or bid not in (0, 1):
        raise ValueError("invalid client input")
    r, c = shape(grid)
    i, j = divmod(int(bid) * grid + price, c)
    correction = np.zeros(r + c, dtype=U)
    correction[i] = correction[r + j] = 1
    seeds = token_bytes(32), token_bytes(32), token_bytes(32)
    for seed in seeds[:2]:
        correction -= pos.expand(seed, (r + c) // 2)
    header = ctx + pack("<I", rank)
    payloads = seeds[:2] + (seeds[2] + correction.tobytes(),)
    boxes = tuple(pos.HPKE.encrypt(data, pk, header + bytes([party]))
                  for party, (data, pk) in enumerate(zip(payloads, recipients, strict=True)))
    return pos.Ticket(rank, boxes, key.sign(header + b"".join(boxes)))


def matrix(seed, n, d):
    raw = shake_256(b"PositionCross/matrix/v1" + seed).digest(4 * n * d)
    return np.frombuffer(raw, dtype=U).reshape(n, d)


def product(x, y):
    # Dot products on contiguous columns. Arithmetic stays in Z/2^32.
    return x.T.copy() @ y.T.copy().T


def prepare(n, r, c):
    """Private offline dealer. Returns one private message per role."""
    seeds = [token_bytes(32) for _ in range(3)]
    masks = np.zeros((n, r + c), dtype=U)
    for seed in seeds:
        masks += matrix(seed, n, r + c)
    correction = product(masks[:, :r], masks[:, r:])
    out = []
    for seed in seeds[:2]:
        pad = token_bytes(32)
        out.append(seed + pad)
        correction -= matrix(pad, r, c)
    out.append(seeds[2] + correction.tobytes())
    return out


def aggregate(shares, r, c, messages, mpc):
    """Online stage. Each role gets only its own shares and dealer message."""
    n = shares.shape[1]
    masks = [matrix(msg[:32], n, r + c) for msg in messages]
    _, delta = mpc.open(arithmetic=shares - masks)
    d, e = delta[:, :r], delta[:, r:]
    out = np.empty((3, r, c), dtype=U)
    for party, (mask, msg) in enumerate(zip(masks, messages, strict=True)):
        xy = out[party]
        if party == 2:
            xy[:] = np.frombuffer(msg[32:], dtype=U).reshape(r, c)
        else:
            xy[:] = matrix(msg[32:], r, c)
        # A'B + D'B + A'E + D'E. Use X = A + D in the final product.
        left = shares[party, :, :r]
        xy += product(d, mask[:, r:]) + product(left, e)
    return out.reshape(3, -1)


def measure(n, grid, batch, factored, sample=None):
    if not 0 < n < 2**31 or not 0 < batch or not 2 <= grid < 2**31:
        raise ValueError("invalid ticket count, batch size or grid")
    if sample is not None and len(sample) != n:
        raise ValueError("sample count mismatch")
    rng = Random(73 + n + grid)
    r, c = shape(grid)
    width = (r + c) // 2 if factored else grid
    totals = np.zeros((3, 2 * grid), dtype=U)
    oracle = np.zeros(2 * grid, dtype=U)
    setup_s = issue_s = freeze_s = intake_s = dealer_s = online_s = 0.
    client_B = dealer_B = online_B = 0
    for start in range(0, n, batch):
        m = min(n - start, batch)
        if sample is None:
            orders = [(rng.randrange(grid), rng.getrandbits(1)) for _ in range(m)]
        else:
            orders = sample[start:start+m]
        for price, bid in orders:
            oracle[bid * grid + price] += 1
        t = perf_counter()
        ctx, seats, keys, sk, recipients = pos.setup(grid, [(False, 0)] * m, closes=1)
        if factored:
            ctx = factor_context(ctx)
        setup_s += perf_counter() - t
        if factored:
            t = perf_counter()
            messages = prepare(m, r, c)
            dealer_s += perf_counter() - t
            dealer_B += sum(map(len, messages))
        t = perf_counter()
        if factored:
            tickets = [factor_ticket(ctx, grid, i, keys[i], recipients, p, b)
                       for i, (p, b) in enumerate(orders)]
        else:
            tickets = [pos.submit(ctx, grid, i, keys[i], recipients, p, b)[0]
                       for i, (p, b) in enumerate(orders)]
        issue_s += perf_counter() - t
        client_B += sum(4 + len(t.signature) + sum(map(len, t.boxes)) for t in tickets)
        t = perf_counter()
        root, ordered = pos.freeze(ctx, width, seats, tickets)
        freeze_s += perf_counter() - t
        t = perf_counter()
        if factored:
            shares = np.stack([pos.intake(ctx, width, ordered, i, key, root)[:, :-1]
                               for i, key in enumerate(sk)])
        else:
            for i, key in enumerate(sk):
                rows = pos.intake(ctx, grid, ordered, i, key, root)
                t_sum = perf_counter()
                totals[i] += pos.sum32(rows[:, :-1], 0)
                online_s += perf_counter() - t_sum
                del rows
        intake_s += perf_counter() - t
        if factored:
            t = perf_counter()
            mpc = MPC()
            totals += aggregate(shares, r, c, messages, mpc)[:, :2*grid]
            online_s += perf_counter() - t
            online_B += sum(mpc.round_bytes)
    if not factored:
        # The dense role can discard its decrypted rows immediately after summing.
        intake_s -= online_s
    asks, bids = np.split(totals, 2, axis=1)
    price = MPC().ladder(np.column_stack([asks + bids, pos.sum32(bids, 1)]))["price"]
    # Test-only oracle. The protocol never opens the histogram.
    np.testing.assert_array_equal(pos.sum32(totals, 0), oracle)
    a, b = np.split(oracle, 2)
    expected = min(grid - 1, int(np.searchsorted(np.cumsum(a+b), b.sum(), side="right")))
    assert price == expected
    times = dict(setup=setup_s, issue=issue_s, freeze=freeze_s, intake=intake_s,
                 dealer=dealer_s, accumulate=online_s,
                 total=issue_s + freeze_s + intake_s + dealer_s + online_s)
    return dict(n=n, grid=grid, batch=batch, method="factor" if factored else "dense",
                price=price, client_B=client_B, dealer_B=dealer_B, open_B=online_B,
                total_B=client_B+dealer_B+online_B,
                ms={k: round(v * 1000, 2) for k, v in times.items()})


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--tickets", type=int, default=512)
    cli.add_argument("--batch", type=int, default=512)
    cli.add_argument("--grids", type=int, nargs="+", default=[64, 128, 256, 1024, 4096])
    cli.add_argument("--factor-only", action="store_true")
    args = cli.parse_args()
    for g in args.grids:
        for use_factors in ([True] if args.factor_only else [False, True]):
            print(json.dumps(measure(args.tickets, g, args.batch, use_factors)), flush=True)
