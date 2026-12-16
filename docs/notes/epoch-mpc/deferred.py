"""FIFO cohorts, one terminal payout, no edits between admission and expiry.

The price path, capacity, roles, cohort sizes and ranks are public. Secret
quantities/limits, honest input encoding and passive dealer-based arithmetic
as in cross.py. All LP levels are funded at the start. A trader can enter
later. Neither can cancel early or use proceeds until terminal settlement.
"""
from time import perf_counter
import json

import numpy as np

from cross import MPC, U, share_word
from grouped import Book, clip_prefix, total, update_makers
from grouped_bench import Clear, encode


class Calls:
    def __init__(self, makers, grid, slots, max_lots):
        if (slots * max_lots >= 2**31 or
                max(1, makers.shape[1])*(grid-1)*max_lots >= 2**32):
            raise ValueError("unsafe aggregate or wallet width")
        self.left = slots - makers.shape[1]
        self.h = np.zeros((3, 3, grid), dtype=U)
        self.face = makers.sum(axis=2, dtype=U)
        self.h[:, 1] = self.face.sum(axis=1, dtype=U)
        self.sold = total(total(makers[:, :, 1]))
        self.ticks = np.arange(grid, dtype=U)
        self.held_y = total(makers[:, :, 1] @ self.ticks)
        self.spreads = []
        self.orders, self.prices, self.at_limit = [], [], []
        self.bounds = [0]
        self.closed = False

    def advance(self, orders, mpc):
        """Only two extra secret comparisons after opening the price."""
        if self.closed or orders.shape[1] > self.left:
            raise ValueError("expired or over capacity")
        self.left -= orders.shape[1]
        self.orders.append(orders)
        self.bounds.append(self.bounds[-1] + orders.shape[1])
        self.h[:, ::2] += orders.sum(axis=1, dtype=U)
        k = total(self.h[:, 2]) + self.sold
        counts = self.h.sum(axis=1, dtype=U)
        p = mpc.ladder(np.column_stack((counts, k)))["price"]
        r = k - total(counts[:, :p])
        # Prefix quantities on the Y side, first asks, then LPs, then bids.
        a, l, b = self.h[:, :, p].T.copy()
        cut = clip_prefix(mpc, r, np.column_stack((a, a+l)))
        used_a = cut[:, 0]
        self.lp_at_p = cut[:, 1] - used_a
        keep_b = r - cut[:, 1]
        self.at_limit.append((used_a, b - keep_b))
        self.prices.append(p)
        self.h[:, 0, :p] = 0
        self.h[:, 2, p+1:] = 0
        self.h[:, 0, p] = a - used_a
        self.h[:, 2, p] = keep_b
        self.sold, self.held_y = update_makers(self.h[:, 1], self.ticks, p, self.lp_at_p,
                                              self.sold, self.held_y, self.spreads)
        return p

    def segments(self):
        """One queue per (side, tick, time since last strict improvement).

        A better price empties the queue. Disregard rows born after the
        last at-limit call of the interval. All earlier eligible rows use
        FIFO priority in their own direction, including across calls.
        """
        for q in sorted(set(self.prices)):
            for side in (0, 1):
                start, end = 0, 0
                consumed = np.zeros(3, dtype=U)
                for t, price in enumerate([*self.prices, None]):
                    if price == q:
                        end = self.bounds[t+1]
                        consumed += self.at_limit[t][side]
                    elif price is None or (price < q if side else price > q):
                        if end > start:
                            yield side, q, slice(start, end), consumed, price
                        if price is not None:
                            start = end = self.bounds[t+1]
                            consumed = np.zeros(3, dtype=U)

    def finish(self, mpc):
        """Return secret X and Y totals per owner without publishing the cut."""
        if self.closed or not self.prices:
            raise ValueError("invalid terminal state")
        self.closed = True
        ticks = np.arange(self.h.shape[2], dtype=U)
        x = np.zeros((3, self.bounds[-1]), dtype=U)
        y = np.zeros_like(x)
        # Baseline payout if there had been only strictly better fills.
        # Scanning the public history backwards gives every cohort's first
        # better price. The branches do not depend on a private order.
        seen = np.zeros((2, len(ticks)), dtype=bool)
        at = np.zeros(seen.shape, dtype=U)
        for t in reversed(range(len(self.prices))):
            p = self.prices[t]
            seen[0, :p] = seen[1, p+1:] = True
            at[0, :p] = at[1, p+1:] = p
            ids = slice(self.bounds[t], self.bounds[t+1])
            a, b = self.orders[t][:, :, 0], self.orders[t][:, :, 1]
            x[:, ids] = a @ (~seen[0]).astype(U) + b @ seen[1].astype(U)
            y[:, ids] = a @ at[0] + b @ (ticks-at[1])

        # Pack every independent prefix calculation into one comparison
        # layer. Deltas are clipped by the same shared total per queue.
        rows = np.concatenate(self.orders, axis=1)
        queues = list(self.segments())
        offsets = []
        for side, q, ids, selected, _ in queues:
            prefix = np.cumsum(rows[:, ids, side, q], axis=1, dtype=U)
            offsets.append(prefix - selected[:, None])
        p = self.prices[-1]
        offsets.append(np.cumsum(self.face[:, :, p], axis=1, dtype=U) - self.lp_at_p[:, None])
        all_diffs = np.concatenate(offsets, axis=1)
        minimum = mpc.mul_bit(mpc.negative(all_diffs), all_diffs)

        def allocation(begin, length, cap):
            part = minimum[:, begin:begin+length]
            part[:, 1:] -= part[:, :-1]
            part[:, 0] += cap
            return part

        cursor = 0
        for side, q, ids, selected, strict in queues:
            length = ids.stop-ids.start
            fill = allocation(cursor, length, selected)
            cursor += length
            # At-limit lots replace an otherwise strict fill, or use
            # reserves that would otherwise have remained unspent.
            correction = fill if not side else np.uint32(0) - fill
            if strict is None:
                x[:, ids] -= correction
            y[:, ids] += correction * np.uint32((q - (strict or 0)) % 2**32)

        sold = self.face * (ticks < p)
        if self.face.shape[1]:
            sold[:, :, p] = allocation(cursor, self.face.shape[1], self.lp_at_p)
        makers = np.stack([total(self.face-sold), sold @ ticks], axis=-1)
        return np.stack([x, y], axis=-1), makers, cursor


def measure(n, lps, ticks, calls, scenario, seed=73):
    """The audit fixture can see all inputs and outputs. No wallet transport."""
    rng = np.random.default_rng(seed)
    cap = 100
    ref = Clear(ticks)
    initial = [(p, int(p < ticks//2), int(rng.integers(1, cap+1)))
               for p in rng.integers(1, ticks, lps).tolist()]
    if scenario == "ramp":
        initial = [(1, 1, 1)] * lps
    ref.enter(range(lps), initial, True)
    maker_shares = share_word(encode(ticks, initial))
    venue = Calls(maker_shares, ticks, n+lps, cap)
    eager = Book(n, lps, ticks, calls, cap, fifo=True)
    if lps:
        eager.enter(np.arange(lps), maker_shares, True)
    active = []
    offset = 0
    online = price = offline = rounds = 0
    seconds = 0
    eager_online = eager_offline = 0
    eager_seconds = 0
    for t in range(calls):
        end = n//2 + ((n-n//2)*(t+1))//calls
        if scenario == "ramp":
            # Equal amounts cross at increasing prices. LPs at 1 are inert.
            assert (end-offset) % 2 == 0 and calls+1 < ticks
            orders = [(t+2, j%2, 1) for j in range(end-offset)]
        else:
            orders = [(int(rng.integers(ticks)) if scenario == "mixed" else ticks//2,
                       int(rng.integers(2)), int(rng.integers(1, cap+1)))
                      for _ in range(end-offset)]
        # Oldest-first execution on both sides. Y selects low ask IDs
        # and retains low bid IDs, so reverse the reference bid keys.
        ids = [-(i+1) if bid else i+1 for i, (_, bid, _) in enumerate(orders, offset)]
        active.extend(ids)
        ref.enter(ids, orders, False)
        shares = share_word(encode(ticks, orders))
        control = MPC()
        start = perf_counter()
        if end > offset:
            eager.enter(np.arange(offset, end), shares)
        ep = eager.close(control)
        eager_seconds += perf_counter()-start
        eager_online += sum(control.round_bytes)
        eager_offline += control.dealer.bytes
        mpc = MPC()
        start = perf_counter()
        p = venue.advance(shares, mpc)
        seconds += perf_counter()-start
        assert p == ep == ref.clear()
        online += sum(mpc.round_bytes)
        price += sum(mpc.round_bytes[:7])
        offline += mpc.dealer.bytes
        rounds += len(mpc.round_bytes)
        offset = end
    mpc = MPC()
    start = perf_counter()
    traders, makers, scans = venue.finish(mpc)
    final_seconds = perf_counter()-start
    start = perf_counter()
    et = eager.exit(np.arange(n))
    if lps:
        em = eager.exit(np.arange(lps), True)
    eager_seconds += perf_counter()-start
    expected = ref.exit(active, False)
    assert np.array_equal(total_party(traders), expected)
    assert np.array_equal(total_party(et), expected)
    spreads = [int(total(w)) for w in venue.spreads]
    assert sum(spreads) == ref.reserve
    assert spreads == [int(total(w)) for w in eager.spreads]
    if lps:
        expected = ref.exit(range(lps), True)
        assert np.array_equal(total_party(makers), expected)
        assert np.array_equal(total_party(em), expected)
    return dict(traders=n, makers=lps, scenario=scenario, ticks=ticks, calls=calls,
                prices=len(set(venue.prices)), online_B=online, price_B=price,
                post_price_B=online-price, offline_B=offline, rounds=rounds,
                terminal_scans=scans+lps, terminal_B=sum(mpc.round_bytes),
                terminal_offline_B=mpc.dealer.bytes, terminal_rounds=len(mpc.round_bytes),
                close_ms=round(seconds*1000, 2), terminal_ms=round(final_seconds*1000, 2),
                eager_ms=round(eager_seconds*1000, 2), eager_online_B=eager_online,
                eager_offline_B=eager_offline)


def total_party(shares):
    return shares.sum(axis=0, dtype=U)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    for seed in range(40):
        measure(40, 5, 5, 12, "mixed", seed)
    print("40 multi-call histories checked against the sort oracle", flush=True)
    measure(256, 0, 64, 8, "ramp")
    for scenario in ("flat", "mixed", "ramp"):
        print(json.dumps(measure(8192, 1808, 256, 32,
                                 scenario)), flush=True)
