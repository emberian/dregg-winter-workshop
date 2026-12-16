"""Standing orders with partial fills and lazy wallet settlement.

One market, public ticks, owner slots, tie ranks, edit times and clearing
prices. Secret limits, sides and quantities, passive three-party model
from cross.py. A slot holds one contiguous block of equally ranked lots.
Inputs have already been admitted. Owner openings are simulated separately.
"""
import numpy as np

from cross import MPC, U


def total(a):
    return a.sum(axis=-1, dtype=U)


def clip_prefix(mpc, target, cumulative):
    """Secret min(target, cumulative), in one parallel comparison layer."""
    diff = cumulative - target[:, None]
    return target[:, None] + mpc.mul_bit(mpc.negative(diff), diff)


class Prices:
    """Public doubling table. Skip blocks with no strictly better price."""

    def __init__(self, ticks, horizon):
        self.n = 0
        self.ticks = np.arange(ticks, dtype=U)
        self.limit = horizon
        self.high = np.zeros((horizon.bit_length(), horizon + 1), dtype=U)
        self.low = self.high.copy()

    def add(self, p):
        self.high[0, self.n] = self.low[0, self.n] = p
        self.n += 1
        for j in range(1, self.n.bit_length()):
            start = self.n - (1 << j)
            mid = start + (1 << (j-1))
            for table, join in ((self.high, max), (self.low, min)):
                table[j, start] = join(table[j-1, start], table[j-1, mid])

    def first(self, births, ask):
        # The indices depend only on public prices and activation times.
        table = self.high if ask else self.low
        pos = np.broadcast_to(births[:, None], (len(births), len(self.ticks))).copy()
        for j in reversed(range(self.n.bit_length())):
            extreme = table[j, pos]
            skip = extreme <= self.ticks if ask else extreme >= self.ticks
            pos += ((pos + (1 << j) <= self.n) & skip) << j
        return pos < self.n, self.high[0, pos]


class Book:
    """Dense secret rows and a maintained aggregate book.

    Shares have leading party axis. A slot's owner, type and rank are public.
    A trader can exit and another funded generation can take that slot. The
    initial LP cut must be coherent; no new LP funding after trading starts.
    """

    def __init__(self, traders, makers, ticks, horizon, cap, fifo=False):
        if min(traders, ticks - 1, horizon, cap) < 1 or makers < 0:
            raise ValueError("empty dimensions")
        if ((traders + makers)*cap >= 2**31 or
                max(1, makers)*cap*(ticks-1) >= 2**32):
            raise ValueError("unsafe aggregate or wallet arithmetic")
        self.history = Prices(ticks, horizon)
        # In FIFO mode earlier arrivals occupy lower slots and win ties
        # on both sides. The Y prefix must then retain the *later* bids.
        self.fifo = fifo
        self.born = np.full(traders, -1)
        self.live_lp = np.zeros(makers, dtype=bool)
        self.residual = np.zeros((3, 2, ticks, traders), dtype=U)
        self.face = np.zeros((3, ticks, makers), dtype=U)
        self.h = np.zeros((3, 3, ticks), dtype=U)  # trader asks, LP, trader bids
        self.ask_value = np.zeros((3, traders), dtype=U)
        self.bid_qty = np.zeros_like(self.ask_value)
        self.sold = np.zeros(3, dtype=U)
        self.held_y = np.zeros(3, dtype=U)
        self.spreads = []
        self.last = np.full((2, ticks), -1)
        self.at_cut = np.zeros((3, makers), dtype=U)
        self.price = None

    def check_slots(self, slots, maker, exiting):
        active = self.live_lp if maker else self.born >= 0
        if (not len(slots) or len(set(slots)) != len(slots)
                or min(slots) < 0 or max(slots) >= len(active)
                or not np.all(active[slots] == exiting)):
            raise ValueError("bad, duplicate or stale slot")

    def enter(self, slots, rows, maker=False):
        """Externally validated [party, order, side, tick] quantity shares."""
        self.check_slots(slots, maker, False)
        if rows.dtype != U or rows.shape != (3, len(slots), 2, self.h.shape[-1]):
            raise ValueError("shape")
        if maker:
            if self.history.n:
                raise ValueError("LP entry needs fresh compatible cut")
            face = rows.sum(axis=2, dtype=U)
            self.face[:, :, slots] = face.transpose(0, 2, 1)
            self.h[:, 1] += face.sum(axis=1, dtype=U)
            self.sold += total(total(rows[:, :, 1]))
            self.held_y += total(rows[:, :, 1] @ self.history.ticks)
            self.live_lp[slots] = True
        else:
            self.residual[:, :, :, slots] = rows.transpose(0, 2, 3, 1)
            self.h[:, ::2] += rows.sum(axis=1, dtype=U)
            self.ask_value[:, slots] = rows[:, :, 0] @ self.history.ticks
            self.bid_qty[:, slots] = total(rows[:, :, 1])
            self.born[slots] = self.history.n

    def close(self, mpc: MPC):
        t = self.history.n
        if t == self.history.limit:
            raise ValueError("mandate expired")
        counts = self.h.sum(axis=1, dtype=U)
        k = total(self.h[:, 2]) + self.sold
        p = mpc.ladder(np.column_stack((counts, k)))["price"]
        self.price = p
        cut = k - total(counts[:, :p])

        # Any older generation strictly crossed at this tick has retired.
        # Keep its previous residual untouched for its owner's final payout.
        live = self.born[None, :] > self.last[:, p, None]
        a, b = (self.residual[:, :, p] * live).transpose(1, 0, 2)
        qty = np.concatenate((a, self.face[:, p], b[:, ::-1] if self.fifo else b), axis=1)
        cumulative = np.cumsum(qty, axis=1, dtype=U)
        selected = clip_prefix(mpc, cut, cumulative)
        selected[:, 1:] -= selected[:, :-1]
        n, m = len(self.born), len(self.live_lp)
        qa, qm, qb = np.split(selected, (n, n+m), axis=1)
        if self.fifo:
            qb = qb[:, ::-1]
        self.residual[:, 0, p] -= qa
        self.residual[:, 1, p] -= b - qb
        self.h[:, 0, p] -= total(qa)
        self.h[:, 2, p] = total(qb)
        self.at_cut = qm
        self.sold, self.held_y = update_makers(self.h[:, 1], self.history.ticks, p,
                                              total(qm), self.sold, self.held_y,
                                              self.spreads)

        # All strictly better trader orders fill at p, not at their limits.
        # No need to touch those individual rows here.
        self.h[:, 0, :p] = 0
        self.h[:, 2, p+1:] = 0
        self.last[0, :p] = t
        self.last[1, p+1:] = t
        self.history.add(p)
        return p

    def exit(self, slots, maker=False):
        """Return shares of final X and Y. Caller must bind to this generation."""
        self.check_slots(slots, maker, True)
        ticks = self.history.ticks
        if maker:
            if self.price is None:
                raise ValueError("no LP cut yet")
            face = self.face[:, :, slots].transpose(0, 2, 1)
            y_side = face * (ticks < self.price)
            y_side[:, :, self.price] = self.at_cut[:, slots]
            self.sold -= total(total(y_side))
            self.held_y -= total(y_side @ ticks)
            self.h[:, 1] -= face.sum(axis=1, dtype=U)
            self.face[:, :, slots] = 0
            self.live_lp[slots] = False
            return np.stack([total(face-y_side), y_side @ ticks], axis=-1)

        # A trader may fill many times at its own price. Any remaining
        # amount fills exactly once at the first strictly better price.
        birth, ix = np.unique(self.born[slots], return_inverse=True)
        a, b = self.residual[:, :, :, slots].transpose(1, 0, 3, 2)
        af, ap = self.history.first(birth, True)
        bf, bp = self.history.first(birth, False)
        open_a, open_b = a * ~af[ix], b * ~bf[ix]
        x = total(open_a) + self.bid_qty[:, slots] - total(open_b)
        # Missing crossing uses zero, so unspent bid escrow is returned.
        y = self.ask_value[:, slots] - total(a * (ticks-ap[ix])) + total(b * (ticks-bp[ix]))
        self.h[:, 0] -= open_a.sum(axis=1, dtype=U)
        self.h[:, 2] -= open_b.sum(axis=1, dtype=U)
        self.residual[:, :, :, slots] = 0
        self.born[slots] = -1
        return np.stack([x, y], axis=-1)


def update_makers(mass, ticks, price, selected, old_qty, old_y, spreads):
    """Account for the vault spread in a separate shared word per close.

    Cash arrives at the uniform trader price. LP edges move at their limits.
    Preserve a per-close result since a lifetime sum may exceed a ring word.
    """
    sold = total(mass[:, :price]) + selected
    y = (mass[:, :price] @ ticks[:price]) + selected * np.uint32(price)
    spreads.append((sold-old_qty)*np.uint32(price) - (y-old_y))
    return sold, y
