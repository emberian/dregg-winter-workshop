"""Clear, single-market PositionCross reference. Run with python3 lazy_rank.py.

One AVL leaf per unclaimed order, including fully retired traders with zero
active mass. Each order owns a contiguous interval of unit ranks. Admission
supplies a unique frozen rank and escrow. Replace by cashing out and entering
a fresh rank. Callers schedule admissions and keep each wallet's keys.

A close, entry, lookup or cash-out visits O(log n) nodes for n unclaimed
orders (unit-cost arithmetic). A wallet with r orders needs r lookups.
A trader's distinct fills form a linked list, O(1) to return and O(f) to
enumerate. At most one partial fill per close, so tree and retained receipts
use O(n + number of partial fills) space. LP inventory and cumulative venue
spread suffice here. No LP per-flip history, fees, early payouts or netting.

This is an algorithm baseline. The venue sees the entire book. Branches,
memory addresses and timing expose keys, ranks, the cut and wallet activity.
No MPC, authentication, funding checks, proofs or durable settlement.
"""
import json
import random
from dataclasses import dataclass
from itertools import product
from time import perf_counter_ns
from typing import NamedTuple

ASK, LP, BID = range(3)


class Fill(NamedTuple):
    epoch: int
    price: int
    lots: int
    previous: "Fill | None"


class Wallet(NamedTuple):
    live_x: int             # lots still offered
    live_y: int             # lots still bid, each backed at its limit
    filled: int             # trader lots retired
    executed_y: int         # sum of lots * actual fill price
    cash_x: int             # total on exit, including remaining escrow
    cash_y: int
    last: Fill | None


@dataclass(slots=True, eq=False)
class Node:
    high: tuple             # max (limit, role, rank) including retired orders
    left: "Node | None" = None
    right: "Node | None" = None
    height: int = 1
    asks: int = 0
    bids: int = 0
    lp_x: int = 0
    lp_y: int = 0
    value_x: int = 0        # LP limit-weighted lots on each side
    value_y: int = 0
    sell: tuple | None = None   # earliest pending (epoch, price) per trader side
    buy: tuple | None = None
    side: int | None = None     # latest LP side
    filled: int = 0             # leaf only
    executed: int = 0
    last: Fill | None = None

    def mass(self):
        return self.asks + self.bids + self.lp_x + self.lp_y

    def pull(self):
        a, b = self.left, self.right
        self.high = b.high
        self.height = 1 + max(a.height, b.height)
        self.asks = a.asks + b.asks
        self.bids = a.bids + b.bids
        self.lp_x = a.lp_x + b.lp_x
        self.lp_y = a.lp_y + b.lp_y
        self.value_x = a.value_x + b.value_x
        self.value_y = a.value_y + b.value_y

    def retire(self, lots, event):
        self.filled += lots
        self.executed += lots * event[1]
        self.last = Fill(*event, lots, self.last)

    def apply(self, sell, buy, side):
        # A retired class has zero mass, so a later tag cannot overwrite its
        # original price. Push before any insertion or rotation changes scope.
        if sell is not None and self.asks:
            if self.left:
                self.sell = sell
            else:
                self.retire(self.asks, sell)
            self.asks = 0
        if buy is not None and self.bids:
            if self.left:
                self.buy = buy
            else:
                self.retire(self.bids, buy)
            self.bids = 0
        if side is not None and (self.lp_x or self.lp_y):
            q, v = self.lp_x + self.lp_y, self.value_x + self.value_y
            self.lp_x, self.lp_y = (0, q) if side else (q, 0)
            self.value_x, self.value_y = (0, v) if side else (v, 0)
            if self.left:
                self.side = side

    def wallet(self):
        p, role, _ = self.high
        x, y = self.asks + self.lp_x, self.bids + self.lp_y
        if role == BID:
            return Wallet(x, y, self.filled, self.executed, self.filled,
                          p * (y + self.filled) - self.executed, self.last)
        return Wallet(x, y, self.filled, self.executed, x, p*y + self.executed, self.last)


class Book:
    def __init__(self, max_tick=255):
        self.max_tick = max_tick
        self.root = None
        self.epoch = self.reserve = 0
        # Per-operation instrumentation counts distinct nodes including
        # sibling summary reads and allocations. It is enabled in timings.
        self.touched = set()

    def _open(self, t):
        a, b = t.left, t.right
        self.touched.update((t, a, b))
        if t.sell is not None or t.buy is not None or t.side is not None:
            a.apply(t.sell, t.buy, t.side)
            b.apply(t.sell, t.buy, t.side)
            t.sell = t.buy = t.side = None
        return a, b

    def _branch(self, a, b):
        t = Node(b.high, a, b)
        self.touched.update((t, a, b))
        t.pull()
        return t

    def _balance(self, a, b):
        if a.height > b.height + 1:
            l, m = self._open(a)
            if l.height >= m.height:
                return self._branch(l, self._branch(m, b))
            x, y = self._open(m)
            return self._branch(self._branch(l, x), self._branch(y, b))
        if b.height > a.height + 1:
            m, r = self._open(b)
            if r.height >= m.height:
                return self._branch(self._branch(a, m), r)
            x, y = self._open(m)
            return self._branch(self._branch(a, x), self._branch(y, r))
        return self._branch(a, b)

    def enter(self, limit, bid, lp, rank, lots):
        if not 0 <= limit <= self.max_tick or lots <= 0:
            raise ValueError("invalid limit or size")
        key = (limit, LP if lp else BID if bid else ASK, rank)
        row = Node(key)
        if lp:
            row.lp_x, row.lp_y = (0, lots) if bid else (lots, 0)
            row.value_x, row.value_y = row.lp_x * limit, row.lp_y * limit
        elif bid:
            row.bids = lots
        else:
            row.asks = lots
        self.touched = {row}
        self.root = self._insert(self.root, row) if self.root else row
        return key

    def _insert(self, t, row):
        if not t.left:
            if t.high == row.high:
                raise ValueError("duplicate key")
            return self._branch(row, t) if row.high < t.high else self._branch(t, row)
        a, b = self._open(t)
        if row.high <= a.high:
            return self._balance(self._insert(a, row), b)
        return self._balance(a, self._insert(b, row))

    def wallet(self, key, cash_out=False):
        self.touched = set()
        if not self.root:
            raise KeyError(key)
        self.root, receipt = self._find(self.root, key, cash_out)
        return receipt

    def _find(self, t, key, remove):
        if not t.left:
            self.touched.add(t)
            if key != t.high:
                raise KeyError(key)
            return None if remove else t, t.wallet()
        a, b = self._open(t)
        if key <= a.high:
            a, receipt = self._find(a, key, remove)
        else:
            b, receipt = self._find(b, key, remove)
        if not remove:
            return t, receipt
        return (self._balance(a, b) if a and b else a or b), receipt

    def close(self):
        self.touched = set()
        t = self.root
        self.epoch += 1
        if t:
            self.touched.add(t)
            k = t.bids + t.lp_y
            if k < t.mass():
                return self._cut(t, k)
        return self.max_tick       # all Y or empty, no movement

    def _cut(self, t, k):
        # Descend to the first X lot before retirement. On return apply
        # the price to the entire sibling interval. Zero-mass leaves skip.
        if t.left:
            a, b = self._open(t)
            left = a.mass()
            if k < left:
                p = self._cut(a, k)
                self.reserve += b.value_y - p*b.lp_y
                b.apply(None, (self.epoch, p), 0)
            else:
                p = self._cut(b, k-left)
                self.reserve += p*a.lp_x - a.value_x
                a.apply((self.epoch, p), None, 1)
            t.pull()
            return p
        p, role, _ = t.high
        if role == LP:
            # Any flip here earns zero spread since p equals the limit.
            t.lp_x, t.lp_y = t.mass()-k, k
            t.value_x, t.value_y = p*t.lp_x, p*t.lp_y
        else:
            q = k if role == ASK else t.bids-k
            if q:
                t.retire(q, (self.epoch, p))
                if role == ASK:
                    t.asks -= q
                else:
                    t.bids -= q
        return p


def check():
    """Sort independent unit tickets on every call. No tree summaries or tags."""
    rng = random.Random(81)

    def run(grid, history):
        book = Book(grid-1)
        tickets, fills = {}, {}
        prices = []
        reserve = rank = 0

        def audit(key, remove):
            row = tickets[key]
            limit, role, _ = key
            x, y = row.count(0), row.count(1)
            f = fills[key]
            paid = sum(q*p for _, p, q in f)
            base, quote = x, y*limit
            for _, p, q in f:
                if role == ASK:
                    quote += q*p
                else:
                    base += q
                    quote += q*(limit-p)
            got = book.wallet(key, remove)
            assert got[:-1] == (x, y, row.count(None), paid, base, quote)
            event = got.last
            for expected in reversed(f):
                assert event[:3] == expected
                event = event.previous
            assert event is None
            if remove:
                del tickets[key], fills[key]

        for epoch, (cancel, arrivals) in enumerate(history, 1):
            for key in rng.sample(list(tickets), min(cancel, len(tickets))):
                audit(key, True)
            for limit, bid, lp, qty in arrivals:
                rank += 1
                key = (limit, 1 if lp else 2*bid, rank)
                assert book.enter(limit, bid, lp, rank, qty) == key
                tickets[key] = [bid]*qty
                fills[key] = []
            order = sorted((key, i) for key, row in tickets.items()
                           for i, side in enumerate(row) if side is not None)
            k = sum(tickets[key][i] for key, i in order)
            p = order[k][0][0] if k < len(order) else grid-1
            changed = {}
            for j, (key, i) in enumerate(order):
                side = int(j < k)
                if tickets[key][i] != side:
                    if key[1] == LP:
                        reserve += abs(key[0]-p)
                        tickets[key][i] = side
                    else:
                        tickets[key][i] = None
                        changed[key] = changed.get(key, 0) + 1
            for key, q in changed.items():
                fills[key].append((epoch, p, q))
            assert book.close() == p and book.reserve == reserve
            prices.append(p)
            if tickets and epoch % 3 == 0:
                audit(rng.choice(list(tickets)), False)
        for key in rng.sample(list(tickets), len(tickets)):
            audit(key, True)
        assert book.root is None
        return prices

    fixture = [(2,1,1,1), (4,0,1,1), (8,0,1,1), (9,1,0,1),
               (7,1,0,1), (3,0,0,1), (1,1,0,1)]
    assert run(13, [(0, fixture), (0, [(3,0,0,1)])]) == [7, 4]
    # One seller's partial execution at 1, then terminal fill at 4.
    assert run(6, [(0, [(1,0,0,5), (5,1,0,2)]),
                   (0, [(4,1,0,3)]), (0, [])]) == [1, 4, 5]
    # Split LP inventory from 5 X to 3 X / 2 Y-backed lots, then reverse
    # one unit. The second call uses only the LP's carried bid mass.
    assert run(6, [(0, [(2,0,1,5), (5,1,0,2)]),
                   (0, [(1,0,0,1)]), (0, [])]) == [2, 2, 2]
    for pair in product(product((0, 2), (0, 1), (0, 1), (1, 3)), repeat=2):
        run(3, [(0, []), (0, pair), (0, []), (1, [])])
    for _ in range(50):
        grid = rng.choice((2, 3, 17, 256))
        run(grid, [(rng.randrange(6),
                    [(rng.randrange(grid), rng.randrange(2), rng.randrange(2),
                      rng.randint(1, 9)) for _ in range(rng.randrange(9))])
                   for _ in range(40)])

    # Sorted inserts and deletions force rotations. Close through a flat
    # book first, so many of the rotated subtrees have outstanding tags.
    def verify(t):
        if not t.left:
            assert t.height == 1
            return
        a, b = t.left, t.right
        assert abs(a.height-b.height) <= 1
        assert t.height == 1 + max(a.height, b.height)
        assert a.high < b.high == t.high
        verify(a)
        verify(b)

    book = Book()
    keys = [book.enter(0, i >= 512, False, i, 3) for i in range(1024)]
    verify(book.root)
    assert book.close() == 0 and book.root.mass() == 0
    for i, key in enumerate(keys):
        got = book.wallet(key, True)
        assert got.last == Fill(1, 0, 3, None) and got.cash_x == 3*(i >= 512)
        if i % 32 == 0:
            verify(book.root)
    try:
        book.wallet(keys[0], True)
    except KeyError:
        pass
    else:
        raise AssertionError("duplicate cash-out")


def benchmark(owners=10_000, calls=128, churn=100, seed=739):
    """Same owners replace one order each. Time tree operations only."""
    rng = random.Random(seed)
    book = Book()
    keys = [None]*owners
    stats = {}
    deposited_x = deposited_y = returned_x = returned_y = rank = 0
    retired = partial = still_live = 0

    def timed(label, operation, *args):
        start = perf_counter_ns()
        result = operation(*args)
        elapsed = perf_counter_ns() - start
        count = len(book.touched)
        s = stats.setdefault(label, dict(ops=0, ns=0, nodes=0, max_nodes=0))
        s['ops'] += 1
        s['ns'] += elapsed
        s['nodes'] += count
        s['max_nodes'] = max(s['max_nodes'], count)
        return result

    def enter(owner, label):
        nonlocal rank, deposited_x, deposited_y
        rank += 1
        lp = owner % 5 == 0
        p = rng.randrange(92, 109)
        side = int(p < 100) if lp else rng.randrange(2)
        qty = rng.choice((1, 2, 5, 10, 50, 250))
        deposited_x += qty*(1-side)
        deposited_y += qty*side*p
        keys[owner] = timed(label, book.enter, p, side, lp, rank, qty)

    def exit_order(owner, label):
        nonlocal returned_x, returned_y, retired, partial, still_live
        w = timed(label, book.wallet, keys[owner], True)
        returned_x += w.cash_x
        returned_y += w.cash_y
        if w.live_x + w.live_y == 0:
            retired += 1
        else:
            still_live += 1
            partial += bool(w.filled)

    for owner in range(owners):
        enter(owner, 'initial_entry')
    start_lots = book.root.mass()
    first_price = timed('first_close', book.close)
    after_first = book.root.mass()
    for epoch in range(1, calls):
        for owner in rng.sample(range(owners), churn):
            exit_order(owner, 'churn_exit')
            enter(owner, 'churn_entry')
        timed('later_close', book.close)
        # One lookup per later close. No full scan before final cash-out.
        timed('lookup', book.wallet, keys[(epoch*7919) % owners])
    for owner in rng.sample(range(owners), owners):
        exit_order(owner, 'final_exit')
    assert book.root is None and deposited_x == returned_x
    assert deposited_y == returned_y + book.reserve
    for st in stats.values():
        st['mean_nodes'] = round(st['nodes']/st['ops'], 2)
        st['total_ms'] = round(st['ns']/1e6, 3)
        st['mean_us'] = round(st.pop('ns')/st['ops']/1000, 3)
    return dict(owners=owners, calls=calls, replacements_per_later_call=churn,
                seed=seed, initial_lots=start_lots, first_price=first_price,
                first_trader_lots_retired=start_lots-after_first,
                fully_filled_exits=retired, live_exits=still_live,
                partial_exits=partial, deposited_x=deposited_x, deposited_y=deposited_y,
                reserve_y=book.reserve, stats=stats)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O to enable oracle and conservation checks")
    check()
    print(json.dumps(benchmark(), indent=2))
