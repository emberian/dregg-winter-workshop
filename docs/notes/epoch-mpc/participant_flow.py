"""Clear PositionCross simulation. Synthetic operation counts, no timing or secrecy.
Run with --verify to sort all live orders as a separate oracle on every call.
"""
import argparse
import heapq
import json
import random
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import product

MAX_TICK = 255
QUOTE = -1
SHOCKS = (40, 88)


@dataclass
class Order:
    owner: int
    market: int
    limit: int
    lp: bool
    rank: int
    first: int
    lots: list  # [X-backed, Y-backed]. LP edges can straddle the cut.

    def key(self, side):
        return self.limit, 1 if self.lp else 2 * side, self.rank


class Index:
    """One heap per side with lazy cancellation and bounded stale storage."""

    def __init__(self, side):
        self.side = side
        self.heap = []
        self.live = {}

    def update(self, row, delta, counts):
        s = self.side
        k = row.key(s)
        if s:
            k = tuple(-v for v in k)
        counts['side_updates'] += 1
        if not row.lots[s]:
            self.live[k] = row
            heapq.heappush(self.heap, k)
            counts['heap_pushes'] += 1
        row.lots[s] += delta
        assert row.lots[s] >= 0
        if not row.lots[s]:
            del self.live[k]
            if len(self.heap) > 2 * len(self.live):
                counts['rebuilt_keys'] += len(self.live)
                self.heap = list(self.live)
                heapq.heapify(self.heap)

    def best(self, counts):
        counts['lookups'] += 1
        while self.heap and self.heap[0] not in self.live:
            heapq.heappop(self.heap)
            counts['heap_pops'] += 1
        return self.live[self.heap[0]] if self.heap else None


def oracle(rows, expand):
    # Independently sort the owner inventory by PositionCross priority. Each
    # row covers adjacent ticket ranks, with LP Y first within its row.
    tickets = []
    k = 0
    for row in rows:
        k += row.lots[1]
        for side, q in enumerate(row.lots):
            key = (row.limit, 1 if row.lp else 2 if side else 0, row.rank)
            if q:
                tickets.extend([(key, -side, 1 if expand else q)] * (q if expand else 1))
    p = MAX_TICK
    moves = Counter()
    for (limit, _, rank), neg_side, q in sorted(tickets):
        y = min(k, q)
        k -= y
        if y < q:
            p = min(p, limit)
        moved = q - y if neg_side else y
        if moved:
            moves[rank, -neg_side] += moved
    return p, moves


def cross(book, counts):
    """Swap inverted extremes until all Y keys precede all X keys."""
    asks, bids = book
    moves = {}
    p = MAX_TICK
    while True:
        a, b = asks.best(counts), bids.best(counts)
        if not a or not b or a.key(0) >= b.key(1):
            return min(p, a.limit if a else MAX_TICK), moves
        q = min(a.lots[0], b.lots[1])
        p = min(p, b.limit)  # A filled trader bid still contributes to this cut.
        counts['matched_lots'] += q
        counts['pair_steps'] += 1
        for s, row in enumerate((a, b)):
            book[s].update(row, -q, counts)
            key = (row.rank, s)
            moves[key] = (row, moves.get(key, (None, 0))[1] + q)
            if row.lp:
                book[1-s].update(row, q, counts)


def controls():
    """Empty, one-sided, extreme ticks, tied priorities and split LPs."""
    shapes = [(False, 1, 0), (False, 0, 1), (True, 1, 0), (True, 0, 1), (True, 2, 1)]
    cases = list(product((0, MAX_TICK), shapes))
    for n in range(5):
        for fixture in product(cases, repeat=n):
            rows, book, counts = [], (Index(0), Index(1)), Counter()
            for i, (limit, (lp, x, y)) in enumerate(fixture):
                row = Order(i, 0, limit, lp, i, 0, [0, 0])
                rows.append(row)
                for s, qty in enumerate((x, y)):
                    if qty:
                        book[s].update(row, qty, counts)
            expected = oracle(rows, expand=True)
            p, moves = cross(book, counts)
            assert (p, {k: q for k, (_, q) in moves.items()}) == expected


def simulate(seed, calls, initial, arrivals, instruments, verify, expand=False):
    rng = random.Random(seed)
    books = [(Index(0), Index(1)) for _ in range(instruments)]
    owners = {}
    pending = defaultdict(dict)
    deposits, paid = Counter(), Counter()
    filled, by_market = Counter(), Counter()
    history = []
    last_id = rank_id = reserve = 0

    def admit(owner, m, limit, lp, side, qty, first):
        nonlocal rank_id
        rank_id += 1
        # Fixed random trader rank with unique suffix. LP rank follows issue order.
        rank = rank_id if lp else ((rng.getrandbits(64) + 1) << 64) | rank_id
        row = Order(owner, m, limit, lp, rank, first, [0, 0])
        row.lots[side] = qty
        owners[owner][rank] = row
        pending[first][rank] = row
        deposits[QUOTE if side else m] += qty * (limit if side else 1)
        c['admitted_orders'] += 1
        c['admitted_lots'] += qty

    def trader(owner, m, side):
        offset = rng.randint(-4, 20)
        limit = 100 + (-offset if side else offset)
        qty = rng.choice((1, 1, 2, 5, 10, 20, 100, 250))
        delay = rng.choice((0, 0, 0, 1, 3))
        admit(owner, m, limit, False, side, qty, epoch + delay)

    def arrive(lp):
        nonlocal last_id
        last_id += 1
        owner = last_id
        owners[owner] = {}
        c['lp_arrivals' if lp else 'trader_arrivals'] += 1
        if lp:
            m = owner % instruments
            for limit in (97, 99, 101, 103):
                admit(owner, m, limit, True, int(limit < 100),
                      rng.choice((50, 200, 1000)), epoch)
        else:
            side = rng.randrange(2)
            for _ in range(rng.choice((1, 1, 2, 3))):
                m = 0 if rng.random() < .65 else rng.randrange(instruments)
                trader(owner, m, side)

    def payout(owner, asset, amount):
        if amount:
            assert amount > 0
            c['gross_credits'] += 1
            payouts[owner, asset] += amount
            paid[asset] += amount

    def retire(row):
        del owners[row.owner][row.rank]
        if not owners[row.owner]:
            del owners[row.owner]
            c['lp_exits' if row.lp else 'trader_exits'] += 1

    def cancel(row, replace=False):
        c['replacements' if replace else 'cancels'] += 1
        x, y = row.lots
        c['withdrawn_lots'] += x + y
        payout(row.owner, row.market, x)
        payout(row.owner, QUOTE, y * row.limit)
        if row.first >= epoch:
            del pending[row.first][row.rank]
        else:
            for s, qty in enumerate((x, y)):
                if qty:
                    books[row.market][s].update(row, -qty, c)
        if replace:
            trader(row.owner, row.market, int(bool(y)))
        retire(row)

    for epoch in range(calls):
        c, payouts = Counter(), Counter()
        shock = epoch in SHOCKS
        # Workload generator and independent audit may scan owners. The matching
        # engine receives explicit changes, keyed by owner and order.
        if epoch:
            for owner in rng.sample(list(owners), len(owners) // (4 if shock else 100)):
                rows = list(owners[owner].values())
                if rows[0].lp or rng.random() < .3:
                    for row in rows:
                        cancel(row)
                else:
                    cancel(rows[0], replace=rng.random() < .65)
        for _ in range(32 * instruments if not epoch else c['lp_exits']):
            arrive(True)
        for _ in range(initial if not epoch else arrivals * (20 if shock else 1)):
            arrive(False)

        for row in pending.pop(epoch, {}).values():
            s = int(bool(row.lots[1]))
            qty, row.lots[s] = row.lots[s], 0
            books[row.market][s].update(row, qty, c)
            c['activations'] += 1

        active, reference = Counter(), defaultdict(list)
        for rows in owners.values():
            for row in rows.values():
                if row.first <= epoch:
                    if verify:
                        reference[row.market].append(row)
                    active[row.owner] += sum(row.lots)
                    c['active_orders'] += 1
        c['active_owners'] = len(active)
        c['active_tickets'] = sum(active.values())
        c['top_1pct_tickets'] = sum(q for _, q in active.most_common((len(active)+99)//100))
        c['hottest_book_tickets'] = max(sum(r.lots[s] for s, idx in enumerate(book)
                                            for r in idx.live.values()) for book in books)

        for m, book in enumerate(books):
            if verify:
                expected = oracle(reference[m], expand)
            price, moves = cross(book, c)
            if verify:
                assert (price, {k: q for k, (_, q) in moves.items()}) == expected
            for (_, s), (row, q) in moves.items():
                assert price <= row.limit if s else price >= row.limit
                filled[row.owner] += q
                by_market[m] += q
                if row.lp:
                    reserve += q * abs(row.limit - price)
                    c['lp_flips'] += q
                else:
                    c['trader_filled_lots'] += q
                    c['filled_orders'] += 1
                    if s:
                        payout(row.owner, m, q)
                        payout(row.owner, QUOTE, q * (row.limit - price))
                    else:
                        payout(row.owner, QUOTE, q * price)
                    if sum(row.lots):
                        c['partial_fills'] += 1
                    else:
                        retire(row)

        c['payout_owners'] = len({owner for owner, _ in payouts})
        c['net_credits'] = len(payouts)
        c['retained_owners'] = len(owners)
        c['pending_orders'] = sum(map(len, pending.values()))
        c['heap_keys'] = sum(len(idx.heap) for book in books for idx in book)
        # Conservation includes scheduled orders, price improvement and LP spread.
        balance = paid.copy()
        balance[QUOTE] += reserve
        for rows in owners.values():
            for row in rows.values():
                x, y = row.lots
                c['retained_orders'] += 1
                c['retained_tickets'] += x + y
                balance[row.market] += x
                balance[QUOTE] += y * row.limit
        assert balance == deposits
        complete = c['filled_orders'] - c['partial_fills']
        assert c['retained_orders'] == c['active_orders'] + c['pending_orders'] - complete
        assert c['lp_flips'] + c['trader_filled_lots'] == 2 * c['matched_lots']
        history.append(c)

    totals = sum(history, Counter())
    assert last_id == totals['trader_exits'] + totals['lp_exits'] + len(owners)
    assert totals['admitted_lots'] == (
        totals['trader_filled_lots'] + totals['withdrawn_lots'] + c['retained_tickets'])
    return dict(distinct_owners=last_id, distinct_filled_owners=len(filled),
                filled_side_lots_by_market=dict(sorted(by_market.items())),
                spread_Y=reserve, totals=dict(totals), peak={k: max(h[k] for h in history)
                                                           for k in totals},
                calls=history)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify', action='store_true')
    parser.add_argument('--trace', action='store_true')
    for name, default in [('seed', 73), ('calls', 128), ('initial', 16000),
                          ('arrivals', 120), ('instruments', 8)]:
        parser.add_argument('--' + name, type=int, default=default)
    args = vars(parser.parse_args())
    trace = args.pop('trace')
    if min(args[k] for k in ('instruments', 'calls', 'initial')) <= 0 or args['arrivals'] < 0:
        parser.error('Require positive instruments, calls and initial owners, nonnegative arrivals')
    controls()
    simulate(7, 12, 50, 8, 2, True, expand=True)
    result = simulate(**args)
    if not trace:
        calls = result.pop('calls')
        result['sample'] = {i: calls[i] for i in (0, 39, 40, 41, len(calls)-1) if i < len(calls)}
    print(json.dumps(dict(config=args, **result), indent=2))
