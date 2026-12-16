#!/usr/bin/env python3
"""Exact incremental clearing for finite menus of atomic bundles.

A slot can idle (action 0) or select one numbered action. An action adds
an integer cost and signed quantities on named ports. None declares a
balance port (sum = 0). A natural number declares a consumable capacity
(nonnegative terms, sum <= capacity). The objective is lexicographic
(total cost, action of slot 0, ..., action of slot n-1). Slots have fixed
priority and possible ports, including while empty. Changing the incidence
envelope or capacities requires recompilation.

Clear algorithm only. The host sees terms, incidence, reachable states,
winning witnesses and edit locations. Sparse joins, timing and traceback
would leak in a direct distributed translation. No private admission,
settlement, payment or proof. Run with --check to skip benchmarks.
"""
import argparse
from collections import Counter, defaultdict
from itertools import product
from random import Random
from time import perf_counter


def offer(cost, **legs):
    return cost, legs


def workshop():
    # These are scoped commodity deliveries. Sharing the permit couples
    # two otherwise independent routes. Seller 0 has a second technology.
    ports = dict(raw=None, refined=None, direct=None, permit=1)
    scopes = ["raw permit", "raw refined", "refined", "direct permit", "direct"]
    menus = [
        [offer(3, raw=1, permit=1), offer(10, raw=1)],
        [offer(2, raw=-1, refined=1)],
        [offer(-11, refined=-1)],
        [offer(1, direct=1, permit=1)],
        [offer(-6, direct=-1)],
    ]
    plan = Plan(ports, scopes, menus)
    assert plan.result() == (-6, (1, 1, 1, 0, 0))
    plan.edit(1, [])                         # processor withdraws
    assert plan.result() == (-5, (0, 0, 0, 1, 1))
    plan.edit(1, menus[1])                   # readmit into the same slot
    plan.edit(0, [menus[0][0], offer(7, raw=1)])
    assert plan.result() == (-7, (2, 1, 1, 1, 1))  # both routes, one permit
    print("Surplus 6 -> 5 -> 7. Final actions", plan.result()[1])


def components(scopes):
    """Group even interleaved independent components. Preserve slot order
    inside each. Independent optima minimize the global tie in any shuffle.
    """
    parent = list(range(len(scopes)))

    def root(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    first = {}
    for i, scope in enumerate(scopes):
        for p in scope:
            parent[root(i)] = root(first.setdefault(p, i))
    groups = defaultdict(list)
    for i in range(len(scopes)):
        groups[root(i)].append(i)
    return list(groups.values())


def pick(best, state, cost, tie, witness):
    old = best.get(state)
    if old is None or (cost, tie) < old[:2]:
        best[state] = cost, tie, witness


class Node:
    """Retain only port totals that the outside can still observe."""

    def __init__(self, counts, total, ports, children=None):
        self.children = children
        self.height = 0
        self.live = {p: n for p, n in counts.items() if n < total[p]}
        self.keys = tuple(self.live)
        dead = counts.keys() - self.live.keys()
        self.closed = tuple(p for p in dead if ports[p] is None)
        self.pairs = 0
        if children:
            left, right = children
            self.height = 1 + max(left.height, right.height)
            # Project both messages to common coordinates. -1 addresses
            # a trailing zero when a port is absent on one side.
            a = {p: i for i, p in enumerate(left.keys)}
            b = {p: i for i, p in enumerate(right.keys)}
            self.match = tuple((a[p], b[p]) for p in self.closed)
            self.caps = tuple((a.get(p, -1), b.get(p, -1), ports[p])
                              for p in counts if ports[p] is not None)
            self.keep = tuple((a.get(p, -1), b.get(p, -1)) for p in self.keys)

    def admit(self, menu, scope, ports):
        best = {}
        for action, (cost, legs) in enumerate([offer(0), *menu]):
            if type(cost) is not int or not legs.keys() <= scope:
                raise ValueError("invalid cost or port outside slot")
            if any(type(q) is not int or (ports[p] is not None and q < 0)
                   for p, q in legs.items()):
                raise ValueError("invalid quantity")
            if any(ports[p] is not None and q > ports[p] for p, q in legs.items()):
                continue
            if any(legs.get(p, 0) for p in self.closed):
                continue
            pick(best, tuple(legs.get(p, 0) for p in self.keys), cost, action, action)
        return best

    def merge(self):
        left, right = self.children
        # Equijoin on opposite totals of every retiring balance. A retiring
        # capacity only needs its final inequality. Negative use was rejected
        # at admission, so partial overuse can never be repaired.
        index = defaultdict(list)
        for y, row in right.table.items():
            index[tuple(-y[j] for _, j in self.match)].append((y + (0,), row))
        best = {}
        self.pairs = 0
        for x, (cx, rx, wx) in left.table.items():
            matches = index.get(tuple(x[i] for i, _ in self.match), ())
            self.pairs += len(matches)
            x = x + (0,)
            for y, (cy, ry, wy) in matches:
                if any(x[i] + y[j] > c for i, j, c in self.caps):
                    continue
                state = tuple(x[i] + y[j] for i, j in self.keep)
                pick(best, state, cx + cy, (rx, ry), (wx, wy))
        # Ranking the retained child-rank pairs preserves the exact order
        # of concatenated action strings without copying those strings.
        ordered = sorted(best.items(), key=lambda item: item[1][1])
        self.table = {s: (cost, rank, w)
                      for rank, (s, (cost, _, w)) in enumerate(ordered)}


def paired(n):
    """A power-of-two prefix keeps adjacent trades together even for odd n."""
    return 1 << ((n - 1).bit_length() - 1)


class Plan:
    """Compile a forest of balanced reductions and cache the messages.

    For bounded menu/port counts, word costs and at most R reachable rows
    per separator, a merge visits <= R² pairs and sorts <= R winners.
    Point changes rebuild one leaf and O(log n) ancestors, hence O(log n)
    work at fixed R. The row bound can grow exponentially with the number
    of live ports, and each live total can itself have a growing range.
    """

    def __init__(self, ports, scopes, menus, *, group=True, split=paired):
        self.ports = dict(ports)
        self.scopes = [frozenset(s.split()) for s in scopes]
        if not scopes or any(not s <= ports.keys() for s in self.scopes):
            raise ValueError("empty book or unknown port")
        if any(c is not None and (type(c) is not int or c < 0) for c in ports.values()):
            raise ValueError("invalid capacity")
        total = Counter(p for s in self.scopes for p in s)
        self.leaves = [Node(Counter(s), total, ports) for s in self.scopes]
        self.up, self.joins = {}, []

        def reduce(nodes, lo=0, hi=None):
            hi = len(nodes) if hi is None else hi
            if hi - lo == 1:
                return nodes[lo]
            mid = lo + split(hi - lo)
            a, b = reduce(nodes, lo, mid), reduce(nodes, mid, hi)
            counts = Counter(a.live) + Counter(b.live)
            node = Node(counts, total, ports, (a, b))
            self.up[a], self.up[b] = (node, 0), (node, 1)
            self.joins.append(node)
            return node

        groups = components(self.scopes) if group else [range(len(scopes))]
        self.order = [i for g in groups for i in g]
        self.root = reduce([reduce([self.leaves[i] for i in g]) for g in groups])
        self.rebuild(menus)

    def stage(self, changes):
        for i, menu in changes:
            if type(i) is not int or not 0 <= i < len(self.leaves):
                raise IndexError(i)
            leaf = self.leaves[i]
            yield leaf, leaf.admit(menu, self.scopes[i], self.ports)

    def rebuild(self, menus):
        if len(menus) != len(self.leaves):
            raise ValueError("expected one menu per slot")
        for leaf, table in list(self.stage(enumerate(menus))):
            leaf.table = table
        for node in self.joins:
            node.merge()

    def path(self, i):
        if type(i) is not int or not 0 <= i < len(self.leaves):
            raise IndexError(i)
        node = self.leaves[i]
        while node in self.up:
            node, side = self.up[node]
            yield node, side

    def edit(self, i, menu):
        return self.edit_many({i: menu})

    def edit_many(self, changes):
        """Check all inputs first. Merge the union of dirty paths once,
        bottom up. At most min(k, 2**d) dirty nodes at depth d for k edits.
        """
        dirty = set()
        levels = [[] for _ in range(self.root.height + 1)]
        for node, table in list(self.stage(changes.items())):
            node.table = table
            while node in self.up:
                node, _ = self.up[node]
                if node in dirty:
                    break
                dirty.add(node)
                levels[node.height].append(node)
        pairs = 0
        for level in levels:
            for node in level:
                node.merge()
                pairs += node.pairs
        return pairs

    def action(self, i):
        w = self.root.table[()][2]
        for _, side in reversed(list(self.path(i))):
            w = w[side]
        return w

    def result(self):
        cost, _, tree = self.root.table[()]
        order = iter(self.order)
        actions = [0] * len(self.leaves)

        def unpack(w):
            if isinstance(w, tuple):
                unpack(w[0])
                unpack(w[1])
            else:
                actions[next(order)] = w

        unpack(tree)
        return cost, tuple(actions)


def exhaustive(ports, menus):
    """Direct full assignments, with no graph, pruning or partial scores."""
    best = None
    for actions in product(*(range(len(menu) + 1) for menu in menus)):
        sums = dict.fromkeys(ports, 0)
        cost = 0
        for menu, a in zip(menus, actions):
            if a:
                price, legs = menu[a - 1]
                cost += price
                for p, q in legs.items():
                    sums[p] += q
        if all(sums[p] == 0 if c is None else sums[p] <= c for p, c in ports.items()):
            if best is None or (cost, actions) < best:
                best = cost, actions
    return best


def check():
    workshop()
    rng = Random(91)
    cases = 0
    for n in range(1, 9):
        for _ in range(12):
            ports = dict(x=None, y=None, z=None, power=rng.randrange(4), bay=1)
            scopes = [" ".join(p for p in ports if rng.randrange(3) == 0) for _ in range(n)]

            def menu(i):
                return [offer(rng.randrange(-2, 2), **{
                    p: rng.randrange(-2 if ports[p] is None else 0, 3)
                    for p in scopes[i].split()}) for _ in range(rng.randrange(1, 4))]

            menus = [menu(i) for i in range(n)]
            plans = [Plan(ports, scopes, menus),
                     Plan(ports, scopes, menus, group=False, split=lambda k: 1),
                     Plan(ports, scopes, menus, group=False, split=lambda k: k - 1)]
            i = rng.randrange(n)
            for replacement in (menus[i], [], menu(i)):
                menus[i] = replacement
                expected = exhaustive(ports, menus)
                for plan in plans:
                    plan.edit(i, replacement)
                    assert plan.result() == expected
                    assert tuple(map(plan.action, range(n))) == expected[1]
                cases += 1
    tie = Plan(dict(p=1), ["p"] * 3, [[offer(-1, p=1)]] * 3)
    assert tie.result() == (-1, (0, 0, 1))
    for bad in [offer(0, p=-1), offer(0, q=1), offer(0, p=1.5), offer(True)]:
        try:
            tie.edit_many({2: [], 1: [bad]})
        except ValueError:
            tie.edit(0, [offer(-1, p=1)])
            assert tie.result() == (-1, (0, 0, 1))
        else:
            raise AssertionError("invalid admission accepted")
    print(cases, "exhaustive books across three plans, including edits and withdrawals")


def benchmark(n, cap, split=paired):
    # Pairs trade local assets. Each seller chooses standard delivery or
    # discounted delivery consuming one of the common permits.
    # Cold includes compilation. Full reuses it. Both exclude traceback.
    # edit_mean counts joined candidate pairs, before capacity filtering.
    # edit_us averages 500 withdrawals and 500 re-admissions. read_us
    # queries one action after the edits. all_ms walks all n actions.
    ports = dict(permit=cap)
    scopes, menus = [], []
    for j in range(n // 2):
        p = f"item{j}"
        ports[p] = None
        scopes.extend([p + " permit", p])
        menus.extend([[offer(10, **{p: 1}), offer(j % 9, permit=1, **{p: 1})],
                      [offer(-12, **{p: -1})]])
    start = perf_counter()
    plan = Plan(ports, scopes, menus, split=split)
    cold = perf_counter() - start
    rng = Random(42)
    slots = [rng.randrange(n // 2) * 2 for _ in range(500)]
    edits = [(i, new) for i in slots for new in ([], menus[i])]
    start = perf_counter()
    pairs = sum(plan.edit(i, menu) for i, menu in edits)
    hot = perf_counter() - start
    start = perf_counter()
    answers = [plan.action(i) for i, _ in edits]
    query = perf_counter() - start
    start = perf_counter()
    result = plan.result()
    dispatch = perf_counter() - start
    assert answers == [result[1][i] for i, _ in edits]
    start = perf_counter()
    plan.rebuild(menus)
    full = perf_counter() - start
    assert plan.result() == result
    assert result[0] == -n - sum(sorted((10 - j % 9 for j in range(n // 2)), reverse=True)[:cap])
    print(f"{split.__name__:7} {n:6} {cap:4} {max(len(v.table) for v in plan.joins):4}"
          f" {sum(v.pairs for v in plan.joins):10} {pairs/len(edits):9.1f}"
          f" {cold*1e3:9.2f} {full*1e3:9.2f} {hot*1e6/len(edits):9.2f}"
          f" {query*1e6/len(edits):8.2f} {dispatch*1e3:8.2f}")
    if n == 10000 and cap == 3 and split == paired:
        for k in (10, 100, 1000):
            withdrawn = {i: [] for i in rng.sample(range(0, n, 2), k)}
            start = perf_counter()
            pairs = plan.edit_many(withdrawn)
            elapsed = perf_counter() - start
            changed = plan.result()
            plan.rebuild([withdrawn.get(i, menu) for i, menu in enumerate(menus)])
            assert plan.result() == changed
            plan.edit_many({i: menus[i] for i in withdrawn})
            assert plan.result() == result
            print(f"  batch of {k:4} withdrawals: {pairs:7} joined, {elapsed*1e3:7.2f} ms")


def halves(n):
    return n // 2


def width(k):
    # Same clear problem, two different reductions. All sellers precede
    # all buyers. Pairing independent components avoids a 2**k frontier.
    ports = {f"p{i}": None for i in range(k)}
    menus = [[offer(cost, **{p: q})] for q, cost in [(1, 1), (-1, -2)] for p in ports]
    for group in (False, True):
        plan = Plan(ports, list(ports) * 2, menus, group=group, split=halves)
        assert plan.result() == (-k, (1,) * (2*k))
        nodes = plan.leaves + plan.joins
        print("pairs", k, "grouped", group, "max ports", max(len(v.keys) for v in nodes),
              "max rows", max(len(v.table) for v in nodes), "joined", sum(v.pairs for v in nodes))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    check_only = parser.parse_args().check
    check()
    if not check_only:
        width(12)
        print("cut      slots  cap rows full_pairs edit_mean   cold_ms   full_ms   edit_us  read_us   all_ms")
        benchmark(10000, 3, halves)
        for size, budget in [(1000, 3), (10000, 3), (10000, 31)]:
            benchmark(size, budget)
