"""Lazy weighted spanning trees on recursive K4 networks. See tree_law.md.

Run python3 -B docs/notes/epoch-mpc/tree_law.py. Cleartext, synthetic inputs.
Each spec is a positive integer edge weight or six child specs in EDGES
order. A child can also be a compiled Node. The network terminals are 0
and 1. Each occurrence of a child has its own interior vertices.
"""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod
from random import Random
from time import perf_counter

EDGES = tuple(combinations(range(4), 2))


def patterns(tree):
    """Tree if connected, forest if connected after adding terminal edge."""
    for chosen in combinations(range(6), 2 + tree):
        color = list(range(4)) if tree else [0, 0, 2, 3]
        for i in chosen:
            a, b = EDGES[i]
            x, y = color[a], color[b]
            color = [x if c == y else c for c in color]
        if len(set(color)) == 1:
            yield tuple(int(i in chosen) for i in range(6))


OPTIONS = tuple(tuple(patterns(t)) for t in (0, 1))
assert tuple(map(len, OPTIONS)) == (8, 16)


class Table:
    """Exact CDF with a short leading word and lazy low digits."""
    def __init__(self, masses, stats):
        self.total = sum(masses)
        b = self.total.bit_length()
        stats['max_mass_bits'] = max(stats['max_mass_bits'], b)
        self.width = max(16, b.bit_length())
        self.cuts = []
        cumulative = 0
        for mass in masses[:-1]:
            cumulative += mass
            self.cuts.append(divmod(cumulative << self.width, self.total))
            stats['divmods'] += 1
            stats['wide_dividends'] += (cumulative.bit_length() + self.width > 64)

    def sample(self, bits, stats):
        high = bits(self.width)
        i = bisect_right(self.cuts, (high,))
        if i == len(self.cuts) or self.cuts[i][0] != high:
            return i
        # A single prefix may cover several CDF boundaries. Use the same
        # low digit for all of them. Rejection avoids modulo bias.
        stats['fallbacks'] += 1
        b = self.total.bit_length()
        while True:
            low = bits(b)
            stats['wide_draws'] += (b > 64)
            if low < self.total:
                break
        return bisect_right(self.cuts, (high, low), lo=i)

    def exact(self):
        prev = 0
        scale = self.total << self.width
        for high, low in self.cuts + [(1 << self.width, 0)]:
            end = high * self.total + low
            yield Fraction(end - prev, scale)
            prev = end


class Node:
    def __init__(self, spec, stats):
        self.tables = None
        if type(spec) is int and spec > 0:
            self.size, self.mass = 1, (1, spec)
            return
        if not isinstance(spec, tuple) or len(spec) != 6:
            raise ValueError("expected a positive weight or six children")
        self.children = tuple(s if isinstance(s, Node) else Node(s, stats)
                              for s in spec)
        self.size = sum(c.size for c in self.children)
        # Carry a common scale implicitly. K4 with equal child T/F
        # ratio r gives T/F = 16*r^3/(8*r^2) = 2*r.
        f, t = self.children[0].mass
        if all(c.mass == (f, t) for c in self.children):
            self.mass = (f, 2*t)
            return

        def weight(pattern):
            p = self.children[0].mass[pattern[0]]
            for i in range(1, 6):
                p *= self.children[i].mass[pattern[i]]
                stats['multiplications'] += 1
                stats['wide_products'] += (p.bit_length() > 64)
            return p

        self.tables = tuple(Table([weight(p) for p in row], stats) for row in OPTIONS)
        self.mass = tuple(table.total for table in self.tables)


class Claims:
    """One frozen pool. Settle each labelled edge once, in any order."""
    def __init__(self, root, bits, choose=None):
        self.root, self.bits, self.choose = root, bits, choose
        self.split, self.paid, self.stats = {}, set(), Counter()

    def draw(self, node, tree):
        table = node.tables[tree] if node.tables else None
        if self.choose:  # exact test harness
            n = len(OPTIONS[tree])
            weights = table.exact() if table else [Fraction(1, n)] * n
            return self.choose(tuple(weights))
        if table:
            return table.sample(self.bits, self.stats)
        return self.bits(3 + tree)

    def tap(self, edge):
        if type(edge) is not int or not 0 <= edge < self.root.size or edge in self.paid:
            raise ValueError("unknown or already settled edge")
        self.paid.add(edge)
        node, tree, address = self.root, 1, 0
        while node.size > 1:
            self.stats['visited'] += 1
            # Identical children can share compiled tables, never outcomes.
            if address not in self.split:
                self.split[address] = OPTIONS[tree][self.draw(node, tree)]
            for i, child in enumerate(node.children):
                if edge < child.size:
                    node, tree = child, self.split[address][i]
                    address = 6 * address + 1 + i
                    break
                edge -= child.size
        return tree


def graph(spec):
    """Expand to ordinary weighted edges. Numbering follows the leaf order."""
    edges = []
    next_id = 2

    def build(spec, a, b):
        nonlocal next_id
        if type(spec) is int:
            edges.append((a, b, spec))
            return
        v = (a, b, next_id, next_id + 1)
        next_id += 2
        for child, (x, y) in zip(spec, EDGES):
            build(child, v[x], v[y])

    build(spec, 0, 1)
    return edges, next_id


def brute(spec):
    """Independent subset search. A connected set of v-1 edges is a tree."""
    edges, v = graph(spec)
    trees = {}
    for selected in combinations(range(len(edges)), v - 1):
        adj = [[] for _ in range(v)]
        for i in selected:
            a, b, _ = edges[i]
            adj[a].append(b)
            adj[b].append(a)
        seen, stack = {0}, [0]
        while stack:
            for j in adj[stack.pop()]:
                if j not in seen:
                    stack.append(j)
                    seen.add(j)
        if len(seen) == v:
            trees[frozenset(selected)] = prod(edges[i][2] for i in selected)
    total = sum(trees.values())
    return {s: Fraction(w, total) for s, w in trees.items()}


def check(spec, orders, compiled=None):
    root = compiled or Node(spec, Counter())
    eager = brute(spec)
    for order in orders:
        def run(tap):
            todo = list(order)
            out = []
            while todo:
                edge = todo.pop()
                won = tap(edge)
                out.append((edge, won))
                if won:
                    todo.reverse()  # subsequent query depends on prior answer
            return tuple(out)

        class Branch(Exception):
            pass

        lazy = Counter()

        def replay(history=(), prob=Fraction(1)):
            choices = iter(history)

            def choose(weights):
                choice = next(choices, None)
                if choice is None:
                    raise Branch(weights)
                return choice

            try:
                transcript = run(Claims(root, None, choose).tap)
            except Branch as branch:
                for i, w in enumerate(branch.args[0]):
                    replay(history + (i,), prob * w)
            else:
                lazy[transcript] += prob

        replay()
        expected = {run(s.__contains__): p for s, p in eager.items()}
        assert lazy == expected and sum(lazy.values()) == 1
    print(root.size, "edges,", len(eager), "trees,", len(orders), "adaptive laws matched")
    return eager


def checks():
    orders = tuple(permutations(range(6)))
    law = check((1,)*6, orders)
    p = lambda *edges: sum(w for s, w in law.items() if s.issuperset(edges))
    assert p(0) == p(1) == Fraction(1, 2)
    assert p(0, 1) == Fraction(3, 16)
    assert p(0, 5) == Fraction(1, 4)
    rng = Random(44)
    for i in range(6):
        spec = list(range(1, 7))
        spec[i] = (1, 2, 3, 5, 7, 11)
        check(tuple(spec), [rng.sample(range(11), 11) for _ in range(8)])
    pair = (1, 2, 3, 5, 7, 11)
    shared = Node(pair, Counter())
    dag = Node((shared, shared, 1, 1, 1, 1), Counter())
    check((pair, pair, 1, 1, 1, 1), [range(16)], dag)
    # Exercise the live sampler on BOTH sides of each CDF boundary.
    # This fixture includes repeated high prefixes and >64-bit remainders.
    table = Table([1, 2, 1 << 112, 1], Counter())
    for i, (high, low) in enumerate(table.cuts):
        for offset in (-1, 0):
            h, l = divmod(high * table.total + low + offset, table.total)
            stream = iter([h, table.total, l])  # force one rejection if needed
            assert table.sample(lambda _: next(stream), Counter()) == i + 1 + offset
    book = Claims(Node((1,)*6, Counter()), rng.getrandbits)
    book.tap(0)
    for edge in (0, -1, 6):
        try:
            book.tap(edge)
        except ValueError:
            continue
        raise AssertionError("replay or invalid edge accepted")


def bench(depth, weighted):
    rng = Random(19)

    def make(h):
        if not h:
            return rng.randint(1, 7) if weighted else 1
        return tuple(make(h - 1) for _ in EDGES)

    spec = make(depth)
    pre = Counter()
    t0 = perf_counter()
    root = Node(spec, pre)
    t1 = perf_counter()
    order = list(range(root.size))
    rng.shuffle(order)
    draws = Counter()

    def bits(k):
        draws['bits'] += k
        return rng.getrandbits(k)

    claims = Claims(root, bits)
    winners = 0
    t2 = perf_counter()
    for i in order:
        winners += claims.tap(i)
    t3 = perf_counter()
    assert winners == 1 + 2 * (root.size - 1) // 5
    assert len(claims.split) == (root.size - 1) // 5
    assert claims.stats['visited'] == depth * root.size
    print("weighted" if weighted else "unit", root.size, "rank", winners,
          "build ms", round((t1-t0)*1000, 2), dict(pre))
    print("  taps ms", round((t3-t2)*1000, 2), "splits", len(claims.split),
          "bits", draws['bits'], dict(claims.stats))


def sparse(depth, taps):
    rng = Random(31)
    root = Node(1, Counter())
    for _ in range(depth):
        root = Node((root,)*6, Counter())
    claims = Claims(root, rng.getrandbits)
    chosen = rng.sample(range(root.size), taps)
    start = perf_counter()
    wins = sum(claims.tap(i) for i in chosen)
    end = perf_counter()
    assert root.size == 6**depth and len(claims.split) <= depth*taps
    print("unit DAG", root.size, "rank", 1 + 2*(root.size-1)//5, "taps", taps,
          "wins", wins, "splits", len(claims.split), "ms", round((end-start)*1000, 2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    checks()
    for weighted in (False, True):
        bench(6, weighted)
    bench(7, False)
    sparse(18, 4096)
