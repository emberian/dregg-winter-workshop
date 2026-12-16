#!/usr/bin/env python3
"""Exact allocation from coarse integer costs. Run with python3 -B.

HostileScore.lean with scores negated. Same feasible assignments, idle
action and lexicographic priority as resource_plan.py. The result is the
action vector only. Even its total cost may require additional openings.

For incumbent x, charge high endpoints on x and low elsewhere. This
simultaneously minimizes cost(y) - cost(x) for every rival y. Shared
actions cancel. If the optimizer returns x at this corner it therefore
returns x throughout the box, including ties, since priority is fixed.
For correlated rows the corner need not be realizable. The test is still
sufficient and exact openings can always resolve all remaining disputes.

Clear simulation. Bounds, fixed quantities and exact replies must be
trusted or authenticated separately. The planner sees them and all DP
states. A remote exact oracle sees the requested edges and batch sizes.
An observer of local memory can also see changing witnesses and dirty
paths. Padding counts alone cannot hide these addresses (see check).
"""
from itertools import product
from random import Random
from statistics import median
from time import perf_counter

from resource_plan import Plan, exhaustive


class Refiner:
    """Slots list (lo, hi, legs) in action order. After each solve the
    cached Plan is the hostile corner for the returned actions. Reprice
    any subset of costs between solves. Quantities stay fixed.
    """

    def __init__(self, ports, scopes, boxes):
        if any(type(lo) is not int or type(hi) is not int or lo > hi
               for menu in boxes for lo, hi, _ in menu):
            raise ValueError("invalid cost interval")
        self.bounds = {(i, a): (lo, hi) for i, menu in enumerate(boxes)
                       for a, (lo, hi, _) in enumerate(menu, 1)}
        self.costs = [[(lo, dict(legs)) for lo, hi, legs in menu] for menu in boxes]
        self.plan = Plan(ports, scopes, self.costs)
        self.indices = {leaf: i for i, leaf in enumerate(self.plan.leaves)}
        self.pairs = sum(node.pairs for node in self.plan.joins)
        # Optimistic optimum. Raise its chosen costs for the first corner.
        self.incumbent = self.plan.root.table[()][2]
        self.actions = list(self.plan.result()[1])
        self.reprice({(i, a): self.bounds[i, a]
                      for i, a in enumerate(self.actions) if a})

    def _update(self, changes):
        dirty = {}
        for (i, a), value in changes.items():
            old, legs = self.costs[i][a-1]
            if old != value:
                self.costs[i][a-1] = value, legs
                dirty[i] = self.costs[i]
        self.pairs += self.plan.edit_many(dirty)

    def reprice(self, changes):
        """Provide new (lo, hi) per changed (slot, one-based action)."""
        for edge, (lo, hi) in changes.items():
            if edge not in self.bounds or type(lo) is not int or type(hi) is not int or lo > hi:
                raise ValueError("invalid edge or cost interval")
        self.bounds.update({edge: (lo, hi) for edge, (lo, hi) in changes.items()})
        self._update({(i, a): hi if self.actions[i] == a else lo
                      for (i, a), (lo, hi) in changes.items()})

    def _difference(self, node, left, right):
        # Adjacent solves can share whole immutable witness subtrees.
        if left is right:
            return
        if node.children:
            for child, a, b in zip(node.children, left, right):
                yield from self._difference(child, a, b)
        elif left != right:
            yield self.indices[node], left, right

    def solve(self, exact):
        """Return actions and request batches. exact(slot, action) must
        give a cost inside its interval. Each batch fixes at least one
        uncertain edge, so termination takes at most that many batches.
        """
        root = self.plan.root
        trace = []
        while True:
            challenger = root.table[()][2]
            batch = {}
            delta = list(self._difference(root, self.incumbent, challenger))
            for i, left, right in delta:
                for a in (left, right):
                    if not a:
                        continue
                    lo, hi = self.bounds[i, a]
                    if lo < hi:
                        value = exact(i, a)
                        if type(value) is not int or not lo <= value <= hi:
                            raise ValueError("opening outside certified interval")
                        batch[i, a] = value

            # After tightening, both witnesses induce the SAME hostile
            # costs. Switch even if the challenger got worse. Without new
            # openings the challenger already wins its own corner.
            self.incumbent = challenger
            for i, _, a in delta:
                self.actions[i] = a
            if not batch:
                return tuple(self.actions), trace
            self.bounds.update({edge: (v, v) for edge, v in batch.items()})
            self._update(batch)
            trace.append(list(batch))


def select(ports, scopes, boxes, exact):
    refiner = Refiner(ports, scopes, boxes)
    actions, trace = refiner.solve(exact)
    return actions, trace, refiner.pairs


def entering(ports, scopes, boxes, exact):
    """DecisionRefinement.adaptive with negated scores. Maintain two
    incremental plans, at upper costs and at the incumbent's hostile
    corner. Only uncertain edges in challenger minus incumbent open.
    """
    if any(type(lo) is not int or type(hi) is not int or lo > hi
           for menu in boxes for lo, hi, _ in menu):
        raise ValueError("invalid cost interval")
    high = [[(hi, legs) for lo, hi, legs in menu] for menu in boxes]
    upper = Plan(ports, scopes, high)
    pairs = sum(node.pairs for node in upper.joins)
    incumbent = upper.result()[1]
    corner = [[(hi if incumbent[i] == a else lo, legs)
               for a, (lo, hi, legs) in enumerate(menu, 1)]
              for i, menu in enumerate(boxes)]
    hostile = Plan(ports, scopes, corner)
    pairs += sum(node.pairs for node in hostile.joins)
    opened, trace = set(), []
    while True:
        challenger = hostile.result()[1]
        if challenger == incumbent:
            return incumbent, trace, pairs
        dirty_high, dirty_corner, batch = {}, {}, []
        for i, a in enumerate(challenger):
            if not a or a == incumbent[i] or (i, a) in opened:
                continue
            lo, hi, legs = boxes[i][a-1]
            if lo == hi:
                continue
            value = exact(i, a)
            if type(value) is not int or not lo <= value <= hi:
                raise ValueError("opening outside certified interval")
            high[i][a-1] = corner[i][a-1] = value, legs
            if value != hi:
                dirty_high[i] = high[i]
            if value != lo:
                dirty_corner[i] = corner[i]
            batch.append((i, a))
        # Otherwise the challenger would already have won at upper costs.
        assert batch
        opened.update(batch)
        trace.append(batch)
        pairs += upper.edit_many(dirty_high)
        new = upper.result()[1]
        # Some unopened incumbent actions may leave, others may join.
        for i, (a, b) in enumerate(zip(incumbent, new)):
            if a != b:
                if a and (i, a) not in opened:
                    lo, _, legs = boxes[i][a-1]
                    if corner[i][a-1][0] != lo:
                        corner[i][a-1] = lo, legs
                        dirty_corner[i] = corner[i]
                if b and corner[i][b-1] != high[i][b-1]:
                    corner[i][b-1] = high[i][b-1]
                    dirty_corner[i] = corner[i]
        pairs += hostile.edit_many(dirty_corner)
        incumbent = new


def check():
    rng = Random(71)
    for n in range(1, 7):
        for _ in range(32):
            ports = dict(item=None, permit=1)
            scopes = ["item permit"] * n
            menus = [[(rng.randint(-2, 2), dict(item=rng.randint(-1, 1),
                                               permit=rng.randrange(2)))
                      for _ in range(rng.randrange(4))] for _ in scopes]
            boxes = [[(v-rng.randrange(3), v+rng.randrange(3), legs)
                      for v, legs in menu] for menu in menus]
            market = Refiner(ports, scopes, boxes)
            for revision in range(3):
                if revision and market.bounds:
                    i, a = rng.choice(list(market.bounds))
                    v = rng.randrange(-3, 4)
                    menus[i][a-1] = v, menus[i][a-1][1]
                    market.reprice({(i, a): (v-1, v+2)})
                result, trace = market.solve(lambda i, a: menus[i][a-1][0])
                assert result == exhaustive(ports, menus)[1]
                assert sum(map(len, trace)) == len(set().union(*trace))
                if not revision:
                    winner, batches, _ = entering(ports, scopes, boxes,
                                                  lambda i, a: menus[i][a-1][0])
                    assert winner == result
                    assert sum(map(len, batches)) == len(set().union(*batches))
                # Check the final certificate separately by enumeration.
                corner = [[(market.bounds[i, a][int(result[i] == a)], legs)
                           for a, (_, legs) in enumerate(menu, 1)]
                          for i, menu in enumerate(menus)]
                assert result == exhaustive(ports, corner)[1]

    # Equal at the hostile corner. Earlier action 1 can still steal 2.
    for value in (-1, 0):
        boxes = [[(-1, 0, {}), (-2, -1, {})]]
        result, trace, _ = select({}, [""], boxes, lambda i, a: value if a == 1 else -1)
        assert trace and result == (1 if value == -1 else 2,)

    # DecisionRefinement.Permit. Negate scores. A common -200 rebate
    # keeps our additional all-idle assignment out of contention.
    boxes = [[(-300, -100, {"p": 1})],
             [(-5, -2, {"p": -1}), (-6, -3, {"p": -1}), (-1, 7, {"p": -1})]]
    for first, winner, expected in [(-4, 1, [[(1, 1)], [(1, 2)]]), (-2, 2, [[(1, 1)]])]:
        def permit(i, a):
            return (first, -4, 2)[a-1] if i else -207
        result, trace, _ = entering({"p": None}, ["p", "p"], boxes, permit)
        assert result == (1, winner) and trace == expected
        if first == -2:
            assert select({"p": None}, ["p", "p"], boxes, permit)[1] == [[(1, 2), (1, 1)]]

    # Neither strategy minimizes total openings. Entering-only can open
    # more because it starts from a different incumbent at each round.
    boxes = [[(-5, -2, {}), (-6, -2, {}), (-6, -3, {})]]
    for strategy, expected in [(select, [[(0, 2), (0, 3)]]),
                               (entering, [[(0, 2)], [(0, 1)], [(0, 3)]])]:
        result, trace, _ = strategy({}, [""], boxes, lambda i, a: (-4, -2, -6)[a-1])
        assert result == (3,) and trace == expected

    # Opening guards cannot authenticate an interval on an excluded edge.
    try:
        select({}, [""], boxes, lambda i, a: 100)
    except ValueError:
        pass
    else:
        raise AssertionError("accepted out-of-range reply")
    winner, trace, _ = select({}, [""], [[(-2, -1, {}), (1, 2, {})]],
                              lambda i, a: (-2, -3)[a-1])
    assert winner == (1,) and not trace  # dishonest second interval hides action 2

    # Same bounds, same winners, same exact total (-17), same batch
    # lengths. Only the address of the final request reveals the bit.
    boxes = [[(-10, -7, {}), (-9, -6, {}), (-8, -5, {})]] * 2
    for bit in (0, 1):
        def reveal(i, a):
            return (-7 if i == bit else -10, -6, -5)[a-1]
        result, trace, _ = select({}, [""] * 2, boxes, reveal)
        assert result == (1, 1) and list(map(len, trace)) == [4, 1]
        assert trace[-1] == [(bit, 3)]

    # All actual costs tie under one shared permit. Each unopened rival
    # could undercut the incumbent. Lexicographic priority awards the
    # permit to the last slot. A linear number of rounds is possible.
    n = 128
    print("192 books x 3 exhaustive checks passed. Entering checked on each initial book.")
    for strategy, rounds in [(select, n-1), (entering, n)]:
        result, trace, pairs = strategy(dict(permit=1), ["permit"] * n,
                                        [[(-2, 1, dict(permit=1))]] * n, lambda i, a: -1)
        assert result == (0,)*(n-1) + (1,) and len(trace) == rounds
        assert sum(map(len, trace)) == n
        print("Permit tie", strategy.__name__, n, "opens,", len(trace),
              "batches,", pairs, "pairs")


def routes(n, width, k):
    """Idle or any of width**(n-1) paths. A non-idle stage consumes
    one incoming ticket and issues one outgoing ticket. Each internal
    balance port p has an arbitrary vector q[p]. The extra cost
    x·sum_p legs[p]*q[p] cancels by feasibility, even on the idle path.
    The generator supplies the decomposition. We need no estimate of
    x·q[p]. This deduction would fail on an unsaturated capacity port.
    """
    rng = Random(93)
    x = [rng.randint(-511, 511) for _ in range(k)]
    layers = [[f"p{i}_{j}" for j in range(width)] for i in range(n-1)]
    ports = {p: None for layer in layers for p in layer}
    potential = {p: [rng.randint(-8, 8) for _ in x] for p in ports}
    scopes, raw, centered = [], [], []
    for left, right in zip([[]]+layers, layers+[[]]):
        scopes.append(" ".join(left+right))
        raw.append([])
        centered.append([])
        for u, v in product(left or [None], right or [None]):
            legs = {p: q for p, q in ((u, -1), (v, 1)) if p}
            w = [rng.randint(-1, 1) for _ in x]
            shifted = [t + sum(q*potential[p][j] for p, q in legs.items())
                       for j, t in enumerate(w)]
            raw[-1].append((shifted, legs))
            centered[-1].append((w, legs))
    return ports, scopes, x, raw, centered


def benchmark(n=64, width=3, k=256):
    """Synthetic signed integer dot costs with unit scales. Same x, graph
    and lex rule. Both runs include cold compilation and final traceback.
    Static matrix generation, centering and sign metadata are offline.
    Python gives no byte-dot speedup. Count dense coarse work separately.
    """
    ports, scopes, x, raw, centered = routes(n, width, k)
    rows = sum(map(len, raw))
    print("Idle or", width, "**", n-1, "paths,", rows, "rows of width", k)
    print("matrix   strategy  d coarse exact batches  pairs median_ms")

    def dot(v, w):
        return sum(a*b for a, b in zip(v, w))

    reference = None
    for name, matrix in [("centered", centered), ("raw", raw)]:
        meta = [[(sum(min(0, t) for t in w), sum(max(0, t) for t in w))
                 for w, _ in menu] for menu in matrix]

        def exact(i, a):
            return dot(x, matrix[i][a-1][0])

        def solve(d, strategy):
            if d == 1:
                menus = [[(dot(x, w), legs) for w, legs in menu] for menu in matrix]
                plan = Plan(ports, scopes, menus)
                return plan.result()[1], rows, 0, sum(j.pairs for j in plan.joins)
            h = [t//d for t in x]
            boxes = []
            for menu, bounds in zip(matrix, meta):
                boxes.append([])
                for (w, legs), (neg, pos) in zip(menu, bounds):
                    base = d*dot(h, w)
                    boxes[-1].append((base+(d-1)*neg, base+(d-1)*pos, legs))
            actions, trace, pairs = strategy(ports, scopes, boxes, exact)
            return actions, sum(map(len, trace)), len(trace), pairs

        for d, strategy in [(1, None), *product((4, 16, 64), (select, entering))]:
            elapsed = []
            for _ in range(5):
                start = perf_counter()
                actions, opens, batches, pairs = solve(d, strategy)
                elapsed.append((perf_counter()-start)*1000)
                if reference is None:
                    reference = actions
                assert actions == reference
            label = {None: "full", select: "both", entering: "enter"}[strategy]
            print(f"{name:8} {label:8} {d:2} {rows if d > 1 else 0:6} {opens:5} {batches:7}"
                  f" {pairs:6} {median(elapsed):9.2f}")

    # Warm comparison. Keep both caches. Replace one row per stage, with
    # a fresh trit vector each time. Any dormant rows newly opened count
    # against refinement. Exclude initial solves and report work only.
    rng = Random(19)
    h = [t//4 for t in x]

    def box(w, legs):
        base = 4*dot(h, w)
        return (base+3*sum(min(t, 0) for t in w),
                base+3*sum(max(t, 0) for t in w), legs)

    def reveal(i, a):
        return dot(x, centered[i][a-1][0])

    market = Refiner(ports, scopes, [[box(w, legs) for w, legs in m] for m in centered])
    menus = [[(dot(x, w), legs) for w, legs in m] for m in centered]
    full = Plan(ports, scopes, menus)
    previous, _ = market.solve(reveal)
    assert previous == full.result()[1]
    start_pairs = market.pairs
    exact_pairs = opened = changes = 0
    for i, menu in enumerate(centered):
        j = rng.randrange(len(menu))
        w, legs = [rng.randint(-1, 1) for _ in x], menu[j][1]
        menu[j] = w, legs
        market.reprice({(i, j+1): box(w, legs)[:2]})
        result, trace = market.solve(reveal)
        opened += sum(map(len, trace))
        menus[i][j] = dot(x, w), legs
        exact_pairs += full.edit(i, menus[i])
        assert result == full.result()[1]
        changes += result != previous
        previous = result
    print(f"{n} warm replacements, {changes} allocation changes. Exact {n} dots,"
          f" {exact_pairs} pairs. Refined {n} coarse + {opened} exact,"
          f" {market.pairs-start_pairs} pairs.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O for oracle checks")
    check()
    benchmark()
