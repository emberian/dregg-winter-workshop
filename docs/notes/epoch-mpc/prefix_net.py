#!/usr/bin/env python3
"""Greatest simultaneously settleable prefixes of fixed transfer stacks.

Machine i exclusively controls deposits b[i][asset]. Each entry in stacks[i]
is one indivisible tuple of (recipient, asset, quantity) legs from i. All
parties must have authorized *every prefix* and agreed to simultaneous net
settlement. A deposited unit cannot also fund a competing machine.

Write C_i(k) for total spend of i's first k entries and R_ji(k) for the
part sent from j to i by j's first k. A length vector x is feasible iff

    C_i(x_i) <= b_i + sum_j R_ji(x_j)   for every i, asset by asset.

The coordinatewise maximum of feasible x and y is feasible. For each i,
take the plan with the larger outgoing prefix. Receipts can only grow.
Hence the finite feasible set has a greatest element, maximizing every
coordinatewise monotone objective. This assumption excludes, for example,
the right to pick a different buyer after seeing all bids.

Clear research only. Stacks, receipts, deletion order, short assets and
the cascade itself are visible. A certificate here is a checkable witness,
with no privacy, signatures, custody, or guarantee of atomic settlement.
Run python3 -B docs/notes/epoch-mpc/prefix_net.py for tests and a shock.
"""
from collections import deque
from itertools import product
from random import Random
from time import perf_counter


def require(ok, message):
    if not ok:
        raise ValueError(message)


def inputs(b, stacks):
    b = tuple(tuple(row) for row in b)
    stacks = tuple(tuple(tuple(tuple(leg) for leg in entry) for entry in stack)
                   for stack in stacks)
    require(b and b[0] and len(b) == len(stacks), "machine count")
    for row, stack in zip(b, stacks):
        require(len(row) == len(b[0]) and all(type(q) is int and q >= 0 for q in row),
                "invalid deposits")
        for entry in stack:
            require(entry, "empty action")
            for j, a, q in entry:
                require(all(type(t) is int for t in (j, a, q)) and
                        0 <= j < len(b) and 0 <= a < len(row) and q > 0, "invalid leg")
    return b, stacks


class Net:
    """Optimistically settle everything, then delete insolvent suffixes.

    A deficit at i makes its current prefix impossible even with all
    remaining incoming legs. Every feasible plan thus remains below x.
    Each pop removes one entry forever. A fixed book with only deposit
    decreases costs O(deposit cells + legs + shocks) in total, at word cost.
    A single shock can still delete every entry.
    """

    def __init__(self, b, stacks, lifo=False):
        b, self.stacks = inputs(b, stacks)
        self.b = [list(row) for row in b]
        self.net = [list(row) for row in b]
        self.x = list(map(len, self.stacks))
        self.proof = [[None] * k for k in self.x]
        self.rank = 0
        self.lifo = lifo
        for i, stack in enumerate(self.stacks):
            for entry in stack:
                for j, a, q in entry:
                    self.net[i][a] -= q
                    self.net[j][a] += q
        self._drain(deque((i, a) for i, row in enumerate(self.net)
                          for a, q in enumerate(row) if q < 0))

    def _drain(self, queue):
        while queue:
            i, a = queue.pop() if self.lifo else queue.popleft()
            while self.net[i][a] < 0:
                self.x[i] -= 1
                k = self.x[i]
                self.rank += 1
                self.proof[i][k] = self.rank, a
                for j, asset, q in self.stacks[i][k]:
                    self.net[i][asset] += q
                    self.net[j][asset] -= q
                    if self.net[j][asset] < 0:
                        queue.append((j, asset))

    def withdraw(self, i, a, q):
        """Reduce a proposed deposit before final settlement. Earlier
        shortfall witnesses stay valid when initial balances decrease.
        """
        require(all(type(t) is int for t in (i, a, q)) and
                0 <= i < len(self.b) and 0 <= a < len(self.b[i]) and
                0 < q <= self.b[i][a], "invalid withdrawal")
        self.b[i][a] -= q
        self.net[i][a] -= q
        self._drain(deque([(i, a)]))


def verify(b, stacks, proof):
    """Independent linear check. Survivors carry None (infinite rank).
    A discarded entry at rank t must be unaffordable on its claimed asset
    even counting ALL receipts with rank >= t. Induction excludes every
    discarded prefix from all feasible plans. No deletion order within
    a rank may be assumed. Check survivor feasibility separately.
    """
    b, stacks = inputs(b, stacks)
    require(len(proof) == len(stacks), "wrong proof length")
    m = sum(map(len, stacks))
    cuts = [[] for _ in range(m + 1)]
    available = [list(row) for row in b]
    final = [list(row) for row in b]
    x = []
    for i, (stack, row) in enumerate(zip(stacks, proof)):
        require(len(stack) == len(row), "wrong stack length")
        prefix = [0] * len(b[i])
        alive, last = 0, m + 1
        for entry, mark in zip(stack, row):
            for j, a, q in entry:
                prefix[a] += q
                available[j][a] += q
                if mark is None:
                    final[i][a] -= q
                    final[j][a] += q
            if mark is None:
                require(last == m + 1, "hole in prefix")
                alive += 1
            else:
                t, a = mark
                require(type(t) is int and 1 <= t <= min(last, m), "bad rank")
                require(type(a) is int and 0 <= a < len(prefix), "bad asset")
                cuts[t].append((i, a, prefix[a], entry))
                last = t
        x.append(alive)
    require(all(q >= 0 for row in final for q in row), "insolvent survivors")
    for group in cuts:
        for i, a, due, _ in group:
            require(due > available[i][a], "missing shortfall")
        for _, _, _, entry in group:
            for j, a, q in entry:
                available[j][a] -= q
    return tuple(x)


def feasible(b, stacks, x):
    """Direct complete assignment check, independent of deletion ranks."""
    for i, row in enumerate(b):
        for a, initial in enumerate(row):
            value = initial
            for j, stack in enumerate(stacks):
                for entry in stack[:x[j]]:
                    for target, asset, q in entry:
                        if asset == a:
                            value += q * ((target == i) - (j == i))
            if value < 0:
                return False
    return True


def rejects(b, stacks, proof, reason):
    try:
        verify(b, stacks, proof)
    except ValueError as error:
        assert str(error) == reason
    else:
        raise AssertionError("accepted false certificate")


def examples():
    # With zero funds, neither gross transfer can start. Netting can
    # extinguish both obligations. Empty is feasible but not greatest.
    zero = [[0], [0]]
    circle = [[((1, 0, 1),)], [((0, 0, 1),)]]
    assert Net(zero, circle).x == [1, 1]
    assert feasible(zero, circle, (0, 0))
    rejects(zero, circle, [[(1, 0)], [(1, 0)]], "missing shortfall")

    # Unequal circle. One extra deposit revives both obligations together.
    # Forward single-action activation from the empty answer gets stuck.
    unequal = [[((1, 0, 2),)], [((0, 0, 1),)]]
    funded = [[1], [0]]
    assert Net(zero, unequal).x == [0, 0]
    rejects(zero, unequal, [[None], [None]], "insolvent survivors")
    rejects(zero, unequal, [[(1, 0)], [(1, 0)]], "missing shortfall")
    # Independent shortfalls, in contrast, really can share a rank.
    independent = [[((2, 0, 1),)], [((2, 0, 1),)], []]
    assert verify([[0], [0], [0]], independent, [[(1, 0)], [(1, 0)], []]) == (0, 0, 0)
    assert not any(feasible(funded, unequal, x) for x in [(1, 0), (0, 1)])
    plan = Net(funded, unequal)
    assert plan.x == [1, 1]
    plan.withdraw(0, 0, 1)
    assert verify(zero, unequal, plan.proof) == (0, 0)

    # A clearing escrow holds one good and five payment units. Losing one
    # payment unit cancels both deliveries and the seller's downstream leg.
    trade = [[((1, 0, 1), (2, 1, 5))], [], [((1, 1, 2),)]]
    market = Net([[1, 5], [0, 0], [0, 0]], trade)
    assert market.net == [[0, 0], [1, 2], [0, 3]]
    market.withdraw(0, 1, 1)
    assert verify(market.b, trade, market.proof) == (0, 0, 0)
    rejects(market.b, trade, [[(1, 0)], [], [(2, 1)]], "missing shortfall")

    # If two independent routes may each draw the same deposited unit,
    # both singleton choices are feasible but their join is not. Ordering
    # the stack restores closure at potentially unbounded welfare loss.
    choices = [(a, b) for a, b in product(range(2), repeat=2) if a + b <= 1]
    assert (1, 0) in choices and (0, 1) in choices and (1, 1) not in choices
    routes = [[((1, 0, 1),), ((2, 0, 1),)], [], []]
    deposit = [[1], [0], [0]]
    fixed = Net(deposit, routes)
    values = (1, 10**6)
    assert sum(q[0] * v for q, v in zip(fixed.net[1:], values)) == 1
    assert max(a*values[0] + b*values[1] for a, b in choices) == 10**6
    rejects(deposit, routes, [[(1, 0), None], [], []], "hole in prefix")
    print("Circle, revival, atomic bundle, rerouting and false certificate controls passed")


def exhaustive():
    rng = Random(41)
    cases = 0
    for n in range(1, 6):
        for _ in range(60):
            b = [[rng.randrange(4) for _ in range(2)] for _ in range(n)]
            stacks = [[tuple((rng.randrange(n), rng.randrange(2), rng.randrange(1, 4))
                             for _ in range(rng.randrange(1, 4)))
                       for _ in range(rng.randrange(4))] for _ in range(n)]
            plans = [Net(b, stacks, lifo) for lifo in (False, True)]
            for step in range(3):
                candidates = product(*(range(len(s) + 1) for s in stacks))
                allowed = [x for x in candidates if feasible(b, stacks, x)]
                expected = tuple(map(max, zip(*allowed)))
                assert expected in allowed
                for plan in plans:
                    assert tuple(plan.x) == verify(b, stacks, plan.proof) == expected
                cases += 1
                live = [(i, a) for i, row in enumerate(b) for a, q in enumerate(row) if q]
                if not live or step == 2:
                    break
                i, a = rng.choice(live)
                b[i][a] -= 1
                for plan in plans:
                    plan.withdraw(i, a, 1)
    print(cases, "exhaustive books and shocks matched FIFO, LIFO and certificates")


def all_certificates():
    """Try *every* cut label, including adversarial proofs, on tiny books."""
    checked = accepted = 0
    for destinations, amounts, deposits in product(product(range(3), repeat=3),
                                                   product((1, 2), repeat=3),
                                                   product((0, 1), repeat=3)):
        stacks = [[((j, 0, q),)] for j, q in zip(destinations, amounts)]
        b = [[q] for q in deposits]
        allowed = [x for x in product(range(2), repeat=3) if feasible(b, stacks, x)]
        expected = tuple(map(max, zip(*allowed)))
        before = accepted
        for labels in product(range(4), repeat=3):
            checked += 1
            proof = [[(t, 0) if t else None] for t in labels]
            try:
                result = verify(b, stacks, proof)
            except ValueError:
                continue
            assert result == expected
            accepted += 1
        assert accepted > before
    print(checked, "certificates tried,", accepted, "accepted, all greatest")


def shock(n):
    b = [[1]] + [[0] for _ in range(n - 1)]
    stacks = [[((i+1, 0, 1),)] for i in range(n-1)] + [[]]
    start = perf_counter()
    plan = Net(b, stacks)
    ready = perf_counter()
    assert sum(plan.x) == n - 1
    shock_start = perf_counter()
    plan.withdraw(0, 0, 1)
    end = perf_counter()
    result = verify(plan.b, stacks, plan.proof)
    checked = perf_counter()
    assert result == (0,) * n and plan.rank == n - 1
    print(f"{n} machines, {plan.rank} deletions, build {(ready-start)*1000:.2f} ms, "
          f"shock {(end-shock_start)*1000:.2f} ms, verify {(checked-end)*1000:.2f} ms")


if __name__ == "__main__":
    examples()
    exhaustive()
    all_certificates()
    shock(10000)
