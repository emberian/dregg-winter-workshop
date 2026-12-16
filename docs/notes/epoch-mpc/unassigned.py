"""Run python3 -B docs/notes/epoch-mpc/unassigned.py. Standard library only.

Two ways to issue a ticket without choosing a complete outcome. A service
ticket promises execution by a deadline. A lottery ticket promises a joint
law. Both still require authenticated tickets and single use. These finite
checks assume those, with no private storage, proofs or randomness protocol.

Switches: https://math.mit.edu/~goemans/PAPERS/CorreaGoemans-2007-SICOMP.pdf
Determinantal measures: https://arxiv.org/pdf/math/0204325 sections 5-6.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product


# A job AX uses A and X simultaneously for one whole slot. Left ABC and
# right XYZ are disjoint. All admitted jobs can use any remaining slot,
# with the same deadline and one job per endpoint per slot. Each occurrence
# is a separate job. No future slots have been promised to particular jobs.
def degree(jobs):
    return Counter(v for edge in jobs for v in edge)


def fits(jobs, slots):
    """König's edge coloring theorem for bipartite multigraphs."""
    return max(degree(jobs).values(), default=0) <= slots


def dispatches(jobs):
    for size in range(len(jobs) + 1):
        for indices in combinations(range(len(jobs)), size):
            now = tuple(jobs[i] for i in indices)
            if fits(now, 1):
                yield now, tuple(e for i, e in enumerate(jobs) if i not in indices)


@lru_cache(None)
def schedulable(jobs, slots):
    """Independent search over schedules, with only single-slot conflicts."""
    if not jobs or not slots:
        return not jobs
    return any(schedulable(later, slots - 1) for _, later in dispatches(jobs))


def check_dispatch():
    # A matching must cover every saturated endpoint. This is sufficient
    # because every residual degree then fits in the remaining slots.
    edges = tuple(a + b for a in "ABC" for b in "XYZ")
    graphs = unsafe = 0
    for n in range(1, 10):
        for jobs in combinations(edges, n):
            graphs += 1
            degrees = degree(jobs)
            r = max(degrees.values())
            assert schedulable(jobs, r) and not schedulable(jobs, r - 1)
            saturated = {v for v in degrees if degrees[v] == r}
            choices = []
            for now, later in dispatches(jobs):
                safe = saturated <= degree(now).keys()
                assert safe == fits(later, r - 1) == schedulable(later, r - 1)
                choices.append((len(now), safe))
            largest = max(size for size, _ in choices)
            unsafe += (largest, False) in choices
    # AX, BX, BY, CY. Serving AX and CY strands B. AX and BY works.
    assert not fits(("BX", "BY"), 1) and fits(("BX", "CY"), 1)
    assert schedulable(("AX", "AX"), 2)
    assert (graphs, unsafe) == (511, 36)
    print(f"All {graphs} graphs passed. {unsafe} admit an unsafe maximum matching.")


def extends(old, fixed, new, slots):
    """Only the first len(fixed) old jobs have irrevocable slot numbers."""
    jobs = old + new
    for extra in product(range(slots), repeat=len(jobs) - len(fixed)):
        used = [(v, t) for edge, t in zip(jobs, fixed + extra) for v in edge]
        if len(set(used)) == len(used):
            return True
    return False


def check_arrivals():
    # Ordered distinct job triples on K2,2, counting each legal assignment
    # of the first two jobs. With maximum degree d, 2d-1 slots always suffice
    # for one fresh edge since each endpoint forbids at most d-1 slots.
    for slots, expected in [(2, (16, 64)), (3, (0, 168))]:
        blocked = total = 0
        for a, b, c in permutations(("AX", "AY", "BX", "BY"), 3):
            for fixed in product(range(slots), repeat=2):
                if extends((a, b), fixed, (), slots):
                    total += 1
                    blocked += not extends((a, b), fixed, (c,), slots)
        assert (blocked, total) == expected
        print(f"{slots} slots, {blocked}/{total} frozen prefixes block the third job.")

    # Two slots remain. AY needs the old jobs together. AZ and BZ need
    # them apart. Each continuation fits even if AX is already pinned.
    # No single complete old assignment accepts both possible continuations.
    old = ("AX", "BY")
    arrivals = (("AY",), ("AZ", "BZ"))
    for new in arrivals:
        assert fits(old + new, 2)
        for fixed in [(), (0,), (1,)]:
            assert extends(old, fixed, new, 2)
    for fixed in product(range(2), repeat=2):
        assert sum(extends(old, fixed, new, 2) for new in arrivals) == 1
    # Once slot 0 has passed, new jobs can only use the residual horizon.
    # If AX and BY both ran, only the first continuation still fits.
    assert [fits(new, 1) for new in arrivals] == [True, False]
    print("One pinned job permits either continuation. Two pins permit only one.")


# Rank two. Freeze the pool before any tap. Select a pair with probability
# proportional to squared area. G = sum vv^T over unresolved tickets, stored
# as (a,b,c) for [[a,b],[b,c]]. With no winners, det G sums all pair weights
# by Cauchy-Binet. With one winner u, sum det(u,v)^2 over unresolved v.
def gram(pool):
    return (sum(x*x for x, y in pool), sum(x*y for x, y in pool),
            sum(y*y for x, y in pool))


def mass(g, won):
    a, b, c = g
    if not won:
        return a*c - b*b
    x, y = won[0]
    if len(won) == 1:
        return c*x*x - 2*b*x*y + a*y*y
    if len(won) == 2:
        u, v = won[1]
        return (x*v - y*u)**2
    return 0


def tap(g, won, ticket):
    """Debit the presented ticket. Branches carry exact conditional odds."""
    a, b, c = g
    x, y = ticket
    rest = a - x*x, b - x*y, c - y*y
    yes, no = mass(rest, won + (ticket,)), mass(rest, won)
    total = mass(g, won)
    assert min(yes, no) >= 0 and yes + no == total > 0
    return rest, F(yes, total)


def delayed(pool, order):
    # Enumerate both branches of each fresh, unbiased draw after an
    # irrevocable tap. An actual execution would follow just one branch.
    law = {}

    def visit(g, won, indices, remaining, p):
        if not remaining:
            assert len(indices) == 2
            law[tuple(sorted(indices))] = p
            return
        i, *tail = remaining
        rest, q = tap(g, won, pool[i])
        if q:
            visit(rest, won + (pool[i],), indices + (i,), tail, p*q)
        if q < 1:
            visit(rest, won, indices, tail, p*(1-q))

    visit(gram(pool), (), (), order, F(1))
    return law


def check_lottery():
    pool = ((1, 0), (1, 0), (0, 1), (1, 1), (1, -1))
    ids = range(len(pool))
    eager = {}
    for i, j in combinations(ids, 2):
        x, y = pool[i]
        u, v = pool[j]
        if x*v != y*u:
            eager[i, j] = (x*v - y*u)**2
    total = sum(eager.values())
    law = {pair: F(weight, total) for pair, weight in eager.items()}
    assert total == 12 and (0, 1) not in law and law[3, 4] == F(1, 3)
    for count, order in enumerate(permutations(ids), 1):
        assert delayed(pool, order) == law
    assert count == 120
    print(f"All {count} tap orders agree. Twins together 0, last pair 1/3.")

    # Unlike the service promise, reopening this lottery changes old rights.
    before = tap(gram(pool), (), pool[0])[1]
    after = tap(gram(pool + (pool[0],)), (), pool[0])[1]
    assert (before, after) == (F(1, 4), F(1, 5))
    print(f"One new twin changes ticket 0's chance from {before} to {after}.")


def switch_jobs(x, y):
    """Independent edge construction for SwitchChoice.lean.

    Use one-character vertex IDs so the existing exhaustive scheduler
    can enumerate completion without knowing a Boolean target relation.
    """
    groups = ("Xmn", "cde", "fgh", "ijk")
    jobs = ["AX", "BY"]
    for level, (bit, row) in enumerate(((x, 0), (y, 1), (x, 0))):
        dest = list(groups[level+1])
        if bit:
            dest[row], dest[row+1] = dest[row+1], dest[row]
        jobs.extend(u + v for u, v in zip(groups[level], dest))
    jobs.extend(["iz", "zB", "kY"])
    assert len(jobs) == 14 and max(degree(jobs).values()) == 2
    return tuple(jobs)


def switch_check():
    # Pin AX and BY first. With two slots each suffix has 4096 candidates.
    wins = set()
    for x, y, a, b in product(range(2), repeat=4):
        jobs = switch_jobs(x, y)
        if extends(jobs[:2], (a,b), jobs[2:], 2):
            wins.add((x, y, a, b))
        # In three slots, each remaining job borders at most two
        # already scheduled jobs; no knowledge of future jobs is needed.
        assigned = {v: {a} for v in "AX"} | {v: {b} for v in "BY"}
        for edge in jobs[2:]:
            available = {0, 1, 2}.difference(*(assigned.get(v, set()) for v in edge))
            assert available
            slot = min(available)
            for v in edge:
                assigned.setdefault(v, set()).add(slot)
    assert wins == {(x, y, a, a ^ (x & y)) for x, y, a in product(range(2), repeat=3)}
    def success(response):
        return sum((x, y, response[x], response[2+y]) in wins
                   for x,y in product(range(2), repeat=2))
    assert max(map(success, product(range(2), repeat=4))) == 3
    print("14 jobs: 8/16 initial assignments extend in two slots, all in three.")
    print("Best fixed local responses cover 3/4 of input pairs.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    check_dispatch()
    check_arrivals()
    check_lottery()
    switch_check()
