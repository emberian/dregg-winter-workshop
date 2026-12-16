#!/usr/bin/env python3
"""Exact open min-plus quotes for a synthetic market with shared resources.

Each job must run. Choose a dedicated fallback (bit 0) or a bundle
(bit 1) consuming BOTH unit slots {i, i+w}. Each adjacent pair of fallbacks
earns one unit back. Thus slot i+w also appears in job i+w's bundle.
Only the last w route bits can affect a future extension in this order.
A message is the minimum cost for EACH such boundary, oldest bit first.
This is a path decomposition for this family, with no minimum-width claim.
Changing w changes the incidence pattern, keeping the per-job prices fixed.

The benchmark counts feasible transitions, before minimization. A full
table of 2**w entries leads to 3 * 2**(w-1) transitions per new job.
The full cube column counts assignments before capacity filtering, and
only the 16-job case materializes it. solve_ms includes witness recovery
but excludes fixture construction and independent validation. trace_B is
the bytearray payload, excluding Python object overhead.

Costs are integer quote units. This cleartext experiment computes allocations
and reported costs. It supplies no payment rule, proof or private execution.
Run without arguments for tests and timings, or with --check for tests only.
"""
import argparse
from itertools import product
from math import inf
from random import Random
from time import perf_counter


def extend(message, offers, width, trace=None):
    """Glue on more jobs in order. Start with [0] for an empty prefix.

    Only the two consecutive tables are needed for costs. Optional witness
    recovery records one byte per new boundary assignment per job. A byte
    says which forgotten bit achieved the minimum, favoring 0 on ties.
    """
    if width < 1:
        raise ValueError('positive width required')
    half = 1 << (width - 1)
    candidates = 0
    if not message or len(message) > 2 * half or len(message) & (len(message) - 1):
        raise ValueError('invalid input table size')
    for fallback, bundle in offers:
        # The new slot aliases exactly the oldest live decision once full.
        full = len(message) == 2 * half
        count = half if full else len(message)
        nxt = [0] * (2 * count)
        witness = bytearray(len(nxt)) if trace is not None else None
        # For each retained suffix, there are two ways to append 0 when
        # full. Only old bit 0 can precede a 1 without double spending.
        candidates += (3 if full else 2) * count
        for suffix in range(count):
            nxt[2 * suffix + 1] = message[suffix] + bundle
            # Apply the rebate BEFORE minimizing. At width 1 the
            # forgotten bit is also the previous route.
            best = message[suffix] - int(len(message) > 1 and suffix % 2 == 0)
            if full:
                other = half + suffix
                alternative = message[other] - int(other % 2 == 0)
                if alternative < best:
                    best = alternative
                    if witness is not None:
                        witness[2 * suffix] = 1
            nxt[2 * suffix] = best + fallback
        if trace is not None:
            trace.append(witness)
        message = nxt
    return message, candidates


def recover(trace, width, boundary):
    """Recover one attaining route assignment conditional on the boundary."""
    bits = bytearray(len(trace))
    for i in reversed(range(len(trace))):
        bits[i] = boundary & 1
        old = trace[i][boundary]
        boundary = (boundary >> 1) | (old << (width - 1))
    return bits


def direct(offers, width, routes):
    """Independent score by literal slot consumption. None means absent."""
    if len(offers) != len(routes):
        raise ValueError('wrong number of routes')
    used = set()
    cost = 0
    previous = None
    for i, route in enumerate(routes):
        if route == 1:
            bundle = {i, i + width}
            if bundle & used:
                return inf
            used.update(bundle)
        if route is not None:
            cost += offers[i][route]
            if route == previous == 0:
                cost -= 1
        previous = route
    return cost


def exhaustive(offers, width):
    """Materialize the whole cube first. Only practical on tiny instances."""
    cube = [direct(offers, width, x) for x in product((0, 1), repeat=len(offers))]
    size = 2 ** min(width, len(offers))
    return [min(cube[i::size]) for i in range(size)]


def demand_quote(width):
    """Two optional jobs. Hide the route choices, keep the demand bits."""
    offers = [(7, 2), (7, 2)]
    modes = [(None,), (0, 1)]
    return [min(direct(offers, width, routes)
                for routes in product(modes[a], modes[b]))
            for a, b in product((0, 1), repeat=2)]


def require(ok, what):
    if not ok:
        raise AssertionError(what)


def check():
    independent, shared = demand_quote(2), demand_quote(1)
    require(independent == [0, 2, 2, 4] and shared == [0, 2, 2, 9], 'alias')
    for width, table in [(1, shared), (2, independent)]:
        joint, _ = extend([0], [(7, 2), (7, 2)], width)
        require(min(joint) == table[-1], 'joint demand')
    print('Demand 00 01 10 11, disjoint', independent, 'shared', shared)
    rng = Random(517)
    cases = 0
    for n in range(11):
        for width in range(1, n + 3):
            for _ in range(3):
                offers = [(rng.randrange(2, 10), rng.randrange(1, 8))
                          for _ in range(n)]
                expected = exhaustive(offers, width)
                trace = []
                cut = rng.randrange(n + 1)
                first, _ = extend([0], offers[:cut], width, trace)
                quote, _ = extend(first, offers[cut:], width, trace)
                require(quote == expected, (n, width, cut))
                for i, cost in enumerate(quote):
                    routes = recover(trace, width, i)
                    require(direct(offers, width, routes) == cost, 'witness cost')
                    bits = ''.join(map(str, routes[-width:]))
                    require(int(bits or '0', 2) == i, 'witness boundary')
                cases += 1
    print(cases, 'split networks matched exhaustive quotes and all witnesses')


def benchmark(n, width, offers, materialize=False):
    start = perf_counter()
    trace = []
    quote, candidates = extend([0], offers, width, trace)
    end = min(range(len(quote)), key=quote.__getitem__)
    routes = recover(trace, width, end)
    elapsed = perf_counter() - start
    require(direct(offers, width, routes) == quote[end], 'allocation')
    cube_ms = '-'
    if materialize:
        start = perf_counter()
        expected = exhaustive(offers, width)
        cube_ms = f'{1000 * (perf_counter() - start):.2f}'
        require(quote == expected, 'cube')
    print(f'{n:6} {width:2} 2^{n:<6} {len(quote):6} {candidates:11} '
          f'{sum(map(len, trace)):10} {quote[end]:8} {1000*elapsed:9.2f} {cube_ms:>9}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='only self-tests')
    check_only = parser.parse_args().check
    check()
    if not check_only:
        print('  jobs  w full     states  candidates    trace_B  mincost  solve_ms   cube_ms')
        for n, widths in [(16, (4,)), (256, (1, 2, 4, 8, 12)), (100000, (1, 4))]:
            prices = [(7 + i * 17 % 5, 2 + i * 13 % 7) for i in range(n)]
            for width in widths:
                benchmark(n, width, prices, materialize=n == 16)
