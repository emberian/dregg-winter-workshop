#!/usr/bin/env python3
"""Compile an open finite factor graph once. Interpret and transpose that tape.

Named wires have finite domains. Equal names denote ONE variable even when
three or more ports touch it. A graph denotes the product of its factors
summed over all assignments extending each boundary row. The only operations
required are those of a commutative semiring. The compiled addresses depend
on scopes, domain sizes and elimination order alone. Costs can be exponential
in the width of an elimination bucket.

Replace any ONE factor after the reverse pass, including a zero entry.
Each complete monomial uses exactly one row from each input factor, so its
coefficient is the product of all other factors and the outside context.
This works over ranked costs too, where numerical derivatives make no sense.
Changing two factors simultaneously can require a mixed term.

Run python3 -B docs/notes/epoch-mpc/shared_cut.py. Exact cleartext reference.
The host sees all values, witnesses and counterfactuals. No MPC or proof.
"""
import json
from itertools import product
from math import prod
from operator import add, mul
from typing import NamedTuple


class Algebra(NamedTuple):
    zero: object
    one: object
    plus: object
    times: object


SUM = Algebra(0, 1, add, mul)


def best(pairs):
    return tuple(sorted(set(pairs))[:2])


# Lexicographic (cost, global action rank). Adding any fixed pair preserves
# strict comparisons. Thus a discarded third candidate stays behind at least
# two distinct retained candidates under *each* continuation. Ties in cost
# are real alternatives, and only identical (cost, rank) pairs coalesce.
RANK = Algebra((), ((0, 0),),
               lambda a, b: best(a + b),
               lambda a, b: best((x + y, i + j) for x, i in a for y, j in b))


def rows(sizes, scope):
    return product(*(range(sizes[v]) for v in scope))


class Plan:
    """Compile dense variable elimination to a binary +/* tape.

    Tables are indexed by tuples in the declared scope order. Omitted
    entries equal zero. Supplying distinct slots for equal factors allows
    independent replacement at each occurrence.
    """

    def __init__(self, sizes, scopes, boundary=(), order=None):
        scopes = list(map(tuple, scopes))
        boundary = tuple(boundary)
        if (not scopes or any(type(n) is not int or n < 1 for n in sizes.values())
                or set().union(*scopes) != sizes.keys() or not set(boundary) <= sizes.keys()
                or any(len(s) != len(set(s)) for s in [*scopes, boundary])):
            raise ValueError("invalid scope or domain")
        hidden = [v for v in sizes if v not in boundary]
        if order is not None:
            order = list(order)
            if len(order) != len(hidden) or set(order) != set(hidden):
                raise ValueError("order must eliminate precisely the hidden wires")

        self.inputs = []
        self.tape = []
        self.order = []
        self.width = 0
        address = 0
        for scope in scopes:
            table = {}
            for key in rows(sizes, scope):
                table[key] = address
                address += 1
            self.inputs.append(table)

        def emit(op, left, right):
            self.tape.append((op, left, right))
            return address + len(self.tape) - 1

        active = list(zip(scopes, self.inputs))

        def joint(v):
            return set().union(*(s for s, _ in active if v in s))

        while True:
            if hidden:
                # Minimize the next bucket's dense volume, breaking ties
                # in declaration order. This is a heuristic for total cost.
                v = (order[len(self.order)] if order is not None else
                     min(hidden, key=lambda x: prod(sizes[y] for y in joint(x))))
                neighbours = joint(v)
                keep = tuple(x for x in sizes if x != v and x in neighbours)
                bucket = [(s, t) for s, t in active if v in s]
                active = [(s, t) for s, t in active if v not in s]
                scope = (*keep, v)
                hidden.remove(v)
                self.order.append(v)
            else:
                bucket, keep, scope = active, boundary, boundary
            out = {}
            self.width = max(self.width, prod(sizes[x] for x in scope))
            for row in rows(sizes, scope):
                assignment = dict(zip(scope, row))
                terms = (t[tuple(assignment[x] for x in s)] for s, t in bucket)
                value = next(terms)
                for other in terms:
                    value = emit("*", value, other)
                key = row[:len(keep)]
                out[key] = emit("+", out[key], value) if key in out else value
            if scope == keep:
                self.output = out
                break
            active.append((keep, out))

    def _forward(self, tables, algebra):
        if len(tables) != len(self.inputs):
            raise ValueError("wrong number of tables")
        values = []
        for data, slots in zip(tables, self.inputs):
            if not data.keys() <= slots.keys():
                raise ValueError("row outside factor domain")
            values.extend(data.get(k, algebra.zero) for k in slots)
        for op, a, b in self.tape:
            f = algebra.plus if op == "+" else algebra.times
            values.append(f(values[a], values[b]))
        return values

    def run(self, tables, algebra):
        values = self._forward(tables, algebra)
        return {k: values[i] for k, i in self.output.items()}

    def contexts(self, tables, algebra, outside):
        """Pull an arbitrary boundary test back to all individual factors."""
        if not outside.keys() <= self.output.keys():
            raise ValueError("test outside boundary")
        values = self._forward(tables, algebra)
        adj = [algebra.zero] * len(values)
        for k, c in outside.items():
            i = self.output[k]
            adj[i] = algebra.plus(adj[i], c)
        for j, (op, a, b) in enumerate(reversed(self.tape), 1):
            c = adj[-j]
            for x, y in ((a, b), (b, a)):
                term = c if op == "+" else algebra.times(c, values[y])
                adj[x] = algebra.plus(adj[x], term)
        return [{k: adj[i] for k, i in t.items()} for t in self.inputs]


def pair(table, context, algebra):
    """Close an open table with a test, or insert a replacement factor."""
    result = algebra.zero
    for key in table.keys() & context.keys():
        result = algebra.plus(result, algebra.times(table[key], context[key]))
    return result


# A shared trit a branches to b and (a,d,f). Both applications expose f.
# Inference observes c and e. In the market c and e are buyers.
SIZES = dict(a=3, b=2, c=2, d=2, e=2, f=2)
SCOPES = ("a", "b", "c", "d", "e", "ab", "bc", "de", "adf")


def unary(*values):
    return {(i,): v for i, v in enumerate(values)}


def parity():
    # Integer likelihood numerators. a and d are independent. A detector
    # reports whether a == 1, then a second sensor reads that detector.
    # The other branch measures d directly. Observe c=1 and e=0.
    return [unary(2, 3, 1), unary(1, 1), unary(0, 1), unary(3, 1), unary(1, 0),
            {(a, b): 4 if (a == 1) == b else 1 for a, b in rows(SIZES, "ab")},
            {(b, c): 3 if b == c else 1 for b, c in rows(SIZES, "bc")},
            {(d, e): 5 if d == e else 1 for d, e in rows(SIZES, "de")},
            {(a, d, (a == 1) ^ d): 1 for a, d in rows(SIZES, "ad")}]


def market(prices=(3, 10, 2, -11, 1, -6)):
    # resource_plan.workshop. Idle is always free. The first seller's
    # second technology needs no permit. f records exact permit use.
    p, q, r, s, t, u = prices
    unary_costs = [(0, p, q), (0, r), (0, s), (0, t), (0, u)]
    terms = []
    for i, costs in enumerate(unary_costs):
        # Mixed-radix global priority, assigned once per owner.
        terms.append(unary(*[() if cost is None else ((cost, j << (4-i)),)
                             for j, cost in enumerate(costs)]))
    equal = {(0, 0): RANK.one, (1, 1): RANK.one}
    return terms + [
        {(a, int(a != 0)): RANK.one for a in range(3)}, equal, equal,
        {(a, d, (a == 1) + d): RANK.one
         for a, d in rows(SIZES, "ad") if (a == 1) + d <= 1}]


def decode(ranked):
    return [(cost, (rank >> 4, *(rank >> i & 1 for i in (3, 2, 1, 0))))
            for cost, rank in ranked]


def check(plan, tables, algebra, outside, reference):
    result = plan.run(tables, algebra)
    assert result == reference
    contexts = plan.contexts(tables, algebra, outside)
    # Replacing a factor by a single basis row is an independent forward
    # computation of one coefficient, even if the old entry was absent.
    count = 0
    for i, ctx in enumerate(contexts):
        assert pair(tables[i], ctx, algebra) == pair(result, outside, algebra)
        for k, expected in ctx.items():
            changed = tables.copy()
            changed[i] = {k: algebra.one}
            assert pair(plan.run(changed, algebra), outside, algebra) == expected
            count += 1
    return contexts, count


def compose(plan, inference, auction):
    """Compare gluing open tables to compiling the entire two-site graph.

    The same three-port gate computes XOR or adds uses under a single
    permit. Its pulled-back boundary tests must also compose. Give the
    left site's actions more significant digits before combining ranks.
    """
    glue = Plan(dict(f=2, F=2, z=2), ("f", "F", "fFz"), "z")
    sizes = {**SIZES, **{k.upper(): n for k, n in SIZES.items()}, "z": 2}
    flat = Plan(sizes, (*SCOPES, *(s.upper() for s in SCOPES), "fFz"), "z")
    xor = {(x, y, x ^ y): 1 for x, y in product(range(2), repeat=2)}
    cap = {(x, y, x + y): RANK.one for x, y in product(range(2), repeat=2) if x + y <= 1}
    radix = prod(SIZES[v] for v in "abcde")

    def shift(table, n):
        return {k: tuple((cost, rank * radix**n) for cost, rank in choices)
                for k, choices in table.items()}

    allow = {(0,): RANK.one, (1,): RANK.one}
    for tables, algebra, gate, test in [(inference, SUM, xor, {(1,): 1}),
                                        (auction, RANK, cap, allow)]:
        left = [shift(t, 1) for t in tables] if algebra is RANK else tables
        opened = [plan.run(left, algebra), plan.run(tables, algebra), gate]
        whole = [*left, *tables, gate]
        assert glue.run(opened, algebra) == flat.run(whole, algebra)
        a, b, c = glue.contexts(opened, algebra, test)
        pulled = [*plan.contexts(left, algebra, a), *plan.contexts(tables, algebra, b), c]
        assert pulled == flat.contexts(whole, algebra, test)

    # Repeated squaring for identical independent sites. The two boundary
    # rows are sufficient at every stage. Exact masses and witness ranks
    # still grow in bit length with the number of sites.
    masses = plan.run(inference, SUM)
    total, bias = masses[0,] + masses[1,], masses[0,] - masses[1,]
    book = plan.run(auction, RANK)
    n = 1
    while n < 64:
        masses = glue.run([masses, masses, xor], SUM)
        book = glue.run([shift(book, n), book, cap], RANK)
        n *= 2
        assert masses[0,] + masses[1,] == total**n
        assert masses[0,] - masses[1,] == bias**n
        # One permit, n tied best routes. Lexicographic order prefers idle
        # in every earlier position. 11100 in local ranks equals 28.
        assert pair(book, allow, RANK) == ((-6, 28), (-6, 28 * radix))
    return dict(sites=n, total_mass_bits=(total**n).bit_length(),
                top_two_cost_rank=pair(book, allow, RANK))


def main():
    plan = Plan(SIZES, SCOPES, "f")
    reverse = Plan(SIZES, SCOPES, "f", reversed(plan.order))
    inference, auction = parity(), market()

    # Direct enumeration of independent sensor flips, before conditioning.
    masses = {(0,): 0, (1,): 0}
    for a, d, i, j, k in product(range(3), range(2), range(2), range(2), range(2)):
        if ((a == 1) ^ i ^ j) == 1 and (d ^ k) == 0:
            masses[((a == 1) ^ d,)] += ((2, 3, 1)[a] * (3, 1)[d] *
                                         (4, 1)[i] * (3, 1)[j] * (5, 1)[k])

    # Exhaust all five owners, with no local pruning or tie breaking.
    def feasible(prices):
        costs = [(0, *prices[:2]), *((0, p) for p in prices[2:])]
        answers = {0: [], 1: []}
        for actions in rows(SIZES, "abcde"):
            a, b, c, d, e = actions
            permits = (a == 1) + d
            if (a != 0) == b == c and d == e and permits <= 1:
                terms = [menu[x] for menu, x in zip(costs, actions)]
                if None not in terms:
                    answers[permits].append((sum(terms), actions))
        return {k: sorted(v)[:2] for k, v in answers.items()}

    book = plan.run(auction, RANK)
    allow = {(0,): RANK.one, (1,): RANK.one}
    checks = books = 0
    for compiled in (plan, reverse):
        sensors, n = check(compiled, inference, SUM, {(1,): 1}, masses)
        bids, m = check(compiled, auction, RANK, allow, book)
        checks += n + m
        for prices in product((None, 3, 7), (7, 10), (None, 2), (-11, -10),
                              (None, 1), (-6, -5)):
            observed = compiled.run(market(prices), RANK)
            assert {k: decode(observed[k,]) for k in range(2)} == feasible(prices)
            books += 1

    # One reverse traversal suffices to answer either single edit.
    original = decode(pair(book, allow, RANK))
    withdrawn = decode(pair(unary(RANK.one, ()), bids[1], RANK))
    cheaper = decode(pair(market((3, 7, 2, -11, 1, -6))[0], bids[0], RANK))
    assert [x[0][0] for x in (original, withdrawn, cheaper)] == [-6, -5, -7]
    assert pair(unary(1, 0), sensors[2], SUM) == masses[0,]

    # Two inert edits need not be inert together. No direct trade is
    # possible until both endpoints register. A stale context would let
    # an incremental compiler wrongly skip both edits.
    missing = market((3, 10, 2, -11, None, None))
    joined = market((3, 10, 2, -11, 1, -9))
    stale = plan.contexts(missing, RANK, allow)
    before = pair(plan.run(missing, RANK), allow, RANK)
    assert all(pair(joined[i], stale[i], RANK) == before for i in (3, 4))
    after = pair(plan.run(joined, RANK), allow, RANK)
    assert before[0][0] == -6 and after[0][0] == -8

    # Break the fanout. Keep the same marginal prior at the new parity
    # input, but resample it independently of the detector. In the market,
    # let permit accounting read a different action from the raw delivery.
    split = Plan(dict(SIZES, z=3), (*SCOPES[:-1], "zdf", "z"), "f")
    wrong = split.run([*inference, inference[0]], SUM)
    bogus = decode(pair(split.run([*auction, unary(*([RANK.one]*3))], RANK), allow, RANK))
    assert wrong[1,] * sum(masses.values()) != masses[1,] * sum(wrong.values())
    assert bogus[0] == (-11, (1, 1, 1, 1, 1))  # needs two permits
    print(json.dumps(dict(order=plan.order, max_bucket_rows=plan.width,
                          gates=len(plan.tape), reversed_gates=len(reverse.tape),
                          context_checks=checks, exhaustive_book_checks=books,
                          parity_masses=list(masses.values()), split_masses=list(wrong.values()),
                          clearing=original, withdrawn=withdrawn, cheaper=cheaper,
                          two_registrations=decode(after),
                          split_infeasible=bogus[0], composed=compose(plan, inference, auction)),
                     indent=2))


if __name__ == "__main__":
    main()
