#!/usr/bin/env python3
"""Exact minimax variation of the mean number of parts, Appendix B.

Only the Python standard library is needed. For each feasible partition
the solver supplies two witnesses: assignment probabilities attaining the
value, and a linear combination of the inequalities giving the same bound.
Both are checked against the original LP with rational arithmetic.
"""

import argparse
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache


def partitions(n, largest=None):
    """Nonincreasing positive parts with sum n."""
    if n == 0:
        yield ()
        return
    for a in range(n if largest is None else min(largest, n), 0, -1):
        for tail in partitions(n - a, a):
            yield (a,) + tail


def profiles(parts, request, amounts):
    """All attainable vectors of mean counts within equal-amount groups.

    We can average a routing rule over simultaneous permutations of demands
    and labels. Each new mean difference averages old differences at fixed
    amount, so its magnitude cannot exceed the old maximum. Conversely,
    each profile is realized by randomizing one assignment uniformly within
    the groups and relabeling for any permutation of this sorted request.
    """
    @lru_cache(maxsize=None)
    def counts(i, rem):
        # Once only ones remain, all remaining counts are forced. The
        # remaining sum equals the sum of unused parts throughout.
        if i == len(parts) or parts[i] == 1:
            return {rem}
        out = set()
        for j, a in enumerate(rem):
            if a >= parts[i]:
                rest = rem[:j] + (a - parts[i],) + rem[j+1:]
                for c in counts(i + 1, rest):
                    out.add(c[:j] + (c[j] + 1,) + c[j+1:])
        return out

    groups = [[j for j, a in enumerate(request) if a == t] for t in amounts]
    return sorted({
        tuple(Q(sum(c[j] for j in g), len(g)) for g in groups)
        for c in counts(0, request)
    })


def certify(n, rows, x, y):
    """Check x,y >= 0, Ax <= b, yA >= -e_0, by = -x_0."""
    if len(x) != n or len(y) != len(rows) or min(x + y) < 0:
        raise ValueError("invalid witness dimensions or sign")
    dual = [0] * n
    bound = 0
    for (a, b), w in zip(rows, y):
        if sum(k * x[j] for j, k in a.items()) > b:
            raise ValueError("infeasible primal witness")
        for j, k in a.items():
            dual[j] += w * k
        bound += w * b
    dual[0] += 1
    if min(dual) < 0 or bound != -x[0]:
        raise ValueError("dual witness does not certify this optimum")


def solve(n, rows):
    """Minimize x[0] over Ax <= b, x >= 0 by rational dual simplex.

    Write each row as (A | I) x = b with slack variables numbered from n.
    The objective equation starts as z + x[0] = 0, already dual feasible.
    The smallest-index choices in the two pivot rules are Bland's rule.
    """
    basis = list(range(n, n + len(rows)))
    tab = [{**a, s: 1} for s, (a, _) in zip(basis, rows)]
    tab.append({0: 1})
    rhs = [b for _, b in rows] + [0]
    while True:
        bad = [(s, i) for i, s in enumerate(basis) if rhs[i] < 0]
        if not bad:
            break
        _, i = min(bad)
        _, j = min((Q(tab[-1].get(k, 0), -v), k)
                   for k, v in tab[i].items() if v < 0)
        pivot = tab[i][j]
        tab[i] = {k: Q(v, pivot) for k, v in tab[i].items()}
        rhs[i] = Q(rhs[i], pivot)
        for h, row in enumerate(tab):
            if h == i or j not in row:
                continue
            scale = row[j]
            rhs[h] -= scale * rhs[i]
            for k, v in tab[i].items():
                row[k] = row.get(k, 0) - scale * v
                if not row[k]:
                    del row[k]
        basis[i] = j

    values = dict(zip(basis, rhs[:-1]))
    x = [values.get(j, 0) for j in range(n)]
    y = [tab[-1].get(n + i, 0) for i in range(len(rows))]
    certify(n, rows, x, y)
    return x[0]


def lp_value(parts, requests):
    """Return the optimum for fixed parts or None for an impossible request."""
    # Column 0 is epsilon, columns 1..B are lower endpoints by amount.
    # Amounts 0 and 1 have constant counts and need no inequalities.
    n = sum(parts) + 1
    rows = []
    for request in requests:
        amounts = sorted(t for t in set(request) if t >= 2)
        vectors = profiles(parts, request, amounts)
        if not vectors:
            return None
        # The next columns are mixture probabilities summing to one.
        cols = range(n, n + len(vectors))
        n += len(vectors)
        for sign in (1, -1):
            rows.append(({j: sign for j in cols}, sign))
        for i, t in enumerate(amounts):
            # L[t] <= sum_j p[j] v[j,i] <= L[t] + epsilon
            mean = {j: v[i] for j, v in zip(cols, vectors)}
            mean[t] = -1
            rows.append(({j: -k for j, k in mean.items()}, 0))
            rows.append(({**mean, 0: -1}, 0))
    return solve(n, rows)


def frontier(r, B):
    """Map the deficit d to every feasible partition and its optimum."""
    all_parts = list(partitions(B))
    requests = [x + (0,) * (r - len(x)) for x in all_parts if len(x) <= r]
    result = {}
    for parts in all_parts:
        value = lp_value(parts, requests)
        if value is not None:
            result.setdefault(B - len(parts), {})[parts] = value
    return result


# Expected mean optima for d = 1, 2, ... up to the largest feasible d.
# For each row we also check d = 0 and the infeasibility of every larger d.
EXPECTED = {
    (3, 3): "",
    (3, 4): "1/2",
    (3, 5): "1/4",
    (3, 6): "1/6 1/2",
    (3, 7): "1/8 1/4 1/2",
    (3, 8): "1/10 1/5 1/2",
    (3, 9): "1/12 1/6 1/4 1/2",
    (3, 10): "1/14 1/7 3/14 2/7 1/2",
    (3, 11): "1/16 1/8 3/16 1/4 1/2 1/2",
    (3, 12): "1/18 1/9 1/6 2/9 5/18 1/2",
    (3, 13): "1/20 1/10 3/20 1/5 1/4 3/10 1/2",
    (4, 5): "1/2",
    (4, 6): "1/2",
    (4, 7): "1/4 1/2",
    (4, 8): "1/4 1/2",
    (4, 9): "1/6 1/3 1/2",
    (4, 10): "1/6 1/3 1/2 2/3",
    (4, 11): "1/8 1/4 3/8 1/2",
    (4, 12): "1/8 1/4 3/8 1/2 5/8",
    (5, 6): "2/3",
    (5, 7): "1/2",
    (5, 8): "1/2 1",
    (5, 9): "2/7 4/7",
    (5, 10): "1/4 1/2 1",
    (5, 11): "1/4 1/2 3/4 1",
    (6, 10): "1/2 1",
}


def check_profiles():
    """Cross-check the reduction against labeled assignments on small instances."""
    for r in (3, 4):
        for B in range(r, 8):
            for parts in partitions(B):
                seen = {}
                for owners in product(range(r), repeat=len(parts)):
                    x = [0] * r
                    for j, part in zip(owners, parts):
                        x[j] += part
                    amounts = sorted(set(x) - {0, 1})
                    profile = tuple(Q(sum(x[j] == t for j in owners), x.count(t))
                                    for t in amounts)
                    seen.setdefault(tuple(sorted(x, reverse=True)), set()).add(profile)
                for xs in partitions(B):
                    if len(xs) > r:
                        continue
                    x = xs + (0,) * (r - len(xs))
                    got = profiles(parts, x, sorted(set(x) - {0, 1}))
                    if got != sorted(seen.get(x, set())):
                        raise ValueError(f"profile mismatch: {parts} at {x}")


def checked_table():
    check_profiles()
    table = {}
    for (r, B), expected in EXPECTED.items():
        cases = frontier(r, B)
        actual = {d: min(values.values()) for d, values in cases.items()}
        if actual != dict(enumerate(map(Q, ("0 " + expected).split()))):
            raise ValueError(f"unexpected frontier at r={r}, B={B}: {actual}")
        if (r, B) == (3, 10):
            best = [p for p, v in cases[4].items() if v == actual[4]]
            if best != [(3, 2, 2, 1, 1, 1)] or cases[4][(2, 2, 2, 2, 1, 1)] != Q(1, 2):
                raise ValueError("unexpected six-part optima")
        table[r, B] = [actual[d] for d in range(1, len(actual))]
    return table


def print_table(table, tex):
    """TeX rows omit d=0 and B=r, and bold the entries attaining the chain bound."""
    width = max(map(len, table.values()))
    if not tex:
        print("r B | optima for d = 1, 2, ... (d = 0 gives 0 throughout)")
    previous = None
    for (r, B), values in table.items():
        if not tex:
            print(r, B, "|", *values)
            continue
        if B == r:
            continue
        k, T = r - 2, B - r
        n = (T + k - 1) // k
        if previous is not None and previous != r:
            print(r"\addlinespace[3pt]")
        row = [str(r) if previous != r else "", str(B), str(n)]
        for d, v in enumerate(values, start=1):
            bound = Q(d, 2*n)
            first = T % k == 0 and 2*d <= T
            second = r % 2 == 0 and (T+1) % k == 0 and 2*d <= T+1
            if v < bound or ((first or second) and v != bound):
                raise ValueError(f"discrepancy at r={r}, B={B}, d={d}")
            cell = r"\mathbf{%s}" % v if v == bound else str(v)
            row.append("$" + cell + "$")
        print(" & ".join(row + [""] * (width - len(values))) + r" \\")
        previous = r



if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tex", action="store_true", help="emit the table body for Appendix B")
    args = parser.parse_args()
    print_table(checked_table(), args.tex)
