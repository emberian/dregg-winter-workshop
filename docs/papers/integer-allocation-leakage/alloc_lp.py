#!/usr/bin/env python3
"""Exact minimax variation of the mean number of parts, Appendix B.

Only the Python standard library is needed. For each feasible partition
the solver supplies two witnesses: assignment probabilities attaining the
value, and a linear combination of the inequalities giving the same bound.
Both are checked against the original LP with rational arithmetic.

With --lean the witnesses of all optima in the table are written as two Lean
modules, whose theorems the kernel checks. This program is then only the
search for the certificates.
"""

import argparse
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from math import gcd, lcm
from pathlib import Path
import textwrap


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
    Each comes with the owners of the parts larger than one in an assignment.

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
            return {rem: ()}
        out = {}
        for j, a in enumerate(rem):
            if a >= parts[i]:
                rest = rem[:j] + (a - parts[i],) + rem[j+1:]
                for c, owners in counts(i + 1, rest).items():
                    out.setdefault(c[:j] + (c[j] + 1,) + c[j+1:], (j,) + owners)
        return out

    groups = [[j for j, a in enumerate(request) if a == t] for t in amounts]
    return dict(sorted(
        (tuple(Q(sum(c[j] for j in g), len(g)) for g in groups), owners)
        for c, owners in counts(0, request).items()
    ))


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
    return x, y


def lp_solve(parts, requests):
    """Return the program for fixed parts with its two witnesses.

    The result is the value, the probabilities of the assignments at each
    request, and the weights of the expected counts at each request. For an
    impossible request the value is None and that request takes their place.
    """
    # Column 0 is epsilon, columns 1..B are lower endpoints by amount.
    # Amounts 0 and 1 have constant counts and need no inequalities.
    n = sum(parts) + 1
    rows = []
    layout = []
    for request in requests:
        amounts = sorted(t for t in set(request) if t >= 2)
        vectors = profiles(parts, request, amounts)
        if not vectors:
            return None, request, None
        # The next columns are mixture probabilities summing to one.
        cols = range(n, n + len(vectors))
        layout.append((request, amounts, cols, list(vectors.values()), len(rows)))
        n += len(vectors)
        for sign in (1, -1):
            rows.append(({j: sign for j in cols}, sign))
        for i, t in enumerate(amounts):
            # L[t] <= sum_j p[j] v[j,i] <= L[t] + epsilon
            mean = {j: v[i] for j, v in zip(cols, vectors)}
            mean[t] = -1
            rows.append(({j: -k for j, k in mean.items()}, 0))
            rows.append(({**mean, 0: -1}, 0))
    x, y = solve(n, rows)
    rule = [[(x[j], owners) for j, owners in zip(cols, paths) if x[j]]
            for _, _, cols, paths, _ in layout]
    weights = [(request, {t: y[k+3+2*i] - y[k+2+2*i] for i, t in enumerate(amounts)})
               for request, amounts, _, _, k in layout]
    return x[0], rule, weights


def demand_vectors(r, B):
    """One demand vector for each multiset of amounts, in the order of demands r B in Lean."""
    return [x + (0,) * (r - len(x)) for x in splits(B, r, B)]


def splits(k, m, s):
    """At most m parts of size at most k with sum s, in the order of splits k m s in Lean."""
    if k == 0:
        return [()] if s == 0 else []
    return [(k,) * n + e for n in range(min(m, s // k) + 1) for e in splits(k - 1, m - n, s - n*k)]


def frontier(r, B):
    """Map the deficit d to every feasible partition and its optimum, with all witnesses."""
    requests = demand_vectors(r, B)
    witnesses = {parts: lp_solve(parts, requests) for parts in partitions(B)}
    result = {}
    for parts, (value, _, _) in witnesses.items():
        if value is not None:
            result.setdefault(B - len(parts), {})[parts] = value
    return result, witnesses


def dual_act(parts, request, weights, scale):
    """Integer weights by recipient, their offset, and the least weighted count."""
    r = len(request)
    net = [int(scale * weights.get(t, 0) / request.count(t)) for t in request]
    h = max(0, -min(net))
    w = [u + h for u in net]

    @lru_cache(maxsize=None)
    def least(i, rem):
        if i == len(parts) or parts[i] == 1:
            return sum(a*b for a, b in zip(w, rem))
        return min((w[j] + least(i + 1, rem[:j] + (a - parts[i],) + rem[j+1:])
                    for j, a in enumerate(rem) if a >= parts[i]), default=float("inf"))

    return [*request, *w, h, least(0, request)]


def lower_tokens(r, parts, witness, target):
    """The certificate that this multiset has variation at least the target."""
    value, request, weights = witness
    if value is None:
        # No assignment pays this request.
        return [1, *request, *[0]*r, 0, 1]
    active = [(x, w) for x, w in weights if any(w.values())]
    scale = lcm(*(Q(v / x.count(t)).denominator for x, w in active for t, v in w.items()))
    acts = [dual_act(parts, x, w, scale) for x, w in active]
    common = gcd(*(v for a in acts for v in a[r:]))
    acts = [a[:r] + [v // common for v in a[r:]] for a in acts]
    # Repeat the comparison that Lean makes.
    offset = len(parts) * sum(a[2*r] for a in acts)
    gain = sum(a[2*r+1] for a in acts) - offset
    mass = sum(max(0, w - a[2*r]) for a in acts for w in a[r:2*r])
    sums = {}
    for a in acts:
        for t, w in zip(a[:r], a[r:2*r]):
            sums[t] = sums.get(t, 0) + w - a[2*r]
    if any(sums.values()) or gain <= 0 or target * mass > gain:
        raise ValueError(f"dual certificate fails for {parts}")
    return [len(acts)] + [v for a in acts for v in a]


def upper_tokens(r, B, parts, witness, target):
    """The rule as tickets with a common number for each demand vector.

    Rotating the recipients with equal amounts gives them equal means.
    """
    value, rule, _ = witness
    big = [p for p in parts if p > 1]
    rows = []
    for request, law in zip(demand_vectors(r, B), rule):
        groups = [[j for j in range(r) if request[j] == t] for t in set(request)]
        turns = lcm(*map(len, groups))
        tickets = {}
        for q, owners in law:
            for k in range(turns):
                turn = {g[i]: g[(i + k) % len(g)] for g in groups for i in range(len(g))}
                path = tuple(turn[j] for j in owners)
                tickets[path] = tickets.get(path, 0) + q / turns
        rows.append((request, tickets))
    N = lcm(*(Q(q).denominator for _, t in rows for q in t.values()))
    low = {}
    high = {}
    out = []
    for request, tickets in rows:
        out.append(len(tickets))
        total = [0] * r
        for path, q in sorted(tickets.items()):
            n = int(q * N)
            out += [n, *path]
            for j in range(r):
                mine = [p for p, o in zip(big, path) if o == j]
                total[j] += n * (request[j] - sum(mine) + len(mine))
        for t, c in zip(request, total):
            low[t] = min(c, low.get(t, c))
            high[t] = max(c, high.get(t, c))
    delta = max(high[t] - low[t] for t in low)
    if Q(delta, N) != target or value != target:
        raise ValueError(f"primal certificate fails for {parts}")
    return [len(big), *(p - 1 for p in big), N, delta, *(low.get(t, 0) for t in range(B+1)), *out]


def lean_table(table, few):
    """A Lean module with one row of claims and certificates for each pair (r, B).

    One module has the rows for three recipients and one the others, so that
    they can be checked at the same time.
    """
    names, out = [], []
    for (r, B), (values, witnesses) in table.items():
        if (r == 3) != few:
            continue
        cells, codes = [], []
        for d, v in enumerate(values, start=1):
            v = Q(v)
            m = B - d
            shapes = [tuple(a + 1 for a in e) + (1,) * (m - len(e)) for e in splits(d, m, d)]
            tokens = []
            for parts in shapes:
                tokens += lower_tokens(r, parts, witnesses[parts], v)
            best = min((p for p in shapes if witnesses[p][0] == v), key=lambda p: (p[0], p))
            tokens += upper_tokens(r, B, best, witnesses[best], v)
            bits = max(tokens).bit_length()
            code = sum(t << (bits*i) for i, t in enumerate(tokens))
            cells.append(f"({v.numerator},{v.denominator})")
            codes.append(f"  ⟨{1 << bits},{len(tokens)},0x{code:x}⟩")
        if cells:
            name = f"row_{r}_{B}"
            names.append(name)
            out.append(f"def {name} : Row := ⟨{r}, {B}, [{', '.join(cells)}]⟩\n\n"
                       f"theorem {name}_checked : {name}.check [\n" + ",\n".join(codes) +
                       "] = true := by decide +kernel\n")
    listed = textwrap.fill(", ".join(names), 94, initial_indent="  ", subsequent_indent="  ")
    return LEAN % ("\n".join(out), "Three" if few else "More", listed)


LEAN_MODULES = {"DenominationsTableThree": True, "DenominationsTableMore": False}

LEAN = """import Coordination.DenominationsCertificates

/-! Written by docs/papers/integer-allocation-leakage/alloc_lp.py --lean DIR.
Each row has the claimed optima for d = 1, 2, ... as pairs (numerator, denominator). The
kernel checks one certificate for each entry. -/
namespace Coordination.Denominations.Minimax
set_option maxRecDepth 100000

%s
def rows%s : List Row := [
%s]

end Coordination.Denominations.Minimax
"""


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
                    if list(got) != sorted(seen.get(x, set())):
                        raise ValueError(f"profile mismatch: {parts} at {x}")


def checked_table():
    check_profiles()
    table = {}
    for (r, B), expected in EXPECTED.items():
        cases, witnesses = frontier(r, B)
        actual = {d: min(values.values()) for d, values in cases.items()}
        if actual != dict(enumerate(map(Q, ("0 " + expected).split()))):
            raise ValueError(f"unexpected frontier at r={r}, B={B}: {actual}")
        if (r, B) == (3, 10):
            best = [p for p, v in cases[4].items() if v == actual[4]]
            if best != [(3, 2, 2, 1, 1, 1)] or cases[4][(2, 2, 2, 2, 1, 1)] != Q(1, 2):
                raise ValueError("unexpected six-part optima")
        table[r, B] = [actual[d] for d in range(1, len(actual))], witnesses
    return table


def print_table(table, tex):
    """TeX rows omit d=0 and B=r, and bold the entries attaining the chain bound."""
    table = {key: values for key, (values, _) in table.items()}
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
    parser.add_argument("--lean", metavar="DIR", type=Path,
                        help="write the certificates as two Lean modules into DIR")
    args = parser.parse_args()
    if args.lean:
        table = checked_table()
        for name, few in LEAN_MODULES.items():
            (args.lean / f"{name}.lean").write_text(lean_table(table, few), encoding="utf8")
    else:
        print_table(checked_table(), args.tex)
