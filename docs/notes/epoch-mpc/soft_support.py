#!/usr/bin/env python3
"""Exact finite tests for smoothing, feasibility and private participation.

Run python3 -B docs/notes/epoch-mpc/soft_support.py. Synthetic cleartext
probability laws only. No sampling, private implementation or settlement.

One call at a fixed price with m funded unit buyers and s in 0..m funded
unit sellers. Every seller trades. Hide one seller's presence from all
other wallets together. Their view consists of X buyer fills (countable
even if never published), a uniform X-subset of buyers drawn without
replacement, and their own seller fills. Given X, everything else has
the same conditional law across the neighboring books. Assume padded
intake, pooled settlement and no visibility of the reserve or its reuse.

The venue can buy A lots for cash and sell D lots from inventory. Thus
-A <= X-s <= D. Put n=A+D+1, q=exp(epsilon), H(k)=sum(q**i for i<k).
If m>=n, the least possible delta for this observation is exactly

    1 / (H(floor(n/2)) + H(ceil(n/2))).

Proof for any allocation rule. Walk along a chain of single additions.
X>D is impossible at s=0 and X<=D is impossible at s=n. Iterating
P(E)<=q P'(E)+delta toward k=floor(n/2) bounds the probabilities of
these complementary events at k by delta H(k) and delta H(n-k).
They sum to one. If m<n, constant X=min(D,m) is feasible instead.

Attainment. Draw j in 0..n-1 with weights q**min(j,n-1-j) and release
X=clip(s-A+j,0,m). Before clipping, adjacent distributions have ratios
at most q on their overlap, and each loses one unit of endpoint weight.
Clipping preserves the guarantee. The reserve split affects the bias.
The bounded noise law is related to Proposition 27 of
https://doi.org/10.4230/LIPIcs.FORC.2026.16. For the different problem
of two-sided private call auctions see https://arxiv.org/abs/2002.05699.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb

from shared_cut import Plan, SCOPES, SIZES, SUM, market


def delta(p, r, q):
    """Largest directed DP violation over all events, both directions."""
    def excess(a, b):
        return sum(max(0, v - q * b.get(x, 0)) for x, v in a.items())
    return max(excess(p, r), excess(r, p))


def buyer_law(s, m, cash, stock, q):
    if m <= cash + stock:
        return {min(stock, m): F(1)}
    mass = Counter()
    span = cash + stock
    for j in range(span + 1):
        x = min(m, max(0, s - cash + j))
        mass[x] += q ** min(j, span - j)
    total = sum(mass.values())
    return {x: F(v, total) for x, v in mass.items()}


def check(m, cash, stock, q):
    n = cash + stock + 1
    normalizer = sum(q**i for k in (n//2, n-n//2) for i in range(k))
    target = F(1, normalizer) if m >= n else F(0)
    worst = 0
    for s in range(m+1):
        law = buyer_law(s, m, cash, stock, q)
        assert sum(law.values()) == 1
        assert all(0 <= x <= m and -cash <= x-s <= stock for x in law)
        # If the reserve draw is observed as well, s is recoverable.
        exposed = {(x, x-s): p for x, p in law.items()}
        if m <= 7:
            wallets = {subset: p / comb(m, x) for x, p in law.items()
                       for subset in combinations(range(m), x)}
        if s:
            d = delta(law, previous, q)
            worst = max(worst, d)
            assert delta(exposed, previous_exposed, q) == 1
            if m <= 7:
                assert delta(wallets, previous_wallets, q) == d
        previous, previous_exposed = law, exposed
        if m <= 7:
            previous_wallets = wallets
    assert worst == target
    return target


def path(m):
    # Row i has mass 1/m and can send only to columns i and i+1.
    # Conservation forces the first left flow and then every other flow.
    # There is only one feasible point for *any* regularized objective.
    def forced(alpha):
        demands = [alpha/m] + [F(1, m)]*(m-1) + [(1-alpha)/m]
        flows = []
        right = 0
        for demand in demands[:-1]:
            left = demand - right
            right = F(1, m) - left
            assert min(left, right) > 0
            flows.extend((left, right))
        assert right == demands[-1]
        return demands, flows

    a, b = forced(F(1, 4)), forced(F(3, 4))
    shift = [sum(abs(x-y) for x, y in zip(u, v))/2 for u, v in zip(a, b)]
    assert shift == [F(1, 2*m), F(1, 2)]
    return shift


def gibbs():
    """Weight each complete feasible plan by 2**(-cost), ignoring rank.

    On common support, a neighboring whole-plan cost change with spread
    B gives likelihood ratios at most 2**B. The normalizer ratio lies
    between the smallest and largest unnormalized ratios. Removing an
    action instead can remove all plans with a particular wallet fill.
    """
    plan = Plan(SIZES, SCOPES, "abcde")

    def law(price):
        terms = market((3, 10, price, -11, 1, -6))
        tables = [{key: F(2)**(-ranked[0][0]) for key, ranked in t.items()
                   if ranked} for t in terms]
        weights = plan.run(tables, SUM)
        total = sum(weights.values())
        return {k: v/total for k, v in weights.items() if v}

    base, edit, gone = law(2), law(3), law(None)
    assert base.keys() == edit.keys() and delta(base, edit, 2) == 0
    # Buyer c fills iff b participates in the selected route.
    fill = sum(v for k, v in base.items() if k[2])
    assert not any(k[2] for k in gone) and delta(base, gone, 2) == fill
    # One winner with cost 0, 1024 losers each with one slack of 20.
    # The B=0 cap preserves the winner but changes the distribution.
    def loser_mass(slack):
        return F(1024, 1024 + 2**slack)
    assert loser_mass(20) < F(1, 1000) and loser_mass(1) > F(99, 100)
    return fill, loser_mass(20), loser_mass(1)


if __name__ == "__main__":
    print("30-row path, TV on demands and flows", *path(30))
    print("buyer fill before withdrawal, loser mass before/after cap", *gibbs())
    for m in range(1, 8):
        for cash in range(m+1):
            for stock in range(m+1):
                for q in (1, F(3, 2), 2):
                    check(m, cash, stock, q)
    for r in (0, 1, 8, 18, 19):
        print("64 buyers, exp(epsilon)=2, symmetric reserve", r,
              "optimal delta", check(64, r, r, 2))
