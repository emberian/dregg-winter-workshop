"""One committed choice versus inspecting every alternative from one snapshot.

Independent finite checks. SciPy is used only for the numerical LP comparison.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import isclose


def laws(edges):
    # A world assigns one winning endpoint to each offer.
    return list(product(*edges))


def optimize(n, edges):
    from scipy.optimize import linprog

    def minimax(gains, equalities):
        rows = [list(row) + [-1] for row in gains]
        width = len(rows[0]) - 1
        lhs = [[1]*width+[0]] + [list(row)+[0] for row in equalities]
        result = linprog([0]*width+[1], A_ub=rows, b_ub=[0]*len(rows),
                         A_eq=lhs, b_eq=[1]+[0.5]*len(equalities))
        assert result.success
        return result.fun

    worlds = laws(edges)
    fair = [[int(w[i] == edge[0]) for w in worlds] for i, edge in enumerate(edges)]
    single = [[int(v in w) for w in worlds] for v in range(n)]
    best = minimax(single, fair)
    # A binary preference containing a whole edge already wins with certainty.
    indep = [set(xs) for k in range(1, n+1) for xs in combinations(range(n), k)
             if not any(a in xs and b in xs for a, b in edges)]
    any_goal = minimax([[int(not goal.isdisjoint(w)) for w in worlds] for goal in indep], fair)
    # Independent fractional colouring LP. One variable per independent set.
    result = linprog([1]*len(indep), A_ub=[[-int(v in s) for s in indep]
                     for v in range(n)], b_ub=[-1]*n)
    assert result.success
    chi = result.fun
    assert isclose(best, 1 - 1/chi, abs_tol=1e-8)
    partitions = [{i for i in range(n) if bits >> i & 1} for bits in range(1 << n)]
    splits = [s for s in partitions if all((a in s) != (b in s) for a, b in edges)]
    assert isclose(best, .5) == bool(splits)
    assert isclose(any_goal, .5) == any(len(s)*(n-len(s)) == len(edges) for s in splits)
    return tuple(Q(x).limit_denominator(10000) for x in (chi, best, any_goal))


def representatives(n):
    edges = tuple(combinations(range(n), 2))
    seen = set()
    for k in range(1, len(edges)+1):
        for es in combinations(edges, k):
            if len(set().union(*es)) != n or es in seen:
                continue
            for perm in permutations(range(n)):
                seen.add(tuple(sorted(tuple(sorted((perm[a], perm[b]))) for a, b in es)))
            yield es


def independent_cover(n, edges, bags):
    """Exact constructive check from an equal-coverage family of independent sets."""
    sizes = {sum(v in bag for bag in bags) for v in range(n)}
    assert len(sizes) == 1
    ceiling = 1-Q(sizes.pop(), len(bags))
    def select(e, bag, bit):
        a, b = e
        assert not (a in bag and b in bag)
        return b if a in bag else a if b in bag else e[bit]
    worlds = [tuple(select(e, bag, bit) for e in edges) for bag in bags for bit in (0, 1)]
    for j, (a, _) in enumerate(edges):
        assert sum(w[j] == a for w in worlds)*2 == len(worlds)
    observed = max(Q(sum(v in w for w in worlds), len(worlds)) for v in range(n))
    assert observed <= ceiling
    return observed


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("checks need assertions")
    for n in (3, 5, 7, 9, 11):
        cycle = [(v, (v+1) % n) for v in range(n)]
        bags = [{(i+2*j) % n for j in range(n//2)} for i in range(n)]
        p = independent_cover(n, cycle, bags)
        assert p == Q(n+1, 2*n)
        print(f"C{n} exact single-target optimum {p}")
    # Adding vertex 5 next to 0 makes three bags eligible for 5. Keep it
    # in just two to match its neighbour. The embedded pentagon still
    # forces some target to be seen at least three fifths of the time.
    pendant = [(i, (i+1) % 5) for i in range(5)] + [(0, 5)]
    bags = [{i, (i+2) % 5} for i in range(5)]
    for bag in bags:
        if 0 not in bag:
            bag.add(5)
    assert [sum(v in bag for bag in bags) for v in range(6)] == [2]*5 + [3]
    next(bag for bag in bags if 5 in bag).remove(5)
    assert independent_cover(6, pendant, bags) == Q(3, 5)
    assert optimize(6, pendant)[:2] == (Q(5, 2), Q(3, 5))
    print("C5 plus pendant, equalized bags and direct LP agree at 3/5")
    count = 0
    for n in range(2, 6):
        for es in representatives(n):
            result = optimize(n, es)
            count += 1
            if n <= 4 or (n == 5 and len(es) == 5 and all(sum(i in e for e in es) == 2 for i in range(n))):
                print(" ".join(f"{a}{b}" for a,b in es), "chi_f, single, any:",
                      *(str(q) for q in result))
    print(count, "isomorphism classes without isolated vertices passed")
