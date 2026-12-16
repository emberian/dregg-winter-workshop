#!/usr/bin/env python3
"""Can we check minimum-cost flow without transmitting vertex potentials?

Run python3 -B docs/notes/epoch-mpc/cycle_probe.py. Clear arithmetic only.
Take D[:, u->v] = e_v - e_u and c = W x. Fix the graph, W, x and full
slacks r before drawing h uniformly in ker D over a prime field. Test

    <h,r> - <W^T h,x> = 0.

Assign independent uniform coefficients to the non-forest edges. Leaf
balance determines every tree edge uniquely, so this samples all of ker D
once as the coefficients vary. Integrate r-c along the forest from one
arbitrary origin per component. The resulting potential satisfies
r-c = D^T y on every chord iff all fundamental cycle sums vanish. If any
sum is nonzero, fixing the other coefficients leaves exactly one value of
its coefficient that passes. The acceptance probability is then 1/p.

To lift to integers, enforce |sum| < p on *each* signed fundamental cycle
of r-c, e.g. via a sum of per-edge bounds on |r| + |c|. Then check r >= 0,
f >= 0, Df = b and <r,f> = 0 separately over the integers. Every other
feasible g has <c,g-f> = <r,g-f> = <r,g> >= 0. This certifies optimality,
with any tie policy left to the caller. No commitment or proof protocol.
"""
from itertools import product


P = 5


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def incidence(n, edges, h):
    result = [0] * n
    for (u, v), a in zip(edges, h, strict=True):
        result[u] -= a
        result[v] += a
    return tuple(result)


def sampler(n, edges):
    """Compile an undirected spanning forest, retaining orientation signs."""
    neighbors = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        neighbors[u].append((v, i, 1))
        neighbors[v].append((u, i, -1))
    seen, tree = set(), []
    for root in range(n):
        if root in seen:
            continue
        seen.add(root)
        queue = [root]
        for u in queue:
            for v, i, sign in neighbors[u]:
                if v not in seen:
                    seen.add(v)
                    tree.append((u, v, i, sign))
                    queue.append(v)
    used = {i for _, _, i, _ in tree}
    chords = [i for i in range(len(edges)) if i not in used]

    def complete(coefficients):
        h = [0] * len(edges)
        for i, a in zip(chords, coefficients, strict=True):
            h[i] = a
        residual = list(incidence(n, edges, h))
        for u, v, i, sign in reversed(tree):
            h[i] = -sign * residual[v]
            residual[u] += residual[v]
        return tuple(h)  # signed lift for integer cycle checks

    return len(chords), complete


def check(name, edges, W, x, b, witness, route):
    n, m = len(b), len(edges)
    rank, complete = sampler(n, edges)
    samples = [complete(z) for z in product(range(P), repeat=rank)]
    # Independent oracles. Enumerate edge assignments and vertex labels
    # directly, without using the forest or its connected components.
    kernel = {a for a in product(range(P), repeat=m)
              if all(t % P == 0 for t in incidence(n, edges, a))}
    assert len(samples) == len(kernel)
    assert {tuple(t % P for t in h) for h in samples} == kernel
    gradients = {tuple((y[v] - y[u]) % P for u, v in edges)
                 for y in product(range(P), repeat=n)}
    c = tuple(dot(row, x) for row in W)
    flows = [f for f in product(range(2), repeat=m) if incidence(n, edges, f) == b]
    optimum = min(dot(c, f) for f in flows)
    assert route in flows and dot(witness, route) == 0 and min(witness) >= 0

    # The tested scalar uses only W^T h, x and the original r.
    tests = [(h, dot(tuple(dot(col, h) for col in zip(*W, strict=True)), x))
             for h in samples]

    def rejects(r):
        return sum((dot(h, r) - rhs) % P != 0 for h, rhs in tests)

    miss = len(samples) // P
    bad = tight = 0
    for r in product(range(P), repeat=m):
        delta = tuple(a - cost for a, cost in zip(r, c, strict=True))
        if tuple(t % P for t in delta) not in gradients:
            bad += 1
            assert rejects(r) == len(samples) - miss
            continue
        assert rejects(r) == 0
        # All unit chord assignments occur in samples. Checking every lift
        # here is an oracle for integer consistency, outside the field test.
        if all(dot(delta, h) == 0 for h in samples):
            for f in flows:
                if dot(r, f) == 0:
                    tight += 1
                    assert dot(c, f) == optimum
    assert all(dot(witness, h) == rhs for h, rhs in tests)
    assert tight and dot(c, route) == optimum
    print(f"{name}: {bad} non-gradients, each rejected {len(samples)-miss}/{len(samples)}"
          f" times. Field gradients = {len(gradients)}. Tight integer pairs = {tight}.")
    return rejects


def main():
    # Three parallel edges minimize negative logits. Here sum(h) = 0.
    head = ((0, 1),) * 3
    rejects = check("head", head, ((-1, 0), (0, 0), (-1, 1)), (1, 2),
                    (-1, 1), (0, 1, 2), (1, 0, 0))
    clipped = tuple(min(t, 1) for t in (0, 1, 2))
    assert rejects(clipped) == 20  # authenticate full slacks before clipping

    # One resource, two production / sale routes costing -1 and 0.
    # This DAG has no directed cycle, but (1,1,-1,-1) is a circulation.
    diamond = ((0, 1), (1, 3), (0, 2), (2, 3))
    demand = (-1, 0, 0, 1)
    rejects = check("diamond", diamond, ((1, 0), (0, -1), (2, 0), (0, -1)),
                    (1, 2), demand, (0, 0, 1, 0), (1, 1, 0, 0))
    assert rejects((0, 0, 0, 0)) == 4  # falsely declares both routes tight

    # Two independent choices, a bridge pointing toward the forest root
    # and an isolated vertex. The bridge takes zero in every circulation.
    check("disconnected", ((1, 0), (1, 2), (1, 2), (4, 3), (4, 3)),
          ((1,), (0,), (1,), (1,), (-1,)), (1,), (1, -2, 1, 1, -1, 0),
          (0, 0, 1, 2, 0), (1, 1, 0, 0, 1))

    # Each cost fits the centered interval. The route difference does not.
    costs = (1, 1, -1, -2)
    assert all(2 * abs(cost) < P for cost in costs)
    expensive, cheap = (1, 1, 0, 0), (0, 0, 1, 1)
    assert incidence(4, diamond, expensive) == incidence(4, diamond, cheap) == demand
    assert dot(costs, expensive) - dot(costs, cheap) == P
    _, complete = sampler(4, diamond)
    assert all(dot(complete((a,)), costs) % P == 0 for a in range(P))
    print("Clipped head rejected 20/25. Wrapped diamond with zero slacks passed"
          " 5/5 even for cost 2 instead of -3.")


if __name__ == "__main__":
    main()
