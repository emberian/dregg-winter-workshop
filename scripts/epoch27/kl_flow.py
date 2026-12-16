"""Decision certificates for rounded probability flows, using exact ratios.

Each pair (num, den) denotes exp(N * KL). No logarithms or floats are needed.
Model checking here assumes trusted weights and exact integer arithmetic.
"""
from math import prod
from random import Random


def winner(x):
    return max(range(len(x)), key=x.__getitem__)


def divergence(counts, weights):
    """Counts sum to N. Weights are unnormalised reference masses."""
    n, m = sum(counts), sum(weights)
    assert n >= 0 and m > 0 and len(counts) == len(weights)
    assert all(c >= 0 and w >= 0 and (not c or w) for c, w in zip(counts, weights))
    return (prod((c*m)**c for c in counts),
            prod((w*n)**c for c, w in zip(counts, weights)))


def tie_cost(q):
    a, b = sorted(q, reverse=True)[:2]
    return (2*a)**a * (2*b)**b, (a+b)**(a+b)


def allocate(n, weights):
    """Largest remainder at each source. Break exact ties by index."""
    m = sum(weights)
    row = [n*w//m for w in weights]
    ranks = sorted(range(len(row)), key=lambda j: -(n*weights[j] % m))
    for j in ranks[:n-sum(row)]:
        row[j] += 1
    assert sum(row) == n
    return row


def check(kernels, n):
    # Reference distribution p has an implicit common denominator.
    # q is the candidate distribution times n. Both start at state 0.
    p = [1] + [0]*(len(kernels[0])-1)
    q = [n*x for x in p]
    cost_num, cost_den = 1, 1
    for kernel in kernels:
        size = len(q)
        assert len(kernel) == size and all(len(row) == size for row in kernel)
        assert len(set(map(sum, kernel))) == 1
        flows = [allocate(v, row) for v, row in zip(q, kernel)]
        for mass, flow, row in zip(q, flows, kernel):
            assert sum(flow) == mass
            a, b = divergence(flow, row)
            assert a >= b > 0
            cost_num *= a
            cost_den *= b
        q = list(map(sum, zip(*flows)))
        assert sum(q) == n
        # Independent oracle only. The certificate uses q, flows and kernels.
        p = [sum(x*w for x, w in zip(p, col)) for col in zip(*kernel)]
        a, b = divergence(q, p)
        assert a*cost_den <= b*cost_num
    a, b = tie_cost(q)
    certified = cost_num*b < cost_den*a
    agrees = winner(p) == winner(q)
    assert not certified or agrees
    return int(agrees), int(certified)


def make_fixtures():
    rng = Random(5016)
    def row():
        points = [0, *sorted(rng.sample(range(1, 32), 3)), 32]
        return [b-a for a, b in zip(points, points[1:])]
    return [[[row() for _ in range(4)] for _ in range(8)] for _ in range(128)]


def run():
    if not __debug__:
        raise RuntimeError("checks need assertions")
    # Equality is unsafe. Reference tie goes to 0 and the candidate picks 1.
    u, v = divergence([3, 5], [1, 1])
    a, b = tie_cost([3, 5])
    assert u*b == a*v and winner([3, 5]) != winner([1, 1])
    # A finite cross-check of the closest-rival formula, including zeros.
    cases = 0
    triples = [(i, j, 12-i-j) for i in range(13) for j in range(13-i)]
    for candidate in triples:
        a, b = tie_cost(candidate)
        for ref in triples:
            if winner(candidate) == winner(ref) or any(c and not w for c, w in zip(candidate, ref)):
                continue
            u, v = divergence(candidate, ref)
            assert u*b >= a*v
            cases += 1
    print("finite differing-winner pairs", cases)
    fixtures = make_fixtures()
    print("units  same_winner  certified  total")
    for n in (16, 64, 256, 1024):
        same, cert = map(sum, zip(*(check(k, n) for k in fixtures)))
        print(n, same, cert, len(fixtures))


if __name__ == "__main__":
    run()
