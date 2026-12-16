"""Synthetic signed Walsh/GroupSort trajectories with exact dyadic references.

Integer-only oracle. At a layer all four Walsh numerators have equal parity.
Round the larger of a pair up and the smaller down. This preserves its sum.
No model weights, secret values, training or cryptographic authentication.
"""
import json
from itertools import product
from random import Random


def walsh(v):
    a, b, c, d = v
    return a+b+c+d, a-b+c-d, a+b-c-d, a-b-c+d


def norm(x):
    return sum(i*i for i in x)


def winner(x):
    return max(range(len(x)), key=x.__getitem__)


def depth_run(x, layers):
    """Truth has denominator 2**layer. The candidate always stays integral."""
    y = x
    d, initial, spills, paid4, actual4 = 1, norm(x), 0, 0, 0
    for indices, signs in layers:
        xx, yy = [], []
        before = norm(y)
        defect4 = 0
        for i in range(0, len(x), 4):
            tile = list(zip(indices[i:i+4], signs[i:i+4]))
            u = walsh([x[j]*s for j, s in tile])
            v = walsh([y[j]*s for j, s in tile])
            for k in (0, 2):
                xx.extend(sorted(u[k:k+2], reverse=True))
                a, b = v[k:k+2]
                hi, lo = (max(a,b)+1)//2, min(a,b)//2
                assert 2*(hi+lo) == a+b and 2*hi >= max(a,b)
                defect4 += 2*(2*hi-a)*(2*hi-b)
                # Twice the rounded pair minus a declared outward step.
                # Check the pre-round witness via inequalities, never by
                # accepting the quantizer's private choice of the larger input.
                t = a % 2
                assert 2*hi-t >= a and 2*hi-t >= b
                paid4 += 4*t*(hi-lo)-2*t*t
                actual4 += 2*(2*hi-t-a)*(2*hi-t-b)
                spills += t
                yy.extend((hi, lo))
        x, y, d = xx, yy, d*2
        assert norm(x) == initial*d*d
        assert 4*(norm(y)-before) == defect4
        assert 4*(norm(y)-initial) == paid4+actual4
        assert actual4 == 0
        assert sum(a*b for a,b in zip(x,y)) >= initial*d
        assert sum((a-d*b)**2 for a,b in zip(x,y)) <= d*d*(norm(y)-initial)
    gap = norm(y)-initial
    # Only this single global equality is needed once local sums, both
    # inequalities, parities and all the wiring have been established.
    assert 4*gap == paid4
    a, b = sorted(y, reverse=True)[:2]
    margin2 = (a-b)**2
    answer_ok = winner(x) == winner(y)
    tight = margin2 > 2*gap
    # With zero pre-round excess the only discrepancy is the declared
    # transport. Squared distance <= L * sum_t ||eta_t||^2 = L*spills/2.
    separate = margin2 > len(layers)*spills
    assert 2*sum((a-d*b)**2 for a,b in zip(x,y)) <= len(layers)*spills*d*d
    assert not (tight or separate) or answer_ok
    return (tight, margin2 > 2*len(layers)*gap, answer_ok, bool(spills), gap,
            separate, winner(x))


def run():
    if not __debug__:
        raise RuntimeError("checks need assertions")
    # Check mixed signs and all small valid relaxations, including
    # candidates where both outputs move *away* from the ordered pair.
    cases = 0
    for a,b,x,y,e in product(range(-4,5), range(-4,5), range(-4,5), range(-4,5), range(5)):
        u = max(0, a-b)+e
        v = u-(a-b)
        h, l = b+u, a-u
        assert h*h+l*l-a*a-b*b == 2*u*v
        assert h*max(x,y)+l*min(x,y) >= a*x+b*y
        cases += 1
    # Dropping one lower bound would let an unsorted output keep energy.
    assert norm((1, 0)) == norm((0, 1)) and winner((1, 0)) != winner((0, 1))
    # Numerators 5 and 1 should produce (3,0). (4,-1) has the right sum
    # and also meets both inequalities, yet leaves a positive excess.
    a, b, t = 5, 1, 1
    for h, l, expected in [(3, 0, 0), (4, -1, 24)]:
        assert 2*(h+l) == a+b and 2*h-t >= max(a,b)
        extra = 4*norm((h,l)) - norm((a,b)) - (4*t*(h-l)-2*t*t)
        assert extra == expected == 2*(2*h-t-a)*(2*h-t-b)
    rng = Random(5016)
    width, depth = 128, 64
    layers = [(rng.sample(range(width), width), rng.choices((-1, 1), k=width))
              for _ in range(depth)]
    # Keep the real input fixed and let the integer candidate use more
    # fractional bits. Positive rescaling commutes with this reference.
    inputs = [[rng.randint(-511,511) for _ in range(width)] for _ in range(128)]
    results, ids = [], None
    for precision in (0, 1, 2, 3, 4, 5, 6, 8):
        samples = [depth_run([t << precision for t in x], layers) for x in inputs]
        reference = [s[-1] for s in samples]
        if ids is None:
            ids = reference
        assert reference == ids
        certified, loose, stable, rounded, gap, separate = map(sum, zip(*(s[:-1] for s in samples)))
        results.append(dict(fractional_bits=precision, examples=len(samples), certified=certified,
                            depth_bound=loose, same_greedy_id=stable, rounded=rounded,
                            sum_excess=gap, separated=separate))
    print(json.dumps(dict(pair_cases=cases, seed=5016, width=width, depth=depth,
                          results=results), indent=2))


if __name__ == "__main__":
    run()
