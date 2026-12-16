"""Certify rounded state marginals using a different, implicit coupling.
Small exact-rational audit, including an independent dense expansion.
Run python3 -B scripts/epoch27/kl_coupling.py.
"""
from fractions import Fraction as R

from kl_flow import allocate, check, make_fixtures, winner

GRID = 1 << 32


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def normalize(w):
    total = sum(w)
    return [R(x, total) for x in w]


def tilt(q, target, kernel):
    """A cheap proposal. Validity of the bound does not require this choice."""
    raw = [b / dot(q, col) for b, col in zip(target, zip(*kernel))]
    return [round(4095 * t / max(raw)) for t in raw]


def certificate(q, target, kernel, v):
    """Positive fixed K, with K reciprocals and column minima known.
    Only vector-sized changing data. Return None if we cannot prove positivity.
    """
    assert len(kernel) == len(target) == len(q) == len(v) > 0
    assert all(len(row) == len(v) and min(row) > 0 and sum(row) == 1 for row in kernel)
    assert sum(q) == sum(target) == 1 and min(q) >= 0 and min(target) >= 0
    assert all(0 <= t <= 4095 for t in v) and max(v) > 0
    z = [dot(row, v) for row in kernel]
    scaled = [p / a for p, a in zip(q, z)]
    residual = [b - t*dot(scaled, col) for b, t, col in zip(target, v, zip(*kernel))]
    assert sum(residual) == 0
    if any(e*max(z) + t*min(col) < 0 for e, t, col in zip(residual, v, zip(*kernel))):
        return None
    square = [t*t for t in v]
    main = sum(p*dot(row, square)/(a*a) for p, a, row in zip(q, z, kernel))
    cross = 2*dot(v, residual)*sum(scaled)
    correction = sum(e*e*dot(q, (1/k for k in col))
                     for e, col in zip(residual, zip(*kernel)))
    return main + cross + correction - 1, z, residual


def expanded(q, target, kernel, v, cert):
    """Independent control. Materialize edges, verify marginals and direct χ²."""
    charge, z, residual = cert
    edges = [[p*(k*t/a + e) for k, t, e in zip(row, v, residual)]
             for p, row, a in zip(q, kernel, z)]
    assert min(map(min, edges)) >= 0
    assert list(map(sum, edges)) == q
    assert list(map(sum, zip(*edges))) == target
    direct = sum((f - p*k)**2 / (p*k) for p, row, flows in zip(q, kernel, edges)
                 if p for f, k in zip(flows, row))
    assert direct == charge >= 0


def compare(kernels, n):
    counts = [n] + [0]*(len(kernels[0])-1)
    reference = counts
    cost = R(0)
    ticks = 0
    widest = 0
    for weights in kernels:
        kernel = list(map(normalize, weights))
        # Original largest-remainder arithmetic determines the candidate states.
        rows = [allocate(x, row) for x, row in zip(counts, weights)]
        nxt = list(map(sum, zip(*rows)))
        q, target = normalize(counts), normalize(nxt)
        v = tilt(q, target, kernel)
        cert = certificate(q, target, kernel, v)
        if cert is None:
            return False, False, 0, False, 0
        expanded(q, target, kernel, v, cert)
        cost += cert[0]
        # Round each charge up separately, before summing the time steps.
        ticks += -((-cert[0] * GRID) // 1)
        widest = max(widest, cert[0].denominator.bit_length())
        counts = nxt
        reference = [dot(reference, col) for col in zip(*weights)]
    a, b = sorted(normalize(counts), reverse=True)[:2]
    threshold = (a-b)**2/(2*(a+b)) + (a-b)**4/(12*(a+b)**3)
    certified = cost < threshold
    rounded = ticks < (threshold * GRID) // 1
    assert not rounded or certified
    assert not certified or winner(reference) == winner(counts)
    return True, certified, cost.denominator.bit_length(), rounded, widest


def run():
    if not __debug__:
        raise RuntimeError("checks need assertions")
    fixtures = make_fixtures()
    print("units same original all_steps_valid implicit gained lost max_sum_bits grid max_step_bits")
    for n in (16, 64, 256, 1024):
        old = [check(k, n) for k in fixtures]
        new = [compare(k, n) for k in fixtures]
        same, orig = map(sum, zip(*old))
        valid, cert, bits, rounded, step_bits = zip(*new)
        gained = sum(not o and c for (_, o), c in zip(old, cert))
        lost = sum(o and not c for (_, o), c in zip(old, cert))
        print(n, same, orig, sum(valid), sum(cert), gained, lost, max(bits),
              sum(rounded), max(step_bits))


if __name__ == '__main__':
    run()
