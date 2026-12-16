"""Exact 32-head arithmetic control for docs/notes/syndropil/head-flux.md."""
import json
from itertools import combinations
from random import Random


HEADS, READ, SEGMENTS, DEPTH = 32, 4, 8, 8
C, S, N = 399, 40, 401
SEED = 6234


def energy(x):
    return sum(a*a for a in x)


def walsh(x, tile):
    a, b, c, d, e, f, g, h = (s*x[i] for i, s in tile)
    return (a+b+c+d, e+f+g+h, a-b+c-d, e-f+g-h,
            a+b-c-d, e+f-g-h, a-b-c+d, e-f-g+h)


def pairs(seam):
    return [(k, READ*(seam+1)+k) for k in range(READ)]


def mixer(v, seam, rotation):
    """Numerators over N. One port in each of the eight touched heads."""
    c, s = rotation
    out = [[a*N for a in h] for h in v]
    for i, j in pairs(seam):
        a, b = v[i][0], v[j][0]
        out[i][0], out[j][0] = c*a-s*b, s*a+c*b
    return out


def weights(pair, mode, rotation):
    """Nonnegative block weights, all with the same integer denominator."""
    c, s = rotation
    a = [int(k in pair) for k in range(HEADS)]
    den = 1
    rows = [(den, a)]
    for t in reversed(range(SEGMENTS-1)):
        new_den = {"cone": 1, "exact": den*N*N, "fixed": 256}[mode]
        row = [z*(new_den//den) for z in a]
        for i, j in pairs(t):
            x, y = a[i], a[j]
            if mode == "cone":
                row[i] = row[j] = max(x, y)
                continue
            u = c*c*x+s*s*y
            v = s*s*x+c*c*y
            w = c*s*abs(x-y)
            scale = den*N*N
            row[i] = max(row[i], ((u+w)*new_den+scale-1)//scale)
            row[j] = max(row[j], ((v+w)*new_den+scale-1)//scale)
            # Bypass axes, diagonal and determinant tests on the ports.
            assert row[i]*den >= x*new_den and row[j]*den >= y*new_den
            p, q = row[i]*scale-u*new_den, row[j]*scale-v*new_den
            assert min(p, q) >= 0 and p*q >= (w*new_den)**2
        den, a = new_den, row
        rows.append((den, a))
    return den, [z*(den//d) for d, row in reversed(rows) for z in row]


def trajectory(data, layers, precision, rotation, meters):
    """x/dx exact reference. y/dy candidate. Charges in units of 1/N² ticks²."""
    x = y = [[v << precision for v in row] for row in data]
    dx = dy = 1
    charges = []
    for t, segment in enumerate(layers):
        if t:
            x, y = mixer(x, t-1, rotation), mixer(y, t-1, rotation)
            dx, dy = dx*N, N
        start = [energy(h)*(N//dy)**2 for h in y]
        for layer in segment:
            xx, yy = [], []
            for k, tile in enumerate(layer):
                xx.append([abs(a) for a in walsh(x[k], tile)])
                z = walsh(y[k], tile)
                unit = 1 if k < READ else 4
                q = 2*dy*unit
                h = [unit*((abs(a)+q-1)//q) for a in z]
                assert all(2*dy*b >= abs(a) for a, b in zip(z, h))
                yy.append(h)
            x, y = xx, yy
            dx, dy = dx*2, 1
        charges.extend(energy(h)*N*N-b for h, b in zip(y, start))
    assert min(charges) >= 0
    initial = sum(map(energy, data)) << (2*precision)
    assert sum(map(energy, x)) == initial*dx*dx
    assert sum(charges) == (sum(map(energy, y))-initial)*N*N
    scores = [h[0] for h in y[:READ]]
    winner = max(range(READ), key=scores.__getitem__)
    match = winner == max(range(READ), key=lambda k: x[k][0])
    passed = [True]*4
    for j in range(READ):
        if j == winner:
            continue
        pair = tuple(sorted((j, winner)))
        err = sum(energy([a-dx*b for a, b in zip(x[k], y[k])]) for k in pair)
        m2 = (scores[winner]-scores[j])**2
        for i, (den, w) in enumerate(meters[pair]):
            budget = sum(u*v for u, v in zip(w, charges))
            assert err*den*N*N <= budget*dx*dx
            passed[i] &= m2*den*N*N > 2*budget
    assert not any(passed) or match
    return [match, *passed]


def control():
    # Swap = I - (1,-1)(1,-1)^T. A nonnegative relaxed output may overshoot.
    x, y = (2, 1), (2, 2)
    assert all(b >= abs(a) for a, b in zip(x, y))
    charges = [b*b-a*a for a, b in zip(x, y)]
    assert charges == [0, 3] and y[::-1] == y
    assert 2*x[::-1][0] < 3 < 2*y[::-1][0]
    assert (y[::-1][0]-x[::-1][0])**2 > charges[0]
    assert (y[::-1][0]-x[::-1][0])**2 <= charges[1]


def run():
    if not __debug__:
        raise RuntimeError("checks need assertions")
    control()
    assert C*C+S*S == N*N
    rng = Random(SEED)

    def draw():
        return list(zip(rng.sample(range(8), 8), rng.choices((-1, 1), k=8)))

    layers = [[[draw() for _ in range(HEADS)]
               for _ in range(DEPTH)] for _ in range(SEGMENTS)]
    inputs = [[[rng.randint(-511, 511) for _ in range(8)] for _ in range(HEADS)]
              for _ in range(64)]
    result = []
    for rotation, precisions in [((C, S), (0, 3, 6, 9, 12)), ((S, C), (6,))]:
        meters = {p: [(1, [1]*(HEADS*SEGMENTS))] +
                  [weights(p, mode, rotation) for mode in ("cone", "exact", "fixed")]
                  for p in combinations(range(READ), 2)}
        for bits in precisions:
            rows = [trajectory(x, layers, bits, rotation, meters) for x in inputs]
            counts = dict(zip(("match", "global", "cone", "exact", "fixed"),
                              map(sum, zip(*rows))))
            result.append(dict(rotation=rotation, bits=bits, **counts))
    print(json.dumps(dict(seed=SEED, examples=len(inputs), results=result), indent=2))


if __name__ == "__main__":
    run()
