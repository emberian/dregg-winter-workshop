"""A norm-preserving integer feedback network and an independent relaxation.

The verifier of this *relation* has direct access to the trajectory. No
cryptographic hiding or model-performance claim. Standard library only.
"""
from itertools import product
import json
from math import isqrt
from random import Random

SEED = 20261216
WIDTH, DEPTH, DRAWS, VOCAB = 128, 64, 64, 16
INITIAL_TOKEN = 7


def energy(x):
    return sum(v*v for v in x)


def mix(tile):
    a, b, c, d = tile
    if (a+b+c+d) % 2:
        return tile
    return ((a+b+c+d)//2, (a-b+c-d)//2, (a+b-c-d)//2, (a-b-c+d)//2)


def execute(x, indices, signs):
    waves = [x[j]*s for j, s in zip(indices, signs, strict=True)]
    return [abs(v) for i in range(0, len(x), 4) for v in mix(waves[i:i+4])]


def local(x, y, indices, signs, bound):
    """Check linear inequalities with parity branches. Never choose abs sign."""
    equations = 0
    active = 0
    for i in range(0, len(x), 4):
        v = [x[indices[k]]*signs[k] for k in range(i, i+4)]
        # In a circuit b is binary and sum(v)=2*j+b with j a signed integer.
        # Linear relaxation for the inactive branch uses 4*bound.
        b = sum(v) % 2
        active += 1-b
        for j in range(4):
            h = sum((-w if (j & k).bit_count() % 2 else w) for k, w in enumerate(v))
            t = y[i+j]
            if not 0 <= t <= bound:
                return False, active
            for s in (-1, 1):
                if 2*t + 4*bound*b < s*h or t + bound*(1-b) < s*v[j]:
                    return False, active
                equations += 2
    assert equations == 4*len(x)
    return True, active


def program():
    rng = Random(SEED)
    initial = [rng.randrange(1, 16) for _ in range(WIDTH)]
    layers = []
    for _ in range(DEPTH):
        wiring = rng.sample(range(WIDTH), WIDTH)
        signs = [rng.choice((-1, 1)) for _ in wiring]
        layers.append((wiring, signs))
    return initial, layers


def permutation(wiring, token, layer):
    # Token enters as a conservative rotation. No new energy is injected.
    return [(i+token) % WIDTH for i in wiring] if layer == 0 else wiring


def race(x):
    return max(range(VOCAB), key=x.__getitem__)


def trial(mode):
    initial, layers = program()
    assert all(sorted(w) == list(range(WIDTH)) and set(s) <= {-1, 1} for w, s in layers)
    x = initial
    token = INITIAL_TOKEN
    start = energy(x)
    bound = isqrt(start)
    seen = set()
    active = 0
    bad = []
    ids = []
    minimum = None
    for t in range(DRAWS):
        seen.add((token, tuple(x)))
        for i, (wiring, signs) in enumerate(layers):
            perm = permutation(wiring, token, i)
            y = execute(x, perm, signs)
            if t == 2 and i == 37 and mode == 'slack':
                # Surplus at one legal gate. Execute every later step normally.
                y[0] += 1
            if t == 2 and i == DEPTH-1 and mode == 'swap':
                # Same energy, different decision. Respect all later feedback.
                win = race(y)
                j = min(range(VOCAB), key=y.__getitem__)
                assert y[j] < y[win]
                y[win], y[j] = y[j], y[win]
            ok, count = local(x, y, perm, signs, bound)
            if not ok:
                bad.append((t, i))
            active += count
            x = y
        token = race(x)
        assert all(x[token] >= x[j] + int(j < token) for j in range(VOCAB))
        ids.append(token)
        minimum = min(minimum if minimum is not None else WIDTH, sum(v != 0 for v in x))
    return dict(energy_in=start, energy_out=energy(x), bad_layers=bad,
                greedy_ids=ids, distinct_entry_states=len(seen),
                least_live_coordinates=minimum, walsh_tiles=active)


def exhaustive():
    # For each legal exact output y, any other admissible unsigned
    # amplitude dominates it coordinatewise. Enumerate *all* vectors
    # in the same energy shell, including points outside the input box.
    by_norm = {}
    for y in product(range(9), repeat=4):
        by_norm.setdefault(energy(y), []).append(y)
    active = altered = candidates = total = 0
    for x in product(range(-4, 5), repeat=4):
        true = tuple(map(abs, mix(x)))
        total += 1
        active += sum(x) % 2 == 0
        altered += sorted(true) != sorted(map(abs, x))
        assert energy(true) == energy(x)
        ys = by_norm[energy(x)]
        candidates += len(ys)
        kept = [y for y in ys if local(x, y, range(4), [1]*4, 8)[0]]
        assert kept == [true]
    return dict(inputs=total, active=active, changed_magnitude_multisets=altered,
                same_energy_candidates=candidates, admitted=total)


def main():
    a, b, c = (trial(m) for m in ('honest', 'slack', 'swap'))
    assert not a['bad_layers'] and a['energy_in'] == a['energy_out']
    assert not b['bad_layers'] and b['energy_out'] > b['energy_in']
    assert c['bad_layers'] == [(2, DEPTH-1)] and c['energy_out'] == c['energy_in']
    assert a['greedy_ids'][2] != c['greedy_ids'][2]
    print(json.dumps(dict(seed=SEED, width=WIDTH, depth=DEPTH, draws=DRAWS,
                          alphabet=VOCAB, exhaustive=exhaustive(), honest=a,
                          outward=b, permuted=c), indent=2))


if __name__ == '__main__':
    main()
