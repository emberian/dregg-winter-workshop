"""Exact signed basis changes on the integer signal machine. No proof or secrets."""
from itertools import permutations, product
import json
from math import factorial, log2
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import lossless_signal as signal


def signed(n):
    return product(permutations(range(n)), product((-1, 1), repeat=n))


def walsh(i, j):
    return (-1) ** (i & j).bit_count()


def tile_actions():
    """Odd basis vectors force the output permutation. Even pairs fix row signs."""
    def amplitude(v):
        return tuple(map(abs, signal.mix(v)))

    tests = [(x, amplitude(x)) for x in product((-1, 0, 1), repeat=4)]
    allowed = []
    for p, s in signed(4):
        # H D P = D' P H. For each i, the inferred row sign must be constant.
        exact = all(len({walsh(i, j) * s[j] * walsh(p[i], p[j])
                         for j in range(4)}) == 1 for i in range(4))
        observed = all(amplitude([a*x[j] for a, j in zip(s, p)]) ==
                       tuple(y[j] for j in p) for x, y in tests)
        assert observed == exact
        if exact:
            allowed.append((p, s))
    assert len(allowed) == 16
    return allowed


def rewire(layers, actions, rng=None):
    """Compile a change into the existing wiring. Without rng choose a normal form."""
    inverse = list(range(signal.WIDTH))
    compiled, outputs = [], []
    for layer, (wiring, signs) in enumerate(layers):
        terminal = layer == len(layers)-1
        tiles = []
        for start in range(0, signal.WIDTH, 4):
            choices = []
            for p, s in actions:
                if terminal and p != (0, 1, 2, 3):
                    continue
                indices = tuple(start+j for j in p)
                # Each destination stores a seven-bit source and one sign bit.
                code = bytes(2*inverse[wiring[j]] + (a*signs[j] < 0)
                             for j, a in zip(indices, s))
                choices.append((code, indices))
            tiles.append(rng.choice(choices) if rng else min(choices))
        if not terminal:
            if rng:
                rng.shuffle(tiles)
            else:
                tiles.sort()
        row = b"".join(code for code, _ in tiles)
        compiled.append(([b >> 1 for b in row], [1-2*(b & 1) for b in row]))
        order = [j for _, indices in tiles for j in indices]
        outputs.append(order)
        for new, old in enumerate(order):
            inverse[old] = new
    return compiled, outputs


def compare(start, layers, altered, orders):
    x = y = start
    a = b = signal.INITIAL_TOKEN
    decisions = []
    changed = 0
    for _ in range(signal.DRAWS):
        for i, ((w, s), (v, t), p) in enumerate(zip(layers, altered, orders, strict=True)):
            x = signal.execute(x, signal.permutation(w, a, i), s)
            y = signal.execute(y, signal.permutation(v, b, i), t)
            assert y == [x[j] for j in p]
            changed += x != y
        a, b = signal.race(x), signal.race(y)
        assert a == b and x == y
        decisions.append(a)
    return dict(changed_ordered_states=changed, decisions=decisions,
                final_energy=signal.energy(y))


def orbits():
    """Same public outputs, separated orbits. The model example has one-bit weights."""
    xs = [(5, 0), (4, 3)]
    assert [signal.energy(x) for x in xs] == [25, 25]
    assert [3*a + b for a, b in xs] == [15, 15]
    vectors = [{tuple(a*x[j] for a, j in zip(s, p)) for p, s in signed(2)}
               for x in xs]
    weights = [((1, 1), (1, c)) for c in (1, -1)]
    assert all((w[0][0], w[1][0]) == (1, 1) for w in weights)
    matrices = [{tuple(s[i]*w[p[i]][q[j]]*t[j] for i, j in product(range(2), repeat=2))
                 for p, s in signed(2) for q, t in signed(2)} for w in weights]
    assert vectors[0].isdisjoint(vectors[1]) and matrices[0].isdisjoint(matrices[1])
    return dict(input_orbit_sizes=list(map(len, vectors)), model_orbit_sizes=list(map(len, matrices)))


def main():
    start, layers = signal.program()
    actions = tile_actions()
    changed, orders = rewire(layers, actions, Random(2716))
    normal, canonical = rewire(layers, actions)
    assert changed != layers and normal == rewire(changed, actions)[0]
    first = compare(start, layers, changed, orders)
    second = compare(start, layers, normal, canonical)
    assert first["decisions"] == second["decisions"]
    tiles = signal.WIDTH // 4
    print(json.dumps(dict(**orbits(), admissible_tile_actions=len(actions),
                          log2_representations=(signal.DEPTH-1) *
                          log2(factorial(tiles)*len(actions)**tiles) + tiles,
                          matched_states_each=signal.DEPTH*signal.DRAWS,
                          random_basis=first, normal_form=second), indent=2))


if __name__ == "__main__":
    main()
