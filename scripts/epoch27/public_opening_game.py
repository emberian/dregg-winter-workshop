"""Exhaust the one-fold span test over F_7. See public-opening-security.md.

The optional --group regression uses the real public IPA equations with
scripted interactive challenges. No search over hash outputs is involved.
"""

import argparse
from collections import Counter
from itertools import product

P = 7
COINS = range(1, P)


def add(x, t, y):
    return tuple((a + t * b) % P for a, b in zip(x, y, strict=True))


def exhaustive():
    # Coordinates are (G_0,G_1,U). q=(3,4), z=(2,5), target=<z,q>+1.
    a, b = (1, 0, 3), (0, 1, 4)
    unit = (0, 0, 1)
    parent = add(add(unit, 2, a), 5, b)
    assert (parent[2] - 3 * parent[0] - 4 * parent[1]) % P == 1
    zero = (0, 0, 0)
    points = list(product(range(P), repeat=3))
    # Test full membership in the child line, including every possible
    # last scalar. The necessary quadratic test alone could overcount.
    lines = {
        t: {add(zero, v, add(a, pow(t, -1, P), b)) for v in range(P)}
        for t in COINS
    }
    histogram = Counter()
    for left in points:
        partial = {t: add(parent, pow(t, -1, P), left) for t in COINS}
        for right in points:
            hits = sum(add(partial[t], t, right) in lines[t] for t in COINS)
            histogram[hits] += 1
    assert sum(histogram.values()) == P**6 and max(histogram) == 2
    # One accepted t leaves R and the final scalar free. Two distinct,
    # nonopposite hits uniquely fix L,R given their two final scalars.
    n = len(COINS)
    assert histogram[1] + 2 * histogram[2] == n * P**4
    assert histogram[2] == n * (n - 2) // 2 * P**2
    return dict(sorted(histogram.items()))


def adaptive(rounds):
    # Track the U discrepancy from the honest folded point. At each node
    # the two corrections are chosen BEFORE its outgoing edges are visited.
    def visit(error, depth):
        if not depth:
            return int(error == 0)
        right = -error * pow(3, -1, P) % P
        left = 2 * right % P
        return sum(
            visit((error + pow(t, -1, P) * left + t * right) % P, depth - 1)
            for t in COINS
        )

    hits = visit(1, rounds)
    plays = len(COINS) ** rounds
    assert hits == plays - (len(COINS) - 2) ** rounds
    return hits, plays


def group_regression():
    import argmax_proof as proof
    import hidden_linear as group

    class Interactive:
        def __init__(self, t):
            self.t = t

        def unit(self, kind):
            return group.generator(b"epoch27/public-opening-game/" + kind)

        def draw(self, label, *parts):
            return self.t

    z, q = [2, 5], [3, 4]
    target = proof.dot(z, q)
    for kind in (b"bits", b"slack"):
        commit = group.msm(z, proof.basis(kind, len(z)))
        for t in (1, 2, 3):
            tr = Interactive(t)
            wire = proof.ipa_prove(kind, tr, z, q)
            assert proof.ipa_verify(kind, tr, commit, q, target, iter(wire))
            unit = tr.unit(kind)
            wire[0] = group.add(wire[0], group.mul(2, unit))
            wire[1] = group.add(wire[1], unit)
            ok = proof.ipa_verify(kind, tr, commit, q, target - 3, iter(wire))
            assert ok == (t in (1, 2))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--group", action="store_true", help="also use libsodium")
    args = parser.parse_args()
    print("F_7 one fold, accepted challenges -> message pairs", exhaustive())
    hits, plays = adaptive(3)
    print(f"F_7 three adaptive folds, accepted paths {hits}/{plays}")
    if args.group:
        group_regression()
        print("Ristretto bits and slack, perturbed target passed at 1,2 only among 1,2,3")
