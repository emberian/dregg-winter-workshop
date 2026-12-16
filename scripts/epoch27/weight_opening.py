"""A single private MLE endpoint, following Hyrax §6.1 (uncompressed variant).

Run python3 -B scripts/epoch27/weight_opening.py with libsodium.
Research control. No hidden sumcheck, Slab link, registration or constant time.
The caller supplies a trusted release pin and the transcript up to this endpoint.
"""
import csv
from itertools import product
from pathlib import Path
from secrets import randbelow, token_bytes
from statistics import median
from time import perf_counter

import hidden_linear as g
from catgrad_cut import eq, dot

P = g.Q
DOMAIN = b"epoch27/weight-opening/v1"
U = g.generator(DOMAIN + b"/evaluation")


def fresh():
    return randbelow(P)


def scalar_commit(x, blind):
    return g.add(g.mul(x, U), g.mul(blind, g.H))


def project(weights, left):
    return [dot(col, left) for col in zip(*weights, strict=True)]


def encode(xs):
    return b"".join(map(g.scalar, xs))


def challenge(pin, context, left, right, first):
    return g.challenge(DOMAIN, pin, context, encode(left), encode(right), first)


def prove(pin, context, weights, blinds, left, right, *, fixed_blind=None):
    v = project(weights, left)
    beta = dot(left, blinds)
    gamma = fresh() if fixed_blind is None else fixed_blind
    y = dot(v, right)
    e = scalar_commit(y, gamma)
    u = [fresh() for _ in v]
    a, b = fresh(), fresh()
    first = e + g.commit(u, a) + scalar_commit(dot(u, right), b)
    c = challenge(pin, context, left, right, first)
    z = [ui + c * vi for ui, vi in zip(u, v, strict=True)]
    # y and gamma stay with the prover for the (unimplemented) consumer.
    return first + encode([*z, a + c * beta, b + c * gamma]), (y, gamma)


def check_equations(c, folded, right, first, response):
    e, a, b = first[:32], first[32:64], first[64:]
    z, s, t = response[:-2], response[-2], response[-1]
    return (
        g.commit(z, s) == g.add(a, g.mul(c, folded))
        and scalar_commit(dot(z, right), t) == g.add(b, g.mul(c, e))
    )


def verify(pin, context, rows, left, right, proof):
    if (not context or not left or not right or len(rows) != len(left)
            or any(type(x) is not int or not 0 <= x < P for x in [*left, *right])
            or len(proof) != 32 * (len(right) + 5)
            or not all(map(g.valid, rows))
            or pin != g.release_id(rows, len(right))
            or not all(g.valid(proof[i:i+32]) for i in (0, 32, 64))):
        return False
    z = [int.from_bytes(proof[i:i+32], "little") for i in range(96, len(proof), 32)]
    if max(z) >= P:
        return False
    c = challenge(pin, context, left, right, proof[:96])
    return check_equations(c, g.msm(left, rows), right, proof[:96], z)


def simulate_interactive(folded, right, c):
    """Honest public coin c, no witness. Does not program a hash oracle."""
    e = g.mul(fresh(), g.H)
    z = [fresh() for _ in right]
    s, t = fresh(), fresh()
    a = g.sub(g.commit(z, s), g.mul(c, folded))
    b = g.sub(scalar_commit(dot(z, right), t), g.mul(c, e))
    return e + a + b, [*z, s, t]


def experiment():
    w = [[(3*i + i*j + j*j) % 7 - 3 for j in range(32)] for i in range(16)]
    blinds = [fresh() for _ in w]
    start = perf_counter()
    rows = [g.commit(row, b) for row, b in zip(w, blinds, strict=True)]
    pin = g.release_id(rows, len(w[0]))
    registration = perf_counter() - start
    context = token_bytes(32)
    times = []
    for run in range(10):
        # Fix the same point on two consecutive queries. Remaining points
        # depend on the preceding accepted proof via the context.
        if run != 1:
            left = eq([g.challenge(context, bytes([i])) for i in range(4)])
            right = eq([g.challenge(context, bytes([4+i])) for i in range(5)])
        t0 = perf_counter()
        y_ref = dot(left, [dot(row, right) for row in w])
        t1 = perf_counter()
        proof, private = prove(pin, context, w, blinds, left, right)
        t2 = perf_counter()
        ok = verify(pin, context, rows, left, right, proof)
        t3 = perf_counter()
        assert ok and y_ref == private[0] and scalar_commit(*private) == proof[:32]
        if run == 0:
            previous = proof[:32]
        else:
            times.append((t1-t0, t2-t1, t3-t2))
            if run == 1:
                assert previous != proof[:32]
        folded = g.msm(left, rows)
        c = fresh()
        assert check_equations(c, folded, right, *simulate_interactive(folded, right, c))
        context = g._digest(DOMAIN, context, proof)
    assert not verify(pin, context, rows, left, right, proof)  # previous context
    bad_w = [row[:] for row in w]
    bad_w[0][0] += 1
    honest, _ = prove(pin, context, w, blinds, left, right)
    false, _ = prove(pin, context, bad_w, blinds, left, right)
    assert not verify(pin, context, rows, left, right, false)
    assert not verify(pin, context, rows, left, right, false[:32] + honest[32:])
    assert not verify(pin, context, rows, left, right, honest[:-32] + bytes([255])*32)
    assert not verify(pin, context, rows, right[:16], right, honest)
    assert not verify(pin, context, rows[::-1], left, right, honest)
    print("16 x 32, bytes (rows, proof)", 32*len(rows), len(proof))
    print("ms (register, clear, prove, verify)",
          *[round(1000*x, 4) for x in (registration, *map(median, zip(*times)))])
    print("10 openings and interactive simulations, 6 rejection controls passed")


def batch_control():
    # Two matrices use the same right vector but distinct left queries.
    # Model their concatenation by a single 8-by-8 release.
    w = [[i * i - j for j in range(8)] for i in range(8)]
    blinds = [fresh() for _ in w]
    rows = [g.commit(row, b) for row, b in zip(w, blinds, strict=True)]
    pin = g.release_id(rows, 8)
    left = [eq([fresh(), fresh()]) for _ in range(2)]
    right = eq([fresh() for _ in range(3)])
    y = [dot(project(w[4*i:4*i+4], l), right) for i,l in enumerate(left)]
    gamma = [fresh(), fresh()]
    job = token_bytes(32)
    for delta in (0, 1):
        e = [scalar_commit(y[0]+delta, gamma[0]), scalar_commit(y[1]-delta, gamma[1])]
        # A fixed all-ones mix would accept the paired errors.
        assert g.add(*e) == scalar_commit(sum(y), sum(gamma))
        context = g._digest(DOMAIN, b"batch", pin, job, *map(encode, left), encode(right), *e)
        coeff = [g.challenge(DOMAIN, b"mix", context, bytes([i])) for i in range(2)]
        lmix = [a*x % P for a,l in zip(coeff, left, strict=True) for x in l]
        proof, _ = prove(pin, context, w, blinds, lmix, right, fixed_blind=dot(coeff, gamma))
        # The verifier recomputes the aggregate commitment from the pinned endpoints.
        packet = g.msm(coeff, e) + proof[32:]
        assert verify(pin, context, rows, lmix, right, packet) == (delta == 0)
    print("Two-endpoint batch passed, paired errors rejected")


def distribution_control():
    """Check the counting argument in an additive group of order five.

    Fix C=0, H=1, G=(2,3), U=4 and R=(3,1). This tests privacy only.
    There is no computational binding to these toy generators.
    """
    reference = None
    for x, y in product(range(5), repeat=2):
        blind = (-2*x - 3*y) % 5
        counts = set()
        for gamma, u, v, a, b in product(range(5), repeat=5):
            e = (4*(3*x + y) + gamma) % 5
            first = (2*u + 3*v + a) % 5
            second = (4*(3*u + v) + b) % 5
            c = (e*first + second**2 + first) % 5  # depends on all announcements
            z, w = (u + c*x) % 5, (v + c*y) % 5
            s, t = (a + c*blind) % 5, (b + c*gamma) % 5
            assert (2*z + 3*w + s) % 5 == first
            assert (4*(3*z+w) + t) % 5 == (second + c*e) % 5
            counts.add((e, first, second, z, w, s, t))
        assert len(counts) == 5**5
        if reference is None:
            reference = counts
        assert counts == reference
    print("Same 3125 transcripts, each once, for all 25 openings of the toy commitment")


def census():
    path = Path(__file__).resolve().parents[2] / "docs/notes/trajectory-precision.csv"
    with path.open() as file:
        shapes = [(int(r["outputs"]), int(r["inputs"])) for r in csv.DictReader(file)]
    print("operators, entries, row commitment bytes, direct proof bytes, log estimate bytes",
          len(shapes), sum(m*n for m,n in shapes), 32*sum(m for m,n in shapes),
          32*sum(n+5 for m,n in shapes), 32*sum(5+2*(n-1).bit_length() for m,n in shapes))
    n = max(n for m,n in shapes)
    print("one common right vector, direct and log estimate bytes",
          32*(len(shapes)+4+n), 32*(len(shapes)+4+2*(n-1).bit_length()))


if __name__ == "__main__":
    experiment()
    batch_control()
    distribution_control()
    census()
