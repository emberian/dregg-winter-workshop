"""A small worked relation with hidden inputs and outputs.

Commit x and y separately, prove knowledge of their openings and of
sum x_i C_i - sum y_j G_j = r H. Product-group Schnorr ties the same
x,y to all three equations. A binary folding of its response compresses
the vector response. Challenges follow both cross terms at every round.

This is an experimental algebraic control. No claim of a composed
malicious-verifier ZK theorem, Fiat-Shamir proof, PQ security or speed.
Prime-order field semantics only. No range or nonlinear checks.
"""

import hidden_linear as h
from secrets import randbelow
from time import perf_counter

Z = (h.ZERO,) * 3


def plus(a, b):
    return tuple(h.add(x, y) for x, y in zip(a, b, strict=True))


def times(n, a):
    return tuple(h.mul(n, x) for x in a)


def dot(x, bases):
    result = Z
    for n, b in zip(x, bases, strict=True):
        result = plus(result, times(n, b))
    return result


def pack(point):
    return b"".join(point)


def context(ctx, bases):
    return h._digest(
        b"ports-context/v1",
        ctx,
        len(bases).to_bytes(8, "little"),
        b"".join(map(pack, bases)),
    )


def hash_scalar(ctx, *pieces):
    counter = 0
    while True:
        c = h.challenge(b"hidden-ports/v1", ctx, counter.to_bytes(8, "little"), *pieces)
        if c:
            return c
        counter += 1


def prove_opening(ctx, bases, witness, public):
    # Sigma first move, uniformly random masks. The compressed response
    # protocol below is an extra transcript requiring its own ZK analysis.
    ctx = context(ctx, bases)
    mask = [randbelow(h.Q) for _ in witness]
    A = dot(mask, bases)
    c = hash_scalar(ctx, b"schnorr", pack(A), pack(public))
    z = [(v + c * w) % h.Q for v, w in zip(mask, witness)]
    target = plus(A, times(c, public))
    assert dot(z, bases) == target
    history = ctx + pack(A) + pack(public)
    rounds = []
    while len(z) > 1:
        n = len(z) // 2
        left, right = z[:n], z[n:]
        B, C = bases[:n], bases[n:]
        L, R = dot(left, C), dot(right, B)
        a = hash_scalar(history, b"fold", pack(L), pack(R))
        inv = pow(a, -1, h.Q)
        z = [(v + a * w) % h.Q for v, w in zip(left, right)]
        bases = [plus(b, times(inv, d)) for b, d in zip(B, C)]
        target = plus(target, plus(times(inv, L), times(a, R)))
        assert dot(z, bases) == target
        rounds.append((L, R))
        history += pack(L) + pack(R)
    return A, rounds, z[0]


def verify(ctx, bases, public, proof):
    if not isinstance(proof, tuple) or len(proof) != 3:
        return False
    A, rounds, z = proof
    if not isinstance(rounds, list) or type(z) is not int:
        return False
    if any(not isinstance(p, tuple) or len(p) != 3 for p in [A, public] + bases):
        return False
    if any(
        not isinstance(pair, tuple)
        or len(pair) != 2
        or any(not isinstance(p, tuple) or len(p) != 3 for p in pair)
        for pair in rounds
    ):
        return False
    n = len(bases)
    if n == 0 or n & (n - 1) or len(rounds) != n.bit_length() - 1 or not 0 <= z < h.Q:
        return False
    if any(
        not h.valid(p)
        for point in bases + [public, A] + [p for pair in rounds for p in pair]
        for p in point
    ):
        return False
    ctx = context(ctx, bases)
    c = hash_scalar(ctx, b"schnorr", pack(A), pack(public))
    target = plus(A, times(c, public))
    history = ctx + pack(A) + pack(public)
    for L, R in rounds:
        a = hash_scalar(history, b"fold", pack(L), pack(R))
        inv = pow(a, -1, h.Q)
        n = len(bases) // 2
        bases = [plus(b, times(inv, d)) for b, d in zip(bases[:n], bases[n:])]
        target = plus(target, plus(times(inv, L), times(a, R)))
        history += pack(L) + pack(R)
    return times(z, bases[0]) == target


def run():
    W = [[1, 0, -1, 1, 1], [0, -1, 1, 0, 1], [1, 1, 0, -1, 0]]
    x = [3, -2, 1]
    y = [sum(x[i] * W[i][j] for i in range(len(x))) for j in range(5)]
    blinds = [randbelow(h.Q) for _ in W]
    C = [h.commit(w, r) for w, r in zip(W, blinds)]
    gx = [h.generator(b"input/" + bytes([i])) for i in range(3)]
    gy = [h.generator(b"output/" + bytes([j])) for j in range(5)]
    hx, hy = h.generator(b"input-blind"), h.generator(b"output-blind")
    rx, ry = randbelow(h.Q), randbelow(h.Q)
    cx = h.add(h.msm(x, gx), h.mul(rx, hx))
    cy = h.add(h.msm(y, gy), h.mul(ry, hy))
    # Every component uses the same response coefficient for x or y.
    bases = [(g, h.ZERO, c) for g, c in zip(gx, C)]
    bases += [(h.ZERO, g, h.mul(-1, h.G(j))) for j, g in enumerate(gy)]
    bases += [
        (hx, h.ZERO, h.ZERO),
        (h.ZERO, hy, h.ZERO),
        (h.ZERO, h.ZERO, h.mul(-1, h.H)),
    ]
    witness = x + y + [rx, ry, sum(v * r for v, r in zip(x, blinds))]
    while len(witness) & (len(witness) - 1):
        witness.append(0)
        bases.append(Z)
    target = (cx, cy, h.ZERO)
    assert dot(witness, bases) == target
    # Bind the verification context to the pinned dimensions, ordered
    # public bases and a fresh job. This fixture has one static release.
    ctx = h.release_id(C, len(gy)) + b"small-model/job-1"
    start = perf_counter()
    proof = prove_opening(ctx, bases, witness, target)
    prover_ms = 1000 * (perf_counter() - start)
    start = perf_counter()
    assert verify(ctx, bases, target, proof)
    verify_ms = 1000 * (perf_counter() - start)
    assert not verify(ctx, bases, target, (proof[0][:2], proof[1], proof[2]))
    assert not verify(ctx + b"other", bases, target, proof)
    assert not verify(ctx, bases, (cx, h.add(cy, gy[0]), h.ZERO), proof)
    assert not verify(ctx, bases, target, (proof[0], proof[1], (proof[2] + 1) % h.Q))
    other = bases.copy()
    other[0] = (gx[0], h.ZERO, h.add(C[0], h.G(0)))
    assert not verify(ctx, other, target, proof)
    assert not verify(ctx, bases, target, (proof[0], proof[1][:-1], proof[2]))
    # Second independently masked proof to the same commitments.
    again = prove_opening(ctx + b"/second", bases, witness, target)
    assert verify(ctx + b"/second", bases, target, again)
    assert again != proof
    print(
        dict(
            n=len(witness),
            bytes=96 + 192 * len(proof[1]) + 32,
            prover_ms=round(prover_ms, 2),
            verify_ms=round(verify_ms, 2),
            changed_job=False,
            changed_output=False,
            changed_weight=False,
            changed_response=False,
            missing_round=False,
        )
    )
    # If linear equations are not tied to the ports, all-zero witnesses
    # satisfy the relation and say nothing about the external x,y.
    assert dot([0] * len(witness), bases) == Z


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    run()
