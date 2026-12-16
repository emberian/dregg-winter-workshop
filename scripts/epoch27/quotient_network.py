"""One hidden evaluation for an entire graded residual network, with controls.

python3 -B scripts/epoch27/quotient_network.py
Requires NumPy. See docs/notes/cox-quotient.md for the proof and caveats.
Deterministic test randomness. The evaluator sees the encoded public batch
and the pinned network, never the verifier's random input or check point.
"""

from collections import Counter
from math import log2, prod

import numpy as np

P = 2**31 - 1
BATCH = 8
DEPTH = 64
WIDTH = (64, 24, 16)
GATES = (128, 48)
MAX_DEG = 4 * BATCH


def evaluate(table, t, nodes=None):
    """Interpolate columns at a single point. Consecutive nodes by default."""
    if nodes is None:
        nodes = range(len(table))
    assert len(nodes) == len(table)
    y = np.zeros(table.shape[1], np.int64)
    for i, row in enumerate(table):
        num = den = 1
        for j, node in enumerate(nodes):
            if j != i:
                num = num * (t - node) % P
                den = den * (nodes[i] - node) % P
        y = (y + row * (num * pow(den, -1, P) % P)) % P
    return y


def encode(batch, alpha, trap):
    """X(i) = batch[i] for i<B, X(alpha) = trap, deg X <= B."""
    assert len(batch) == BATCH and BATCH <= alpha < P
    den = 1
    num = 1
    for j in range(BATCH):
        den = den * (alpha - j) % P
        num = num * (BATCH - j) % P
    scale = num * pow(den, -1, P) % P
    extra = (evaluate(batch, BATCH) + (trap - evaluate(batch, alpha)) * scale) % P
    return np.vstack([batch, extra])


def extend(x, ops):
    """Degree n-1. Append n-1 values using only modular differences and sums."""
    n, width = x.shape
    tail = [x[-1]]
    row = x
    for _ in range(n - 1):
        row = (row[1:] - row[:-1]) % P
        tail.append(row[-1])
    extra = []
    for _ in range(n - 1):
        for j in range(n - 2, -1, -1):
            tail[j] = (tail[j] + tail[j + 1]) % P
        extra.append(tail[0])
    ops["extend_add"] += width * (n * (n - 1) // 2 + (n - 1) ** 2)
    return np.vstack([x, *extra])


def model(rng):
    def weight(k, n):
        return rng.integers(-1, 2, (k, n), dtype=np.int64)

    return [
        (
            [weight(d, d) for d in WIDTH],
            [
                (weight(d, 2 * h), weight(h, e))
                for d, h, e in zip(WIDTH[:-1], GATES, WIDTH[1:], strict=True)
            ],
        )
        for _ in range(DEPTH)
    ]


def run(weights, data, packed=False, checkpoints=None):
    """The three branches have degrees 1, 2, 4 in the network input."""
    ops = Counter()

    def project(x, w):
        ops["ternary_mac"] += len(x) * w.size
        return (x @ w) % P

    state = [data]
    for grade, width in zip((2, 4), WIDTH[1:], strict=True):
        length = grade * (len(data) - 1) + 1 if packed else len(data)
        state.append(np.zeros((length, width), np.int64))
    for matrices, gates in weights:
        new = [(x + project(x, w)) % P for x, w in zip(state, matrices, strict=True)]
        for j, (pre, post) in enumerate(gates):
            pair = project(state[j], pre)
            if packed:
                pair = extend(pair, ops)
            u, v = np.split(pair, 2, axis=1)
            ops["field_mul"] += u.size
            new[j + 1] = (new[j + 1] + project(u * v % P, post)) % P
        if checkpoints is not None:
            checkpoints.append(new)
        state = new
    return state[-1], ops


def accept(candidate, alpha, expected):
    if candidate.shape != (MAX_DEG + 1, WIDTH[-1]) or candidate.dtype != np.int64:
        return False
    if not np.all((candidate >= 0) & (candidate < P)):
        return False
    return np.array_equal(evaluate(candidate, alpha), expected)


def project_output(values, beta):
    # Reduce each full field product before adding the next.
    acc = np.zeros(len(values), np.int64)
    for c, col in zip(beta, values.T, strict=True):
        acc = (acc + c * col) % P
    return acc


def accept_projected(claim, beta, extra, alpha, expected):
    """Claim fixed by receipt before beta is chosen. Never accept a mutable claim."""
    for data, shape in [(claim, (BATCH, WIDTH[-1])), (extra, (MAX_DEG + 1 - BATCH,))]:
        if (
            data.shape != shape
            or data.dtype != np.int64
            or not np.all((0 <= data) & (data < P))
        ):
            return False
    values = np.concatenate((project_output(claim, beta), extra))
    return np.array_equal(
        evaluate(values[:, None], alpha), project_output(expected[None, :], beta)
    )


def guessed_roots(nodes, roots):
    """A nonzero coordinate perturbation invisible exactly at the guessed points."""
    values = np.ones(len(nodes), np.int64)
    for root in roots:
        values = values * (nodes - root) % P
    return values


def recover_reused_point(first, second):
    """Only lane 0 differs. Difference vanishes at 1..B-1 and hidden alpha."""
    diff = (first[:, 0] - second[:, 0]) % P
    assert np.all(diff[1:BATCH] == 0) and diff[0]

    # Cancel the known B-1 roots, leaving a line through two known values.
    def reduced(t):
        denom = 1
        for j in range(1, BATCH):
            denom = denom * (t - j) % P
        return int(diff[t]) * pow(denom, -1, P) % P

    a = reduced(0)
    b = (reduced(BATCH) - a) * pow(BATCH, -1, P) % P
    return -a * pow(b, -1, P) % P


def amplified(weights):
    """One batch of 32 claims, six hidden points, six projection vectors."""
    count, checks = 32, 6
    rng = np.random.default_rng(20261217)
    degree = 4 * (count + checks - 1)
    alpha = []
    while len(alpha) < checks:
        node = int(rng.integers(count, P))
        if node not in alpha:
            alpha.append(node)
    traps = rng.integers(0, P, (checks, WIDTH[0]), dtype=np.int64)
    truth, setup = run(weights, traps)
    batch = rng.integers(-511, 512, (count, WIDTH[0]), dtype=np.int64) % P
    points = [*range(count), *alpha]
    examples = np.vstack([batch, traps])
    extension = np.stack(
        [evaluate(examples, i, points) for i in range(count, count + checks)]
    )
    candidate, online = run(weights, np.vstack([batch, extension]), packed=True)
    claim = candidate[:count].copy()
    claim.setflags(write=False)
    betas = rng.integers(0, P, (checks, WIDTH[-1]), dtype=np.int64)
    reply = np.stack([project_output(candidate[count:], r) for r in betas], axis=1)

    def verify(answer, extra):
        if answer.shape != (count, WIDTH[-1]) or extra.shape != (
            degree + 1 - count,
            checks,
        ):
            return False
        for data in (answer, extra):
            if data.dtype != np.int64 or not np.all((0 <= data) & (data < P)):
                return False
        base = np.stack([project_output(answer, r) for r in betas], axis=1)
        expected = np.stack([project_output(truth, r) for r in betas], axis=1)
        full = np.vstack([base, extra])
        return all(
            np.array_equal(evaluate(full, a), row)
            for a, row in zip(alpha, expected, strict=True)
        )

    assert verify(claim, reply)
    changed = claim.copy()
    changed[-1, -1] = (changed[-1, -1] + 1) % P
    assert not verify(changed, reply)
    assert not verify(claim, reply[:-1])
    bad = reply.copy()
    bad[0, -1] = (bad[0, -1] + 1) % P
    assert not verify(claim, bad)
    expected, clear = run(weights, batch)
    assert np.array_equal(expected, claim)
    bound = P ** (-checks) + prod((degree - i) / (P - count - i) for i in range(checks))
    print(
        "amplified",
        count,
        checks,
        degree,
        "bound bits",
        -log2(bound),
        "reply bytes",
        4 * reply.size,
    )
    print("amplified online", dict(online), "setup", dict(setup), "clear", dict(clear))
    print(
        "amplified ternary MAC ratio including setup",
        (online + setup)["ternary_mac"] / clear["ternary_mac"],
    )


def main():
    # Products are reduced before another multiplication. Dense projections
    # accumulate at most 128 terms, each a ternary weight times an M31 input.
    assert max(P * P, P * max(GATES)) < 2**63
    weights = model(np.random.default_rng(20261216))
    amplified(weights)
    # One full pass on uniform data, independently of the public batch.
    rng = np.random.default_rng(1202)
    alpha = int(rng.integers(BATCH, P))
    trap = rng.integers(0, P, WIDTH[0], dtype=np.int64)
    expected, setup = run(weights, trap[None, :])
    batch = (
        np.random.default_rng(5).integers(-511, 512, (BATCH, WIDTH[0]), dtype=np.int64)
        % P
    )
    lift = encode(batch, alpha, trap)
    tr = []
    candidate, online = run(weights, lift, packed=True, checkpoints=tr)
    assert accept(candidate, alpha, expected[0])
    assert not accept(candidate[:-1], alpha, expected[0])

    # Audit-only controls. No true data evaluation is used in accept().
    plain, clear = run(weights, batch)
    assert np.array_equal(candidate[:BATCH], plain)
    # Compare all branches at all nodes, including nodes that were never run
    # in the narrower grades. Check every layer, as well as the hidden point.
    nodes = [*range(MAX_DEG + 1), alpha]
    all_x = np.stack([evaluate(lift, i) for i in nodes])
    full = []
    _, naive = run(weights, all_x[:-1])
    run(weights, all_x, checkpoints=full)
    audited_words = 0
    for encoded, reference in zip(tr, full, strict=True):
        for values, truthful in zip(encoded, reference, strict=True):
            predicted = np.stack([evaluate(values, t) for t in nodes])
            assert np.array_equal(predicted, truthful)
            audited_words += truthful.size

    # Two familiar fixed moments miss this legal three-coordinate perturbation.
    changed = candidate.copy()
    changed[0, :3] = (changed[0, :3] + [1, -2, 1]) % P
    pilots = np.stack([np.ones(WIDTH[-1], np.int64), np.arange(WIDTH[-1])])
    assert np.array_equal(changed[0] @ pilots.T % P, candidate[0] @ pilots.T % P)
    assert not accept(changed, alpha, expected[0])
    # A coherent replacement changes all gates in the final layer.
    other = weights[:-1] + model(np.random.default_rng(17))[-1:]
    alternate, _ = run(other, lift, packed=True)
    assert not np.array_equal(alternate[:BATCH], plain)
    assert not accept(alternate, alpha, expected[0])

    # Challenge after the answer has been delivered. The prover retains only
    # the final extra nodes to answer. No model rerun or internal tape needed.
    claim = candidate[:BATCH].copy()
    claim.setflags(write=False)
    beta = rng.integers(0, P, WIDTH[-1], dtype=np.int64)
    reply = project_output(candidate[BATCH:], beta)
    assert accept_projected(claim, beta, reply, alpha, expected[0])
    assert not accept_projected(changed[:BATCH], beta, reply, alpha, expected[0])
    assert not accept_projected(claim, beta, reply[:-1], alpha, expected[0])
    altered = reply.copy()
    altered[-1] = (altered[-1] + 1) % P
    assert not accept_projected(claim, beta, altered, alpha, expected[0])

    # If beta arrives before the claim is fixed, alter two coordinates in its
    # kernel. The original response passes without learning the hidden point.
    early = claim.copy()
    early[0, :2] = (early[0, :2] + [beta[1], -beta[0]]) % P
    assert not np.array_equal(early, claim)
    assert accept_projected(early, beta, reply, alpha, expected[0])
    fresh = rng.integers(0, P, WIDTH[-1], dtype=np.int64)
    assert not accept_projected(
        early, fresh, project_output(candidate[BATCH:], fresh), alpha, expected[0]
    )
    print(
        "compressed reply words",
        len(reply),
        "pre-disclosed projection forged, fresh rejected",
    )

    # Tightness. Guess MAX_DEG allowable points. Every visible output row
    # changes. Their common error evaluates to zero at precisely the guesses.
    grid = np.arange(MAX_DEG + 1)
    guessed = range(BATCH, BATCH + MAX_DEG)
    forged = candidate.copy()
    forged[:, 0] = (forged[:, 0] + guessed_roots(grid, guessed)) % P
    assert np.all(forged[:BATCH, 0] != plain[:, 0])
    hits = [
        t
        for t in range(BATCH, BATCH + 64)
        if np.array_equal(evaluate(forged, t), evaluate(candidate, t))
    ]
    assert hits == list(guessed)

    # Reusing the same (trap,alpha) pair discloses the point. An adversary
    # can then alter all answers without changing the trusted evaluation.
    batch2 = batch.copy()
    batch2[0, 0] = (batch2[0, 0] + 1) % P
    lift2 = encode(batch2, alpha, trap)
    recovered = recover_reused_point(lift, lift2)
    assert recovered == alpha
    second, _ = run(weights, lift2, packed=True)
    forged = second.copy()
    forged[:, 0] = (forged[:, 0] + grid - recovered) % P
    assert np.all(forged[:BATCH, 0] != second[:BATCH, 0])
    assert accept(forged, alpha, expected[0])

    # Crossing the grade ceiling by squaring a top register and interpolating
    # it back on the same public nodes keeps public lanes but loses the trap.
    squared = candidate * candidate % P
    assert not accept(squared, alpha, expected[0] * expected[0] % P)
    print("depth", DEPTH, "branches", WIDTH, "verified_layer_words", audited_words)
    print("clear", dict(clear), "setup", dict(setup), "online", dict(online))
    print(
        "ternary MAC ratios",
        {
            k: round(v["ternary_mac"] / clear["ternary_mac"], 5)
            for k, v in [
                ("naive", naive),
                ("graded", online),
                ("with_setup", online + setup),
            ]
        },
    )
    print(
        "visible words", plain.size, "extra output words", candidate.size - plain.size
    )
    print("soundness bound", MAX_DEG / (P - BATCH), "guessed roots", len(hits))
    print(
        "fixed pilots missed, trap caught; alternate rejected; reused pair forged; overflow rejected"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O to enable controls")
    main()
