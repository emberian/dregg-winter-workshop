"""Cross-proof extraction on synthetic Catgrad transcripts.

All forks are generated locally by an instrumented test prover. An observer
of an ordinary proof cannot obtain the additional responses from it.
See docs/notes/registration-composition.md for the classical oracle reduction.
"""

import json
from fractions import Fraction
from random import Random
from unittest.mock import patch

import catgrad_hidden as reg
import challenge_game as game
import hidden_linear as group
import oblivious_lookup as lookup

P = group.Q
N = P - 1


def parse_answer(table, job, query, legal, reply, proof):
    """Canonical answer-oracle input and response. No secret inputs."""
    ctx = lookup.statement(table, job, query)
    data = lookup.decode_scalars(proof, 5)
    if (
        data is None
        or len(reply) != 2
        or not all(map(group.valid, reply))
        or not lookup.legal(ctx, query, legal)
    ):
        raise ValueError("malformed transcript")
    challenge = data[0]
    first = tuple(
        group.sub(z, group.mul(challenge, point))
        for z, point in zip(lookup.image(query, data[1:]), (table, *reply), strict=True)
    )
    return (*ctx, b"answer", legal, *reply, *first), (challenge, data[1:])


def open_answer(left, right):
    a, one = parse_answer(*left)
    b, two = parse_answer(*right)
    if a != b or one[0] == two[0]:
        raise ValueError("need distinct challenges answering one identical prefix")
    table, _, query, _, reply, _ = left
    witness = game.slope(one, two)
    assert lookup.image(query, witness) == (table, *reply)
    return witness


def check_masks(graph, openings, tree):
    """Obtain the five Mask openings used in BonsaiQuadratic.lean."""
    (w, wb), (z, zb), (table, tb) = openings
    for rho, (points, leaves) in tree.items():
        c, response = next(iter(leaves.items()))
        intercept = reg.combine(response[:-1], -c, w + z + [wb, zb, tb])
        kw, kz = intercept[: len(w)], intercept[len(w) : -3]
        aw, az, at = intercept[-3:]
        kt, q0 = graph.relation(kw, kz, 0, rho)
        # Derive the slope and intercept of the residual commitment via
        # scalar openings of two responses, independently of the prover.
        scalar = []
        for t, y in leaves.items():
            answers, v = graph.relation(y[: len(w)], y[len(w) : -4], t, rho)
            assert answers == reg.combine(kt, t, table)
            scalar.append((t, [v, y[-1]]))
        q1, f = game.slope(scalar[0], scalar[1])
        k, e = reg.combine(scalar[0][1], -c, [q1, f])
        assert k == q0 and game.slope(scalar[1], scalar[2]) == [q1, f]
        assert points == tuple(
            group.commit(v, b)
            for v, b in ((kw, aw), (kz, az), (kt, at), ([q0], e), ([q1], f))
        )
        for step, msg in leaves.items():
            assert msg == reg.combine(intercept + [e], step, w + z + [wb, zb, tb, f])


def open_joint(graph, model, zc, tree, one, two, expected):
    table = one[0]
    status, result = game.extract(graph, model, table, zc, tree)
    if status != "openings":
        return status, result
    check_masks(graph, result, tree)
    weights, _, (answers, blind) = result
    w0, w1, s, u = open_answer(one, two)
    for (a, r), (b, t) in ((weights, expected), ((answers, blind), ([w0, w1], s))):
        if a != b or r != t:
            return game.collision(reg.combine(a, -1, b), (r - t) % P)
    return "same_opening", (answers, u)


def registration_forks(graph, weights, wb, z, tb, model):
    """Replay the test prover on fixed coins. First leaf is a real proof."""
    rng = Random(214)
    tape = [rng.randrange(P) for _ in range(1 + graph.nw + graph.nz + 5)]

    def replay():
        coins = iter(tape)
        with patch.object(reg, "fresh", lambda: next(coins)):
            return reg.prove(graph, weights, wb, z, tb)

    table, cert = replay()
    assert reg.verify(graph, model, table, cert)
    zc = cert[:32]
    stmt = (graph.pin(), model, table, zc)
    initial = reg.coin(b"equations", *stmt)
    coin = reg.coin
    tree = {}
    # Fixed branch labels make a deterministic extractor test. The reduction
    # instead resamples the oracle suffix including the selected key.
    for i in range(2 * (graph.nm + 9)):
        rho = 1 + (initial - 1 + i) % N
        forks = {}
        for j in range(3):

            def simulated(label, *items, rho=rho, j=j):
                assert items[:4] == stmt
                if label == b"equations":
                    assert len(items) == 4
                    return rho
                assert label == b"step" and len(items) == 9
                return 1 + (coin(label, *items) - 1 + j) % N

            with patch.object(reg, "coin", simulated):
                tc, branch = replay()
            masks = tuple(branch[k : k + 32] for k in range(32, 192, 32))
            c = simulated(b"step", *stmt, *masks)
            assert (tc, branch[:32]) == (table, zc)
            if not j:
                tree[rho] = (masks, forks)
            assert tree[rho][0] == masks
            if not i and not j:
                assert branch == cert
            forks[c] = lookup.decode_scalars(branch[192:], graph.nw + graph.nz + 4)
    return table, cert, zc, tree


def query_forks(graph, model, table, cert, answers, tb, bit):
    """One genuine transcript and one rewind at its final online hash."""
    rng = Random(34 + bit)
    nonce = rng.randbytes(32)
    sk, m = rng.randrange(1, P), rng.randrange(1, P)
    pk = group.mul(sk, lookup.G)
    job = reg.context(graph, model, table, nonce)
    query, qp = lookup.request(table, job, pk, bit, m)
    tape = [rng.randrange(P) for _ in range(5)]

    def replay():
        coins = iter(tape)
        with patch.object(lookup, "fresh", lambda: next(coins)):
            return (
                table,
                job,
                query,
                qp,
                *lookup.respond(table, job, query, qp, answers, tb),
            )

    one = replay()
    assert (
        reg.receive_registered(graph, model, table, cert, nonce, sk, *one[2:])
        == answers[bit]
    )
    key, (e, _) = parse_answer(*one)
    original = lookup.challenge
    assert e == original(*key)

    def changed(*args):
        return (e + 1) % P if args == key else original(*args)

    with patch.object(lookup, "challenge", changed):
        two = replay()
        assert lookup.verify(*two)
    assert lookup.verify(*one) and not lookup.verify(*two)
    assert one[:-1] == two[:-1]
    return one, two, m, sk


def test():
    graph = reg.Graph.load(json.loads(reg.CHAIN.read_text()))
    weights = reg.example_release(graph, [37, 173])
    wb, tb = reg.fresh(), reg.fresh()
    z = graph.witness(weights)
    model = group.commit(weights, wb)
    table, cert, zc, tree = registration_forks(graph, weights, wb, z, tb, model)
    assert table == group.commit([37, 173], tb)
    one, two, m, sk = query_forks(graph, model, table, cert, [37, 173], tb, 1)
    status, (answers, u) = open_joint(graph, model, zc, tree, one, two, (weights, wb))
    assert status == "same_opening" and answers == [37, 173]
    _, job, query, qp, (d, e), _ = one
    # Check the exact encryption equation for the client's original bit.
    assert (d, e) == lookup.encrypt(
        query[0], answers[1], (m * (answers[1] - answers[0]) + u) % P
    )
    assert group.sub(e, group.mul(sk, d)) == group.mul(answers[1], lookup.G)
    # A different valid answer for exactly the same query has a different
    # first message. It is not a second response to this fork point.
    other = (table, job, query, qp, *lookup.respond(table, job, query, qp, answers, tb))
    assert lookup.verify(*other)
    for pair in [(one, one), (one, other)]:
        try:
            open_answer(*pair)
        except ValueError:
            continue
        raise AssertionError("mixed forks")
    # Drop a rho anchor to leave only 145 distinct labels.
    short = tree.copy()
    short.popitem()
    try:
        game.extract(graph, model, table, zc, short)
    except ValueError:
        pass
    else:
        raise AssertionError("insufficient forks")
    # Joint reduction base term for one hypothetical budget of each class.
    q = 2**40
    b = 2**512
    max_e = Fraction((b + P - 1) // P, b)
    loss = q * (Fraction(147, N) + max_e)
    print(
        json.dumps(
            {
                "registration_leaves": sum(len(xs) for _, xs in tree.values()),
                "online_leaves": 2,
                "mask_openings": 5 * len(tree),
                "table_openings_equal": True,
                "honest_ciphertext_equation": True,
                "rejected_mixed_forks": 2,
                "rejected_short_tree": True,
                "per_class_queries": q,
                "base_pruning_term": float(loss),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    test()
