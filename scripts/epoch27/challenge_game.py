"""Interactive special-soundness controls for Catgrad's masked registration.

No previous proofs or credentials. All witnesses and coins are local test
values. Interactive forks intentionally reuse masks, never do this for real
registrations. See docs/notes/cox-security.md for the precise experiment.
"""

import json
from fractions import Fraction
from math import prod
from random import Random

import catgrad_cut as cut
import catgrad_hidden as reg
import hidden_linear as group
from catgrad_hidden import CHAIN, Graph, P, combine

N = P - 1


def slope(x, y):
    a, xs = x
    b, ys = y
    delta = combine(ys, -1, xs)
    inv = pow(b - a, -1, P)
    return [t * inv % P for t in delta]


def collision(v, b):
    """A nonzero public relation among the fixed commitment generators."""
    assert any([*v, b]) and group.commit(v, b) == group.ZERO
    return "generator_relation", (v, b)


def extract(g, model, tc, zc, tree):
    """Input is an interactive fork tree. No call to the prover, no secrets."""
    width = g.nw + g.nz + 4
    needed = 2 * (g.nm + 9)
    if len(tree) < needed or any(type(i) is not int or not 0 < i < P for i in tree):
        raise ValueError("too few first challenges")
    if not all(group.valid(p) for p in (model, tc, zc)):
        raise ValueError("invalid statement")
    common = None
    for rho, (masks, forks) in tree.items():
        if len(masks) != 5 or not all(map(group.valid, masks)):
            raise ValueError("invalid masks")
        if len(forks) != 3 or any(type(i) is not int or not 0 < i < P for i in forks):
            raise ValueError("need three distinct step challenges")
        for c, response in forks.items():
            if (
                len(response) != width
                or any(type(v) is not int or not 0 <= v < P for v in response)
                or not reg.checks(g, model, tc, (zc, *masks), response, rho, c)
            ):
                raise ValueError("invalid leaf")
        one, two, three = forks.items()
        a, b = slope(one, two), slope(two, three)
        w = a[: g.nw]
        z = a[g.nw : -4]
        y, q = g.relation(w, z, 1, rho)
        openings = [(w, a[-4]), (z, a[-3]), (y, a[-2])]
        if common is None:
            common = openings
        for line in (a, b):
            for (values, blind), (s, r) in zip(
                common,
                [(line[: g.nw], line[-4]), (line[g.nw : -4], line[-3]), (y, line[-2])],
                strict=True,
            ):
                if s != values or r != blind:
                    return collision(combine(values, -1, s), (blind - r) % P)
        # All affine slopes agree. Take the coefficient of c^2 in
        # Com(R(response,c),e+cf)=D0+cD1, including the blinding term.
        beta = (b[-1] - a[-1]) * pow(three[0] - one[0], -1, P) % P
        if q or beta:
            return collision([q], beta)
    for (values, blind), point in zip(common, (model, zc, tc), strict=True):
        assert group.commit(values, blind) == point
    # Direct independent check of the implied individual equations.
    assert g.witness(common[0][0]) == common[1][0]
    return "openings", common


def node(g, w, z, blinds, rho, rng, *, line=False):
    """Generate a test transcript with optional interpolation at c=1,2."""
    kw = [rng.randrange(P) for _ in w]
    kz = [rng.randrange(P) for _ in z]
    kt, q0 = g.relation(kw, kz, 0, rho)
    _, q2 = g.relation(w, z, 1, rho)
    _, total = g.relation(combine(kw, 1, w), combine(kz, 1, z), 1, rho)
    q1 = (total - q0 - q2) % P
    a, b, d, e, f = (rng.randrange(P) for _ in range(5))
    if line:
        q0, q1 = (q0 - 2 * q2) % P, (q1 + 3 * q2) % P
    masks = (
        group.commit(kw, a),
        group.commit(kz, b),
        group.commit(kt, d),
        group.commit([q0], e),
        group.commit([q1], f),
    )
    forks = {
        c: combine(kw + kz + [a, b, d, e], c, w + z + [*blinds, f]) for c in (1, 2, 3)
    }
    return masks, forks


def hidden(g):
    rng = Random(415)
    w = [0, N] * 64
    z = g.witness(w)
    table = [0, 1]
    assert g.relation(w, z, 1, 7) == (table, 0)
    blinds = [rng.randrange(P) for _ in range(3)]
    m, zc, tc = (group.commit(v, r) for v, r in zip((w, z, table), blinds, strict=True))
    tree = {r: node(g, w, z, blinds, r, rng) for r in range(1, 147)}
    tag, opening = extract(g, m, tc, zc, tree)
    assert tag == "openings" and opening == list(
        zip((w, z, table), blinds, strict=True)
    )
    # Both branches of x -> x^2 are fixed points. Introduce only two
    # erroneous products and encode the opposite legal one-byte answers.
    t = [0] * len(z)
    t[4] = 1
    t[64] = 1
    t[72 + 63] = N
    forged = [1, 0]
    fzc, ftc = group.commit(t, blinds[1]), group.commit(forged, blinds[2])
    assert N % 132 == 0
    for a in range(2, 256):
        root = pow(a, N // 132, P)
        roots = {pow(root, i, P) for i in range(132)}
        if len(roots) == 132:
            break
    assert len(roots) == 132
    for r in [*roots, *(rng.randrange(1, P) for _ in range(146))]:
        assert g.relation(w, t, 1, r) == (forged, (pow(r, 136, P) - pow(r, 4, P)) % P)
    for rho in (1, root, 2, 3):
        masks, forks = node(g, w, t, blinds, rho, rng, line=True)
        for c, v in forks.items():
            ok = reg.checks(g, m, ftc, (fzc, *masks), v, rho, c)
            assert ok == (rho in roots or c in (1, 2))
    return {
        "fork_leaves": len(tree) * 3,
        "rho_roots": len(roots),
        "interactive_false_probability": float(
            1 - Fraction((N - 132) * (N - 2), N * N)
        ),
        "interactive_tree_error": float(1 - Fraction((N - 145) * (N - 2), N * N)),
    }


def boundary(g):
    """A checked table, a nonce and a public key still leave two choices."""
    w = [0, N] * 64
    wb, tb = reg.fresh(), reg.fresh()
    m = group.commit(w, wb)
    tc, cert = reg.prove(g, w, wb, g.witness(w), tb)
    nonce = bytes(range(32))
    job = reg.context(g, m, tc, nonce)
    sk = group.random_scalar()
    pk = group.mul(sk, reg.lookup.G)
    packets = []
    for bit in (0, 1):
        msg = reg.lookup.request(tc, job, pk, bit, group.random_scalar())
        ans = reg.lookup.respond(tc, job, *msg, [0, 1], tb)
        assert reg.receive_registered(g, m, tc, cert, nonce, sk, *msg, *ans) == bit
        packets.append((msg, ans))
    original = packets[0][0]
    # Supplying a different response with the original local request fails.
    try:
        reg.receive_registered(g, m, tc, cert, nonce, sk, *original, *packets[1][1])
    except ValueError:
        pass
    else:
        raise AssertionError("wrong request binding")
    return {"legal_requests_same_context": 2, "crossed_answer_rejected": True}


def public(g):
    # Interactive field game, ideal authenticated opening. Neither change
    # the Fiat-Shamir transform nor search for a favorable hash.
    w = [0, N] * 64
    z = [1] + [0] * 63
    y, bad = g.execute(0, w, z)
    assert y == 1 and g.execute(0, w)[0] == 0
    assert [i for i, (a, b, c) in enumerate(bad) if (a * b - c) % P] == [0]
    left, right, products = map(list, zip(*bad, strict=True))
    rounds = 6

    def play(rho, steps):
        tables = [cut.eq(rho), left, right, products]
        claim = 0
        for challenge in steps:

            def value(t, tables=tables):
                e, a, b, z = [cut.fold(x, t) for x in tables]
                return (
                    sum(v * (u * w - q) for v, u, w, q in zip(e, a, b, z, strict=True))
                    % P
                )

            real = value(0) + value(1)
            delta = (claim - real) % P
            # Add a cubic disagreement with roots 1,2,3. Its value at
            # zero shifts by delta. The verifier reconstructs sample 1.
            m0 = (value(0) + delta) % P
            claim = cut.cubic(m0, (claim - m0) % P, value(2), value(3), challenge)
            tables = [cut.fold(t, challenge) for t in tables]
        e, a, b, z = [t[0] for t in tables]
        return (claim - e * (a * b - z)) % P == 0

    rho = [4] * rounds
    steps = [5] * rounds
    assert not play(rho, steps)
    for i in range(rounds):
        assert play(rho[:i] + [1] + rho[i + 1 :], steps)
        for t in (1, 2, 3):
            assert play(rho, steps[:i] + [t] + steps[i + 1 :])
    # When one root lands, every tip is the genuine MLE of the forced
    # trace and the final opening is honest. Ignore optional batch gambles.
    failure = 1 - prod(Fraction(N - r, N) ** rounds for r in (1, 3))
    return {
        "root_controls": 4 * rounds,
        "interactive_field_error_attained": float(failure),
        "interactive_field_union_bound": float(Fraction(4 * rounds + 1, N)),
    }


def ipa_tree(z, bases):
    if len(z) == 1:
        return z[0]
    n = len(z) // 2
    l = group.msm(z[:n], bases[n:])
    h = group.msm(z[n:], bases[:n])
    return (
        l,
        h,
        {
            t: ipa_tree(combine(z[:n], t, z[n:]), cut.bases(bases, pow(t, -1, P)))
            for t in (1, 2, 3)
        },
    )


def ipa_extract(total, bases, tree):
    # The extractor receives only verifier inputs and a tree of responses.
    if len(bases) == 1:
        if (
            type(tree) is not int
            or not 0 <= tree < P
            or group.mul(tree, bases[0]) != total
        ):
            raise ValueError("invalid IPA leaf")
        return [tree]
    l, h, forks = tree
    if len(forks) != 3 or any(type(t) is not int or not 0 < t < P for t in forks):
        raise ValueError("need three distinct IPA challenges")
    z = [0] * len(bases)
    for t, children in forks.items():
        inv = pow(t, -1, P)
        target = group.add(total, group.add(group.mul(inv, l), group.mul(t, h)))
        v = ipa_extract(target, cut.bases(bases, inv), children)
        # Coefficient of X in (X-a)(X-b) / ((t-a)(t-b)).
        a, b = (x for x in forks if x != t)
        scale = -(a + b) * pow((t - a) * (t - b), -1, P) % P
        z = combine(z, scale, [t * x % P for x in v] + v)
    assert total == group.msm(z, bases)
    return z


def ipa(g):
    rng = Random(127)
    x, w = 5, [rng.randrange(P) for _ in range(g.nw)]
    y, trace = g.execute(x, w)
    u, v, z = map(list, zip(*trace, strict=True))
    gs = cut.basis(len(z))
    commitment = group.msm(z, gs)
    tr, rho = cut.setup(g, x, w, y, commitment)
    r = [rng.randrange(P) for _ in rho]
    tips = [cut.dot(cut.eq(r), row) for row in (u, v, z)]
    coeff, target, _ = cut.opening(g, tr, x, w, y, r, *tips)
    # Two hypothetical independent query generators with the same
    # statement and folded linear equation. Not Fiat-Shamir transcripts.
    for i in (1, 2):
        unit = group.generator(b"epoch27/synthetic-unit/" + group.scalar(i))
        total = group.add(commitment, group.mul(target, unit))
        bases = [
            group.add(b, group.mul(a, unit)) for b, a in zip(gs, coeff, strict=True)
        ]
        tree = ipa_tree(z, bases)
        assert ipa_extract(total, bases, tree) == z
        # Perturb the root by (t-1)(t-2)U. Two challenges still pass.
        l, h, leaves = tree
        l, h = group.add(l, group.mul(2, unit)), group.add(h, unit)
        wrong = group.sub(total, group.mul(3, unit))
        for t in (1, 2, 3):
            inv = pow(t, -1, P)
            try:
                ipa_extract(
                    group.add(wrong, group.add(group.mul(inv, l), group.mul(t, h))),
                    cut.bases(bases, inv),
                    leaves[t],
                )
            except ValueError:
                assert t == 3
            else:
                assert t != 3
    assert cut.dot(coeff, z) == target
    return {
        "independent_units": 2,
        "leaves_each": 3 ** len(r),
        "two_challenges_insufficient": True,
    }


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    graph = Graph.load(json.loads(CHAIN.read_text()))
    print(
        json.dumps(
            {
                "hidden": hidden(graph),
                "public": public(graph),
                "ipa": ipa(graph),
                "boundary": boundary(graph),
            },
            indent=2,
        )
    )
