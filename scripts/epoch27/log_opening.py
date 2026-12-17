"""Blinded recursive opening of public linear queries against pinned private rows.

Run python3 -B scripts/epoch27/log_opening.py with libsodium. Variable time.
See docs/notes/syndropil/log-opening.md for assumptions and what this checks.
"""
from secrets import token_bytes
from statistics import median
from time import perf_counter

import hidden_linear as g
from weight_opening import P, U, dot, encode, eq, fresh, project, scalar_commit

DOMAIN = b"epoch27/log-opening/v1"


def _nonzero(label, state):
    c = g.challenge(DOMAIN, label, state)
    while not c:
        state = g._digest(DOMAIN, b"retry", state)
        c = g.challenge(DOMAIN, label, state)
    return c


def _start(releases, context, lefts, right, endpoints):
    # Every E precedes every coefficient. The release pins bind all the rows.
    statements = [
        g._digest(DOMAIN, pin, width.to_bytes(8, "little"), encode(left), e)
        for (pin, width), left, e in zip(releases, lefts, endpoints, strict=True)
    ]
    state = g._digest(DOMAIN, b"batch", context, encode(right), *statements)
    alpha = [g.challenge(DOMAIN, b"mix", state, i.to_bytes(8, "little"))
             for i in range(len(releases))] if len(releases) > 1 else [1]
    return state, alpha, _nonzero(b"evaluation", state)


def _fold(state, pair):
    state = g._digest(DOMAIN, b"pair", state, pair)
    x = _nonzero(b"fold", state)
    return state, x, pow(x, -1, P)


def _compress(state, scale, v, blind, right, opening=None):
    # T = <v,G> + scale * <v,right> U + blind H.
    # Only the paired prefix participates in a ragged first fold.
    bases = [g.G(i) for i in range(len(v))]
    packet = bytearray()
    while len(v) > 1:
        h = 1 << ((len(v) - 1).bit_length() - 1)
        k = len(v) - h
        a, b = fresh(), fresh()
        l = g.add(g.msm(v[h:], bases[:k]), scalar_commit(scale * dot(v[h:], right[:k]), a))
        r = g.add(g.msm(v[:k], bases[h:]), scalar_commit(scale * dot(v[:k], right[h:]), b))
        packet.extend(l + r)
        state, x, inv = _fold(state, l + r)
        blind = (blind + x * a + inv * b) % P
        v = [(v[i] + x * v[h+i]) % P for i in range(k)] + v[k:h]
        right = [(right[i] + inv * right[h+i]) % P for i in range(k)] + right[k:h]
        bases = [g.add(bases[i], g.mul(inv, bases[h+i])) for i in range(k)] + bases[k:h]

    base = g.add(bases[0], g.mul(scale * right[0], U))
    a, b = fresh(), fresh()
    announcement = g.msm([a, b], [base, g.H])
    if opening is not None:
        u, t = fresh(), fresh()
        announcement += scalar_commit(u, t)
    c = g.challenge(DOMAIN, b"leaf", state, announcement)
    response = [a + c * v[0], b + c * blind]
    if opening is not None:
        y, gamma = opening
        response.extend([u + c * y, t + c * gamma])
    return bytes(packet) + announcement + encode(response)


def prove_batch(releases, context, weights, blinds, lefts, right, *, external_opening=False):
    """One (pin, live width) per matrix. Each uses the matching prefix of right."""
    vectors, beta, private = [], [], []
    for (_, width), w, bs, left in zip(releases, weights, blinds, lefts, strict=True):
        v = project(w, left)
        if len(v) != width or not 0 < width <= len(right):
            raise ValueError("matrix width")
        vectors.append(v)
        beta.append(dot(left, bs))
        private.append((dot(v, right[:width]), fresh()))
    endpoints = [scalar_commit(y, r) for y, r in private]
    state, alpha, scale = _start(releases, context, lefts, right, endpoints)
    v = [0] * len(right)
    for a, vector in zip(alpha, vectors, strict=True):
        for j, value in enumerate(vector):
            v[j] = (v[j] + a * value) % P
    gamma = dot(alpha, [r for _, r in private])
    blind = (dot(alpha, beta) + scale * gamma) % P
    opening = None if external_opening else (dot(alpha, [y for y, _ in private]), gamma)
    return b"".join(endpoints) + _compress(state, scale, v, blind, right, opening), private


def verify_batch(releases, context, matrices, lefts, right, proof, *, external_opening=False,
                 column_sum=None):
    """Set external_opening ONLY with a companion proof of knowledge for every E."""
    count = len(releases)
    leaves = 1 if external_opening else 2
    if (not count or len(matrices) != count or len(lefts) != count
            or not isinstance(context, bytes) or not context or not right
            or not isinstance(proof, bytes)
            or len(proof) != 32 * (count + 2 * (len(right)-1).bit_length() + 3 * leaves)):
        return False
    for (pin, width), rows, left in zip(releases, matrices, lefts, strict=True):
        if (type(width) is not int or not 0 < width <= len(right)
                or not left or len(rows) != len(left) or not all(map(g.valid, rows))
                or pin != g.release_id(rows, width)):
            return False
    if any(type(x) is not int or not 0 <= x < P for xs in [*lefts, right] for x in xs):
        return False
    split = len(proof) - 64 * leaves
    points = [proof[i:i+32] for i in range(0, split, 32)]
    response = [int.from_bytes(proof[i:i+32], "little") for i in range(split, len(proof), 32)]
    if max(response) >= P or not all(map(g.valid, points)):
        return False

    endpoints = points[:count]
    state, alpha, scale = _start(releases, context, lefts, right, endpoints)
    # Accumulate row coefficients directly. Reconstruct the final base in
    # a single MSM instead of running the prover's recursive generator folds.
    evaluation = g.msm(alpha, endpoints)
    target = g.mul(scale, evaluation)
    for a, left, rows in zip(alpha, lefts, matrices, strict=True):
        target = g.add(target, g.msm((a * x for x in left), rows))
    coeff = [1]
    for i in range(count, len(points)-leaves, 2):
        l, r = points[i:i+2]
        state, x, inv = _fold(state, l + r)
        target = g.add(target, g.msm([x, inv], [l, r]))
        coeff = [t for y in coeff for t in (y, y * inv % P)]
    coeff = coeff[:len(right)]
    # An optional local MSM implementation sees only public fold coefficients.
    columns = g.commit(coeff, 0) if column_sum is None else column_sum(coeff)
    base = g.add(columns, g.mul(scale * dot(right, coeff), U))
    c = g.challenge(DOMAIN, b"leaf", state, b"".join(points[-leaves:]))
    if not external_opening:
        if scalar_commit(*response[2:]) != g.add(points[-1], g.mul(c, evaluation)):
            return False
    return g.msm(response[:2], [base, g.H]) == g.add(points[-leaves], g.mul(c, target))


def prove(pin, context, weights, blinds, left, right):
    proof, private = prove_batch([(pin, len(right))], context, [weights], [blinds], [left], right)
    return proof, private[0]


def verify(pin, context, rows, left, right, proof, *, column_sum=None):
    return verify_batch([(pin, len(right))], context, [rows], [left], right, proof,
                        column_sum=column_sum)


def _fixture(m, n):
    weights = [[(3*i + i*j + j*j) % 7 - 3 for j in range(n)] for i in range(m)]
    blinds = [fresh() for _ in weights]
    rows = [g.commit(row, b) for row, b in zip(weights, blinds, strict=True)]
    return weights, blinds, rows, (g.release_id(rows, n), n)


def repeated(m, n):
    start = perf_counter()
    w, blinds, rows, (pin, _) = _fixture(m, n)
    registration = perf_counter() - start
    context, times = token_bytes(32), []
    for run in range(10):
        if run != 1:
            point = [g.challenge(DOMAIN, b"query", context, bytes([j]))
                     for j in range((m-1).bit_length() + (n-1).bit_length())]
            left = eq(point[:(m-1).bit_length()])[:m]
            right = eq(point[(m-1).bit_length():])[:n]
        ref = dot(left, [dot(row, right) for row in w])
        start = perf_counter()
        packet, (y, gamma) = prove(pin, context, w, blinds, left, right)
        mid = perf_counter()
        assert verify(pin, context, rows, left, right, packet)
        times.append((mid - start, perf_counter() - mid))
        assert y == ref and packet[:32] == scalar_commit(y, gamma)
        if run == 1:
            assert packet[:32] != prev[:32]
            assert not verify(pin, context, rows, left, right, prev)
        prev = packet
        context = g._digest(DOMAIN, b"history", context, packet)
    p, v = [1000 * median(t) for t in zip(*times[1:])]
    print(f"{m}x{n}: register {1000*registration:.2f} ms, prove {p:.2f} ms, "
          f"verify {v:.2f} ms, proof {len(packet)} B, direct {32*(n+5)} B")


def controls():
    w, blinds, rows, releases = map(list, zip(_fixture(3, 5), _fixture(4, 8)))
    lefts = [eq([fresh(), fresh()])[:m] for m in (3, 4)]
    right = eq([fresh(), fresh(), fresh()])
    job = token_bytes(32)
    packet, private = prove_batch(releases, job, w, blinds, lefts, right)

    def check(p, pins=releases, matrices=rows, ls=lefts, r=right, context=job):
        return verify_batch(pins, context, matrices, ls, r, p)

    assert check(packet)
    for i, ((y, gamma), matrix, l) in enumerate(zip(private, w, lefts, strict=True)):
        assert y == dot(l, [dot(row, right[:len(row)]) for row in matrix])
        assert scalar_commit(y, gamma) == packet[32*i:32*i+32]
    assert not check(packet, matrices=[rows[0][::-1], rows[1]])
    assert not check(packet, pins=releases[::-1])
    assert not check(packet, ls=[lefts[0][::-1], lefts[1]])
    assert not check(packet, r=right[::-1])
    assert not check(packet, r=[right[0] + P, *right[1:]])
    assert not check(packet, context=job + b"!")
    assert not check(packet[32:64] + packet[:32] + packet[64:])
    assert not check(packet[:-1]) and not check(packet + b"!")
    for i in range(0, len(packet), 32):
        part = packet[i:i+32]
        other = (g.add(part, g.H) if i < len(packet)-128
                 else g.scalar(1 + int.from_bytes(part, "little")))
        for bad in (bytes([255])*32, other):
            assert not check(packet[:i] + bad + packet[i+32:])
    assert not check(packet[:-32] + P.to_bytes(32, "little"))
    changed = [[row[:] for row in matrix] for matrix in w]
    changed[0][0][0] += 1
    assert not check(prove_batch(releases, job, changed, blinds, lefts, right)[0])

    # An honest proof of a different enrollment must fail under the original pins.
    foreign = [g.commit(changed[0][0], blinds[0][0]), *rows[0][1:]]
    pins = [(g.release_id(foreign, 5), 5), releases[1]]
    alternate = prove_batch(pins, job, changed, blinds, lefts, right)[0]
    assert check(alternate, pins=pins, matrices=[foreign, rows[1]])
    assert not check(alternate) and not check(alternate, matrices=[foreign, rows[1]])

    # Build an entirely new transcript after opposite errors in two E's.
    fake = [g.add(packet[:32], U), g.sub(packet[32:64], U)]
    assert g.add(*fake) == g.add(packet[:32], packet[32:64])
    state, alpha, scale = _start(releases, job, lefts, right, fake)
    vectors = [project(matrix, l) for matrix, l in zip(w, lefts, strict=True)]
    v = [(alpha[0]*x + alpha[1]*y) % P
         for x, y in zip(vectors[0]+[0]*3, vectors[1], strict=True)]
    beta = [dot(l, bs) for l, bs in zip(lefts, blinds, strict=True)]
    blind = dot(alpha, beta) + scale * dot(alpha, [r for _, r in private])
    opening = (dot(alpha, [private[0][0]+1, private[1][0]-1]), dot(alpha, [r for _, r in private]))
    assert not check(b"".join(fake) + _compress(state, scale, v, blind, right, opening))
    print("Unequal widths, replay, release, encoding, all packet slots and paired errors checked")


def membership_control():
    """Without an opening check, an orthogonal vector can hide inside E."""
    w, bs, rows, release = _fixture(1, 2)
    right, job = [3, 5], token_bytes(32)
    proof, private = prove_batch([release], job, [w], [bs], [[1]], right, external_opening=True)
    y, gamma = private[0]

    def check(p, external):
        return verify_batch([release], job, [rows], [[1]], right, p, external_opening=external)

    assert check(proof, True) and not check(proof, False)
    assert proof[:32] == scalar_commit(y, gamma)
    d = [5, -3]
    assert dot(d, right) == 0
    fake = g.add(proof[:32], g.commit(d, 0))
    state, _, scale = _start([release], job, [[1]], right, [fake])
    v = [(x + scale * a) % P for x, a in zip(w[0], d, strict=True)]
    args = state, scale, v, bs[0] + scale * gamma, right
    assert check(fake + _compress(*args), True)
    assert fake != scalar_commit(y, gamma)
    assert not check(fake + _compress(*args, (y, gamma)), False)
    print("Orthogonal offset passes bare fold, fails standalone opening check")


def width_control():
    """Use the 256 actual widths but only one synthetic two-entry row at each."""
    import csv
    from pathlib import Path

    path = Path(__file__).resolve().parents[2] / "docs/notes/trajectory-precision.csv"
    with path.open() as file:
        widths = [int(r["inputs"]) for r in csv.DictReader(file)]
    weights, blinds, rows, releases = [], [], [], []
    for i, width in enumerate(widths):
        row = [i + 1] + [0] * (width - 2) + [-7]
        b = fresh()
        c = g.msm([row[0], row[-1], b], [g.G(0), g.G(width-1), g.H])
        weights.append([row])
        blinds.append([b])
        rows.append([c])
        releases.append((g.release_id([c], width), width))
    lefts = [[1] for _ in widths]
    right = eq([fresh() for _ in range((max(widths)-1).bit_length())])[:max(widths)]
    job = token_bytes(32)
    for external in (False, True):
        start = perf_counter()
        packet, openings = prove_batch(releases, job, weights, blinds, lefts, right,
                                       external_opening=external)
        mid = perf_counter()
        assert verify_batch(releases, job, rows, lefts, right, packet, external_opening=external)
        end = perf_counter()
        for i, (y, gamma) in enumerate(openings):
            assert y == ((i+1)*right[0] - 7*right[widths[i]-1]) % P
            assert scalar_commit(y, gamma) == packet[32*i:32*i+32]
        print(f"{len(rows)} sparse rows, max width {len(right)}, external_opening={external}, "
              f"{len(packet)} B, prove {mid-start:.3f} s, verify {end-mid:.3f} s")


if __name__ == "__main__":
    import sys
    if not __debug__:
        raise SystemExit("assertions required")
    for dimensions in ((1, 1), (3, 5), (16, 32), (4, 256)):
        repeated(*dimensions)
    controls()
    membership_control()
    if "--widths" in sys.argv:
        width_control()
