"""Exact controls for nonlinear-closure.md. All coins here are public test data."""

from math import comb
import numpy as np

import semisymbolic as graph
from semisymbolic import D, F, HEAD, L, N, P, clear, columns

PROBES = 9


def orbit(rng, z):
    """Compile u_i = (a_i u_{i-1})² with all writes feeding the head."""
    a = rng.integers(1, P, size=L, dtype=F)
    head = rng.integers(P, size=(HEAD, L), dtype=F)
    taps = np.zeros((HEAD, 15), dtype=F)
    c, exponent = 1, 1
    for scale, row in zip(a, head.T, strict=True):
        c = pow(int(scale) * c, 2, P)
        exponent = 1 + (2 * exponent - 1) % (P - 1)
        j = exponent.bit_length() - 1
        assert exponent == 2**j and 1 <= j <= 15
        taps[:, j - 1] = (taps[:, j - 1] + row * c) % P

    # Independent serial solve through the existing graph interpreter.
    base = np.zeros((N, P), dtype=F)
    base[0] = a[0] * z % P
    t = np.zeros((N, L), dtype=F)
    t[np.arange(1, L), np.arange(L - 1)] = a[1:]
    t[L:] = head
    y, _ = clear(base, t)
    powers = []
    v = z
    for _ in range(15):
        v = v * v % P
        powers.append(v)
    assert np.array_equal(taps @ powers % P, y[L:])
    # Every combination of these 15 powers is even. A translated input to
    # gate 15 distinguishes +1 and -1, so that family escapes the span.
    assert pow(2, 32768, P) != pow(0, 32768, P)
    print(f'orbit columns={taps.shape[1]} matched_scores={HEAD * P}'
          f' dense_form_rank_bits={comb(D + 32768 - 1, 32768).bit_length()}')


def dense_control(q, t):
    """Check hypotheses and construct a period counterexample for each base axis."""
    pivots, _, inverse = columns(np.column_stack((q[:, :N], np.eye(N, dtype=F))))
    assert pivots == list(range(N)) and np.all(t[L:].any(axis=0))
    # For each unit shift find a gate prefix changing the raw score offsets.
    # Set free head bases to make this change flip the first argmax.
    eye = np.eye(N, dtype=F)
    rng = np.random.default_rng(96)
    b = rng.integers(P, size=(N, N), dtype=F)
    y, _ = clear(b, t)
    yp, _ = clear((b + eye) % P, t)
    h = (yp[L:] - y[L:]) % P
    assert np.all(h.any(axis=0))
    target = np.tile(-h[0] % P, (HEAD, 1))
    common = (h == h[0]).all(axis=0)
    target[:, common] = 0
    target[1, common] = -h[0, common] % P
    b[L:] = (b[L:] + target - y[L:]) % P
    # Lift the witnesses back to actual inputs, using the first 68 coordinates.
    x = inverse @ b % P
    base = q[:, :N] @ x % P
    shifted = q[:, :N] @ ((x + inverse) % P) % P
    assert np.array_equal(base, b) and np.array_equal((shifted - base) % P, eye)
    y, _ = clear(base, t)
    yp, _ = clear(shifted, t)
    assert np.all(y[L:].argmax(axis=0) != yp[L:].argmax(axis=0))
    print(f'dense base_rank={len(pivots)} nonzero_head_columns={L}'
          f' unit_periods_refuted={N} table_rows_at_rank_2={P**2}')

    # Restricted scores (0, x, y, z). Count winners without a cubic array.
    counts = [1] + [sum(a**(i-1) * (a+1)**(3-i) for a in range(1, P))
                    for i in range(1, HEAD)]
    assert sum(counts) == P**3 and [n % P for n in counts] == [1, P-1, 0, 0]
    print(f'free_head_ID_sum_mod_p={sum(i*n for i,n in enumerate(counts)) % P}')


def provision(rng, q, ids):
    """Ideal dealer. Returns two one-use packages, no dealer state needed online."""
    def random(shape):
        return rng.integers(P, size=shape, dtype=F)

    width = len(q)
    a, r = random(D), random(width)
    alpha, beta = random((PROBES, width)), random(PROBES)
    while not beta.any():
        beta = random(PROBES)
    e, pad = random((PROBES, D)), random((PROBES, width, P))
    d = (r - q @ a) % P
    matrix = (alpha @ q + e) % P
    shifted = np.array([np.roll(row, ri) for row, ri in zip(ids, r, strict=True)])
    table = ((alpha * d)[:, :, None] + beta[:, None, None] * shifted + pad) % P
    return (a, alpha, beta, e, pad), (d, matrix, table)


def selected(table, j):
    return table[:, np.arange(len(j)), j].sum(axis=1)


def answer(q, server, m, shift=0):
    d, matrix, table = server
    j = (q @ m + d + shift) % P
    return j, (matrix @ m + selected(table, j)) % P


def decode(client, m, j, tag):
    _, alpha, beta, e, pad = client
    if j.shape != (alpha.shape[1],) or tag.shape != beta.shape:
        return None
    if not np.all((0 <= j) & (j < P)) or not np.all((0 <= tag) & (tag < P)):
        return None
    residual = (tag - alpha @ j - e @ m - selected(pad, j)) % P
    for k in range(HEAD):
        if np.array_equal(residual, beta * k % P):
            return k
    return None


def check(rng, q, ids, x, k):
    width = len(q)
    z = q @ x % P
    client, server = provision(rng, q, ids)
    m = (x + client[0]) % P
    j, tag = answer(q, server, m)
    assert decode(client, m, j, tag) == k
    assert decode(client, m, j, tag[:-1]) is None
    assert decode(client, m, j + P, tag) is None
    # Client simulator uses just setup, masked request, ID and independent
    # uniform indices (coupled here to the actual sampled indices).
    a, alpha, beta, e, pad = client
    assert np.array_equal(tag, (alpha @ j + beta * k + e @ m + selected(pad, j)) % P)
    for edit in np.eye(PROBES, dtype=F):
        assert decode(client, m, j, (tag + edit) % P) is None
    # Counterfactual removing index authentication on both sides.
    d, matrix, table = server
    weak = (d, (matrix - alpha @ q) % P, (table - (alpha*d)[:, :, None]) % P)
    for i in range(width):
        shift = np.zeros(width, dtype=F)
        shift[i] = np.flatnonzero(np.roll(ids[i], -int(z[i])) != ids[i, z[i]])[0]
        assert decode(client, m, *answer(q, server, m, shift)) is None
        bad = decode((a, 0 * alpha, beta, e, pad), m, *answer(q, weak, m, shift))
        assert bad == k + ids[i, (z[i]+shift[i]) % P] - ids[i, z[i]] and bad != k
    # Deliberately violate single use to expose both differences.
    x2 = (x + 1) % P
    m2 = (x2 + a) % P
    j2, tag2 = answer(q, server, m2)
    assert np.array_equal((m2 - m) % P, (x2 - x) % P)
    assert np.array_equal((j2 - j) % P, q @ (x2 - x) % P) and np.any(j != j2)
    assert decode(client, m, j2, tag2) is None
    assert 4 * 2**128 < P**PROBES - 1
    print(f'lookup width={width} ID={k} tag_edits_rejected={PROBES}'
          f' wrong_rows_rejected={width} unbound_changes={width}'
          f' replay_rejected reuse_leaked_differences')
    print(f'packed bytes client={2 * sum(v.size for v in client)}'
          f' server={2 * sum(v.size for v in server)}'
          f' online={2 * (D + width + PROBES)}')


def lookup(rng, z, q, t, x):
    # Keep the original dense T and replace Q by the outer product w q_0^T.
    w = rng.integers(P, size=N, dtype=F)
    y, _ = clear(w[:, None] * z % P, t)
    ids = y[L:].argmax(axis=0)
    expected, _ = clear((w[:, None] * q[0] % P) @ x % P, t)
    k = int(expected[L:].argmax())
    assert ids[q[0] @ x % P] == k and ids[0] == 0
    check(rng, q[:1], ids[None, :], x, k)
    # Three hidden votes. Each uses the same private graph on a different
    # projection. The authorized result is their count.
    votes = np.array([ids == i for i in range(3)], dtype=F)
    k = sum(int(clear(w * v % P, t)[0][L:].argmax() == i)
            for i, v in enumerate(q[:3] @ x % P))
    check(rng, q[:3], votes, x, k)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('run without -O')
    q, t, x, rng = graph.fixture()
    z = np.arange(P, dtype=F)
    dense_control(q, t)
    orbit(rng, z)
    lookup(rng, z, q, t, x)
