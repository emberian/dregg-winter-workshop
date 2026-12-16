"""Can one integer product carry a field gate and its authentication equation?

Synthetic arithmetic control. 64 residual gated blocks at 27B FFN widths,
nine positions, sparse signed projections. Uses NumPy. Run with python3 -B.
All actors, ideal VOLE correlations and secret coins share one toy process.
No GGUF, beam search, attention, privacy, performance or deployment claim.
See docs/notes/cox-cosets.md for transcript order, costs and soundness.
"""

from math import ceil, log2

import numpy as np

P = 1021
T = P // 2
R = 1 << 20
D, H, ROWS, DEPTH = 5120, 17408, 9, 64


def center(x, modulus=P):
    return (x + modulus // 2) % modulus - modulus // 2


def draw(rng, shape):
    return rng.integers(-T, T + 1, shape, dtype=np.int64)


def pack(t, x):
    return t + R * x


def unpack(word):
    lo = center(word, R)
    return lo, (word - lo) // R


def pair_product(a, b):
    constant, high = unpack(a * b)
    linear, semantic = unpack(high)
    return center(constant), center(linear), center(semantic)


def bounds():
    assert 2 * T**2 < R // 2 and (T + R * T) ** 2 < 1 << 63
    assert 128 * T < R // 2
    # Full Bonsai-shaped signed group-scaled accumulators fit i64.
    assert H * 127 * (T + R * T) < 1 << 63
    # Actual signed extreme dot. A fixed raw tag carry restores its high digit.
    t = np.full(H, T, dtype=np.int64)
    x = -t
    w = np.full(H, 127, dtype=np.int64)
    c = int(unpack(w @ t)[1])
    packed = w @ pack(t, x)
    assert unpack(packed)[1] != w @ x
    # The low digit also needs its carry put back when reducing mod P.
    low, high = unpack(packed)
    assert (low + R * c) % P == (w @ t) % P
    assert high - c == w @ x
    # Group sums can be unpacked before applying the 7-bit scale.
    group = pack(t, x).reshape(-1, 128).sum(axis=1)
    s, v = unpack(group)
    assert s.sum() * 127 == w @ t and v.sum() * 127 == w @ x
    # A width smaller loses a mixed-term carry on a legal input.
    short = R // 2
    q = (T + short * T) ** 2
    high = (q - center(q, short)) // short
    assert (high - center(high, short)) // short == T * T + 1
    # Attempt to extend the field proof to rounded fixed-point products.
    # For x*y=0 the correct (quotient, remainder) is (0,0), yet (2,-3)
    # fits both ordinary ranges and the single field equation.
    scale = 512
    alias = 2 * scale - 3
    assert alias == P and alias % P == 0
    # A second field suffices for the *integer equation alone* if linked
    # integer ranges and shared witnesses are already guaranteed.
    assert T * T + scale * T + scale // 2 < P * 1031
    assert alias % 1031 != 0
    return c


def gate_map(x, shift):
    """Two output channels per gated unit. Signed taps keep this test cheap."""
    return (x - np.roll(x, shift, axis=1) + np.roll(x, shift + 53, axis=1)).take(
        np.arange(H) % D, axis=1
    )


def down(x):
    full, rest = divmod(H, D)
    y = x[:, : full * D].reshape(ROWS, full, D).sum(axis=1)
    y[:, :rest] -= x[:, full * D :]
    return y


def fold(a, b):
    return int((a * b).sum()) % P


def stack():
    rng = np.random.default_rng(1021)
    # Deterministically generated test data. Real alpha is hidden and uniform.
    alpha = int(draw(rng, ()))
    x = draw(rng, (ROWS, D))
    t = draw(rng, x.shape)
    u = draw(rng, x.shape)
    delta = center(x - u)
    key = center(t + alpha * u)
    assert np.array_equal(center(key + alpha * delta), center(t + alpha * x))
    # Challenge coins are private until all deltas and endpoints are fixed.
    # Replay the same coin stream in the prover response using stored coefficients.
    # Here both phases run in lockstep solely to avoid retaining the test tape.
    a_sum = b_sum = verifier_sum = 0
    for layer in range(DEPTH):
        z = pack(t, x)
        outputs = []
        keys = []
        for shift in (1 + layer, 203 + layer):
            s, y = unpack(gate_map(z, shift))
            s, y = center(s), center(y)
            # Independent unencoded arithmetic oracle.
            assert np.array_equal(y, center(gate_map(x, shift)))
            assert np.array_equal(s, center(gate_map(t, shift)))
            outputs.append(pack(s, y))
            # W u and W key can be computed before the input arrives.
            d = center(y - gate_map(u, shift))
            assert np.array_equal(d, center(gate_map(delta, shift)))
            keys.append(center(gate_map(key, shift) + alpha * d))
        a, mixed, y = pair_product(*outputs)
        assert np.array_equal(
            y, center(gate_map(x, 1 + layer) * gate_map(x, 203 + layer))
        )
        # One ideal correlated mask for each bilinear output. Persist it
        # through the following linear segment and refresh at the next gate.
        s, v = draw(rng, y.shape), draw(rng, y.shape)
        vk = center(s + alpha * v)
        dy = center(y - v)
        b = center(mixed - s)
        lhs = center(keys[0] * keys[1] - alpha * center(vk + alpha * dy))
        assert np.array_equal(lhs, center(a + alpha * b))
        coins = draw(rng, y.shape)
        a_sum += fold(a, coins)
        b_sum += fold(b, coins)
        verifier_sum += fold(lhs, coins)
        new_t, new_x = unpack(z + down(pack(s, y)))
        x, t = center(x + down(y)), center(t + down(s))
        assert np.array_equal(x, center(new_x)) and np.array_equal(t, center(new_t))
        u, key = center(u + down(v)), center(key + down(vk))
        delta = center(delta + down(dy))
        assert np.array_equal(delta, center(x - u))
        assert np.array_equal(center(key + alpha * delta), center(t + alpha * x))
    assert (a_sum + alpha * b_sum - verifier_sum) % P == 0
    return DEPTH * ROWS * H


def attacks():
    # One fixed invalid product, one challenge weight lambda. Counterfeit
    # coefficients interpolate the verifier polynomial at keys 1 and 2.
    # If lambda=0 it vanishes at every key. Enumerate all P^2 pairs.
    alpha = np.arange(P, dtype=np.int64)
    lam = alpha[:, None]
    forged = lam * (3 * alpha - 2)
    checked = lam * alpha**2
    hits = int(np.count_nonzero((forged - checked) % P == 0))
    assert hits == P + 2 * (P - 1)
    # A public challenge before binding permits adaptive errors orthogonal
    # to the challenge. Propagate the two changed products through a linear
    # readout that can distinguish them.
    weights = np.array([17, 90], dtype=np.int64)
    error = np.array([weights[1], -weights[0]], dtype=np.int64)
    assert fold(weights, error) == 0 and error.sum() % P != 0
    # Actual two-gate transcript. Public X, wires A = 2X, B = 3X and
    # final readout sum(A * B). Enumerate all possible hidden keys.
    x = np.array([12, -7])
    t, u = np.array([5, 61]), np.array([98, 13])
    s, v = np.array([-32, 119]), np.array([84, -5])
    secret = alpha[:, None]
    key = t + secret * u
    vk = s + secret * v
    for alter_linear in (False, True):
        a = center(2 * x + ([7, 0] if alter_linear else [0, 0]))
        b = center(3 * x)
        da, db = center(a - 2 * u), center(b - 3 * u)
        ka, kb = center(2 * key + secret * da), center(3 * key + secret * db)
        c0, c1, y = pair_product(pack(2 * t, a), pack(3 * t, b))
        claim = y if alter_linear else center(y + error)
        assert (claim.sum() - 6 * (x * x).sum()) % P != 0
        ky = center(vk + secret * center(claim - v))
        # Endpoint binding passes for this wrong output. Both attacks also
        # satisfy the quadratic fold for every key.
        assert np.all((ky.sum(axis=1) - s.sum() - alpha * claim.sum()) % P == 0)
        left = ((ka * kb - secret * ky) * weights).sum(axis=1)
        right = fold(c0, weights) + alpha * fold(c1 - s, weights)
        assert np.all((left - right) % P == 0)
        assert np.any(center(da - 2 * (x - u))) == alter_linear
    # Omitting the linear test enabled the second forgery. With a private
    # random linear test the first weight must vanish for this edit.
    assert np.count_nonzero((alpha * 7) % P == 0) == 1
    return hits


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    carry = bounds()
    hits = attacks()
    gates = stack()
    print(
        f"prime={P} radix={R} blocks={DEPTH} bilinear_gates={gates} extreme_dot_carry={carry}"
    )
    print(
        f"false_accepts={hits}/{P**2} weak_early_challenge={P}/{P} bits_per_check={-log2(hits / P**2):.3f}"
    )
    print(
        f"checks_for_128_bits={ceil(128 / -log2(hits / P**2))} correction_symbols={ROWS * (D + DEPTH * 3 * H)}"
    )
