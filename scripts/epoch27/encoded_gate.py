"""A quantized Walsh gate with a single integer zero test for all channels.

python3 -B scripts/epoch27/encoded_gate.py
Requires NumPy. Synthetic FFN shapes, no checkpoint load or accuracy claim.
See docs/notes/cox-codes.md for the statement, costs and assumptions.
The sumcheck below uses a direct, linear-time oracle over bounded inputs.
It is interactive algebra with reproducible coins, not a commitment scheme.
"""

from math import prod
from random import Random

import numpy as np
from product_code import BLOCK, GROUPS, ROWS, WIDTH, fwht, support

P = 2**127 - 1
K = 38
S = 2**15
LAYERS = 64
D = 7
WEIGHTS = [2 * 4**i for i in range(D)]
ZMAX = K * 511**2
QMAX = (ZMAX + S // 2) // S
UNIT = np.zeros(BLOCK, dtype=np.int64)
UNIT[0] = BLOCK


def pack(z):
    """Round to nearest with ties toward +infinity. The low bit is implicit."""
    q = (z + S // 2) // S
    r = z - q * S
    digits = [(r // w) % 4 for w in WEIGHTS[:-1]]
    digits.append(r // WEIGHTS[-1])  # signed top digit in [-2,1]
    return q, digits


def lift(q, digits):
    """All but the implicit bit of the claimed pre-rounded integer."""
    if not digits:
        return 2 * q
    return S * q + sum(w * v for w, v in zip(WEIGHTS, digits, strict=True))


def penalty(x):
    return x * (x - 1) * (x - 2) * (x - 3)


def gate(a, b):
    """Quantization is in coefficient space. See the note for i32 bounds."""
    return fwht(fwht(a) * fwht(b)) // BLOCK


def trial_data(rows, k, rng):
    a, b = np.zeros((2, rows, BLOCK), dtype=np.int64)
    for x in (a, b):
        x[:, support(k)] = rng.integers(-511, 512, size=(rows, k))
    return a, b


def sweep(rng):
    """Cover all 64 x 9 x 136 synthetic tiles in modest-sized batches."""
    tiles = 0
    max_q = 0
    broken = 0
    max_half = 0
    for k, count in ((37, 48), (38, 88)):
        labels = support(k)
        allowed = sorted({i ^ j for i in labels for j in labels})
        zeros = sorted(set(range(BLOCK)) - set(allowed))
        assert len(zeros) == 14
        for _ in range(LAYERS // 4):
            n = 4 * ROWS * count
            a, b = trial_data(n, k, rng)
            y = fwht(a) * fwht(b)
            z = fwht(y) // BLOCK
            assert np.array_equal(fwht(z), y)
            q, digits = pack(z)
            assert not np.any(q[:, zeros])
            assert not np.any(fwht(fwht(q))[:, zeros])
            assert all(
                not np.any(penalty(d + (2 if i == D - 1 else 0)))
                for i, d in enumerate(digits)
            )
            t = y - fwht(lift(q, digits))
            # Honest T is bounded by 128. The synthetic sum fits i64.
            assert np.sum(t * (t - UNIT)) == 0
            max_q = max(max_q, int(np.max(np.abs(q))))
            broken += np.count_nonzero(
                np.any(fwht((y + S // 2) // S)[:, zeros], axis=1)
            )
            # A second architecture needs no auxiliary digits. Keep the
            # projection range at [-5,5] so the output still fits ten bits.
            u, v = (np.where(x == 0, 0, x % 11 - 5) for x in (a, b))
            product = fwht(u) * fwht(v)
            half = (fwht(product) // BLOCK + 1) // 2
            assert not np.any(half[:, zeros])
            t = 2 * fwht(half) - product
            assert np.sum(t * (t - UNIT)) == 0
            max_half = max(max_half, int(np.max(np.abs(half))))
            tiles += n
    assert tiles == GROUPS * ROWS * LAYERS and max_q <= QMAX
    assert 37 * 48 + 38 * 88 == WIDTH
    print(
        f"tiles={tiles} pointwise_breaks={broken} coefficient_breaks=0 "
        f"max_abs_q={max_q} worst_case_q={QMAX}"
    )
    assert max_half <= K * 5**2 // 2
    print(
        f"zero_auxiliary_tiles={tiles} max_abs_q={max_half} worst_case_q={K * 5**2 // 2}"
    )


def equation(row):
    """One degree-four summand. Python integers avoid accidental wrap."""
    left, right, high, unit, *digits = row
    if not digits:
        t = high - left * right
        return t * (t - unit)
    t = left * right - high
    digits[-1] += 2
    return t * (t - unit) + BLOCK * sum(map(penalty, digits))


def tables(a, b, q, digits):
    batch = (
        fwht(a),
        fwht(b),
        fwht(lift(q, digits)),
        np.broadcast_to(UNIT, a.shape),
        *digits,
    )
    return [list(map(int, row)) for row in zip(*(t.flat for t in batch), strict=True)]


def line(x, y, t):
    return [(a + (b - a) * t) % P for a, b in zip(x, y, strict=True)]


def interpolate(values, t):
    """Degree at most four, sampled at 0,1,2,3,4."""
    assert len(values) == 5
    total = 0
    for i, v in enumerate(values):
        other = [j for j in range(5) if j != i]
        total += v * prod(t - j for j in other) * pow(prod(i - j for j in other), -1, P)
    return total % P


def sumcheck(table, coins, guess=None):
    """Compute the round messages. In a real proof each precedes its coin."""
    assert len(table) == 1 << len(coins)
    transcript = []
    for i, r in enumerate(coins):
        pairs = list(zip(table[::2], table[1::2], strict=True))
        msg = [sum(equation(line(x, y, t)) for x, y in pairs) % P for t in range(5)]
        if i == 0 and guess is not None:
            # A false claim can be made consistent at a predictable first coin.
            c = -(msg[0] + msg[1]) * pow(1 - 2 * guess, -1, P)
            msg = [(v + c * (t - guess)) % P for t, v in enumerate(msg)]
        transcript.append(msg)
        table = [line(x, y, r) for x, y in pairs]
    return transcript


def opening(data, coins):
    """Trusted reference to the multilinear extension of an integer table."""
    values = list(map(int, data.flat))
    assert len(values) == 1 << len(coins)
    for t in coins:
        values = [
            (x + (y - x) * t) % P
            for x, y in zip(values[::2], values[1::2], strict=True)
        ]
    return values[0]


def verify(operands, coins, proof, *, shift=15):
    """Probe the coefficient tables at two points. No coded tables trusted."""
    a, b, q, digits = operands
    if (shift, len(digits)) not in ((1, 0), (15, D)):
        return False
    claim = 0
    for r, msg in zip(coins, proof, strict=True):
        if (msg[0] + msg[1]) % P != claim:
            return False
        claim = interpolate(msg, r)
    # Pull the Walsh MLE back to the coefficient MLE only on the low 7 bits.
    den = [(2 - 2 * r) % P for r in coins[:7]]
    scale = prod(den) % P
    alt = [
        (1 - 2 * r) * pow(d, -1, P) % P for d, r in zip(den, coins[:7], strict=True)
    ] + coins[7:]
    unit = BLOCK * prod(1 - r for r in coins[:7]) % P
    left, right, high = [scale * opening(x, alt) % P for x in (a, b, lift(q, digits))]
    result = equation([left, right, high, unit, *(opening(d, coins) for d in digits)])
    return claim == result % P


def controls(rng):
    a, b = trial_data(4, K, rng)
    z = gate(a, b)
    # Independent O(128^2) convolution oracle for one tile.
    ref = [sum(a[0, i] * b[0, i ^ j] for i in range(BLOCK)) for j in range(BLOCK)]
    assert np.array_equal(ref, z[0])
    q, digits = pack(z)
    exact = (a, b, q, digits)
    t = tables(*exact)
    assert sum(map(equation, t)) == 0
    rand = Random(82345)
    coins = [rand.randrange(2, P) for _ in range(9)]
    u, v = (np.where(x == 0, 0, x % 11 - 5) for x in (a, b))
    half = (gate(u, v) + 1) // 2
    bare = (u, v, half, [])
    short = sumcheck(tables(*bare), coins)
    assert verify(bare, coins, short, shift=1)
    assert not verify(bare, coins, short, shift=15)
    half[0, 0] += 1
    assert not verify(bare, coins, sumcheck(tables(*bare), coins), shift=1)
    honest = sumcheck(t, coins)
    assert verify(exact, coins, honest)
    honest[-1][4] += 1
    assert not verify(exact, coins, honest)

    q2 = q.copy()
    q2[-1, 0] += 1
    wrong = (a, b, q2, digits)
    bad = tables(*wrong)
    assert not verify(wrong, coins, sumcheck(bad, coins))
    forged = sumcheck(bad, coins, guess=coins[0])
    assert verify(wrong, coins, forged)
    assert not verify(wrong, [coins[0] - 1, *coins[1:]], forged)

    # The sum of the first 32 Walsh characters changes four coded lanes.
    # Membership accepts the edit, but it solves a different convolution.
    delta = np.zeros_like(q)
    delta[0, :32] = 1
    labels = support(K)
    assert set(range(32)).issubset({i ^ j for i in labels for j in labels})
    assert np.count_nonzero(fwht(delta)) == 4
    invisible = (a, b, q + delta, digits)
    assert not verify(invisible, coins, sumcheck(tables(*invisible), coins))

    # Keep lift unchanged with an out-of-range top digit.
    alt = [v.copy() for v in digits]
    alt[-1][-1, 0] -= 4
    assert np.array_equal(lift(q2, alt), lift(q, digits))
    cheat = (a, b, q2, alt)
    assert not verify(cheat, coins, sumcheck(tables(*cheat), coins))

    # Full field elements in place of signed integers defeat positivity.
    # With all inputs zero, switch the implicit residual from 0 to 1 by
    # choosing an illegal quotient -1/S in the field.
    zero = np.zeros_like(a)
    q_field = zero.astype(object)
    q_field[0, 0] = -pow(S, -1, P)
    malformed = (zero, zero, q_field, [zero] * D)
    assert verify(malformed, coins, sumcheck(tables(*malformed), coins))

    # A coherent substitute model passes until a,b are independently bound.
    a2 = -a
    alternate = (a2, b, *pack(gate(a2, b)))
    assert not np.array_equal(alternate[2], q)
    assert verify(alternate, coins, sumcheck(tables(*alternate), coins))
    # Exact ties and all residues of three successive quantization intervals.
    ys = np.arange(-S - S // 2, S + S // 2)
    outputs, ds = pack(ys)
    assert np.array_equal(ys - lift(outputs, ds), ys % 2)
    assert all(
        not np.any(penalty(d + (2 if i == D - 1 else 0))) for i, d in enumerate(ds)
    )
    print(
        "sumcheck=pass bad_quotient=reject four_edit=reject bad_digit=reject late_edit=reject "
        "predicted_coin=accept field_quotient=accept alternate_model=accept"
    )


def bounds():
    # For any signed i16 inputs and quotient, even before enforcing
    # sparse support, and arbitrary signed i8 auxiliary digits.
    tmax = BLOCK * 32768**2 + S * 32768 + 128 * sum(WEIGHTS)
    count = LAYERS * ROWS * GROUPS * BLOCK
    maximum = BLOCK * count * (tmax * (tmax + 1) + D * 133**4)
    assert maximum < P and BLOCK * ZMAX < 2**31 and K * 511 < 2**15
    rounds = (count - 1).bit_length()
    print(
        f"integer_bound_bits={maximum.bit_length()} rounds={rounds} "
        f"round_bytes={rounds * 5 * 16} packed_digit_bytes={count * 14 // 8}"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    bounds()
    fixture_rng = np.random.default_rng(20261216)
    controls(fixture_rng)
    sweep(fixture_rng)
