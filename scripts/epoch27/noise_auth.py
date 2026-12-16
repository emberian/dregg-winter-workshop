"""Can a packed authentication polynomial survive a noisy multiplication?

Run python3 -B scripts/epoch27/noise_auth.py. Tiny scalar LWE phase model,
not cryptography. No C127 keys, ring transforms or TFHE implementation.
See docs/notes/cox-noise.md for the one-use argument and its boundaries.
"""

import argparse
import json
import random
from collections import Counter
from itertools import product

P = 31
FIELD = range(P)
KEYS = range(1, P)
M = 3
E = 1
T = P // 2 + E
B = 1024
Q = 1 << 32
SK = 177  # Unprotected one-dimensional control only.


def center(n, modulus):
    return (n + modulus // 2) % modulus - modulus // 2


def encode(x, error, pad, key, a):
    # Here b+a*s = B*x+v+e. Client controls the encryption coins.
    v = center((pad - x) * pow(key, -1, P) - error, P)
    return ((B * x + v + error - a * SK) % Q, a)


def raw_mul(c, d):
    # No relin or rescale. Result evaluated at the same s.
    b, a = c
    y, x = d
    return b * y % Q, (b * x + a * y) % Q, a * x % Q


def phase(ct):
    return center(sum(x * SK**i for i, x in enumerate(ct)), Q)


def pack(y, u, v):
    return B * B * y + B * u + v


def unpack(z):
    v = center(z, B)
    u = center((z - v) // B, B)
    y = (z - v - u * B) // (B * B)
    return y, u, v


def accepts(z, h, key, target, *, check_output=True):
    y, u, v = unpack(z)
    if check_output and abs(y) > M * M:
        return False
    if abs(u) > 2 * M * T or abs(v) > T * T + h:
        return False
    delta = (y + key * u + key * key * v - target) * pow(key, -2, P)
    return abs(center(delta, P)) <= h


def exhaustive():
    assert P > 2 * M * M and B > 2 * max(2 * M * T, T * T + 1)
    assert 2 * ((B * M + T) ** 2 + 1) < Q
    xs = range(-M, M + 1)
    errors = range(-E, E + 1)
    # Even granted x,e and v, every possible challenge remains equally
    # likely when the private precomputed pad is uniform and single-use.
    for x, e, k in product(xs, errors, KEYS):
        possible = Counter(
            (phase(encode(x, e, r, k, 13)) - B * x - e) % P for r in FIELD
        )
        assert possible == Counter(FIELD)

    cases = 0
    lost = 0
    for x, y, e, f, key in product(xs, xs, errors, errors, KEYS):
        # A deterministic grid of honest examples, separate from the
        # distribution argument above. Fix v for each x,y,e,f across keys.
        v, w = center(3 * x + 2 * y + 7, P), center(5 * y - x + 11, P)
        r, s = (x + key * (v + e)) % P, (y + key * (w + f)) % P
        a = encode(x, e, r, key, 1278303)
        b = encode(y, f, s, key, 975117)
        raw = phase(raw_mul(a, b))
        assert unpack(raw) == (x * y, x * (w + f) + y * (v + e), (v + e) * (w + f))
        assert accepts(raw, 0, key, r * s)
        for eta in [-1, 0, 1]:
            assert accepts(raw + eta, 1, key, r * s)
        # A refresh preserving the main digit alone with zero new error.
        lost += not accepts(B * B * x * y, 0, key, r * s)
        cases += 1

    # Condition on a fixed honest all-zero packed product. The unknown
    # key is still uniform. Enumerate *all* field changes to both low
    # coefficients at each valid wrong output, not just random flips.
    best = {}
    for h in (0, 1):
        offsets = [(i, pow(i, -1, P), pow(i, -2, P)) for i in KEYS]
        maximum = 0
        witness = None
        for y, u, v in product(range(-M * M, M * M + 1), FIELD, FIELD):
            if not y:
                continue
            count = sum(
                abs(center(y * sq + u * inv + v, P)) <= h for _, inv, sq in offsets
            )
            if count > maximum:
                maximum = count
                witness = (y, center(u, P), center(v, P))
        assert maximum == 2 * (2 * h + 1)
        assert sum(accepts(pack(*witness), h, k, 0) for k in KEYS) == maximum
        best[h] = {"hits": maximum, "keys": len(KEYS), "witness": witness}
    # Checking only the residual or its magnitude can never bind y.
    shifted = pack(1, 0, 0)
    assert unpack(shifted)[1:] == unpack(0)[1:]
    assert not any(accepts(shifted, 0, k, 0) for k in KEYS)
    # Exposing two phases with the same offline pad determines the key
    # in the stronger phase-readable model used in the distribution proof.
    for key, r in product(KEYS, FIELD):
        a = phase(encode(0, 1, r, key, 193))
        b = phase(encode(1, -1, r, key, 37)) - B
        assert pow(a - b, -1, P) == key
    # No range discipline means that a changed output can be zero mod p.
    assert all(accepts(B * B * P, 0, k, 0, check_output=False) for k in KEYS)
    assert not any(accepts(B * B * P, 0, k, 0) for k in KEYS)
    return {
        "honest_product_grid": cases,
        "unit_shock_grid": 3 * cases,
        "preserve_main_only_rejections": lost,
        "best_wrong": best,
        "range_alias_without_bound": len(KEYS),
        "pad_reuse_phase_readable": len(KEYS) * len(FIELD),
    }


def ffn_budget(tag_bound):
    """Signed phase width for a sufficient common radix, not a lower bound.

    Exact scalar integerizations of the pipeline_ffn.rs shapes and ranges.
    No CKKS slot encoding, rescaling, key switching or convolution growth.
    """
    a = [500, tag_bound]  # x = integer/2000, |x| <= 1/4
    s = 2000
    radix_bits = (2 * tag_bound).bit_length()
    rows = []
    for depth in range(1, 4):
        # W entries in {-1,0,1}/96. |bias|<=100/1000.
        g = [64 * x for x in a]
        g[0] += 96 * s // 10
        new_s = 96 * (96 * s) ** 2
        y = [0] * (2 * len(a) - 1)
        for i, v in enumerate(g):
            for j, w in enumerate(g):
                y[i + j] += 128 * v * w
        y[0] += new_s // 10
        assert new_s % s == 0
        for i, v in enumerate(a):
            y[i] += new_s // s * v
        low = max(max(g[1:]), max(y[1:]))
        radix_bits = max(radix_bits, (2 * low).bit_length())
        high = sum(v << (radix_bits * (len(y) - 1 - i)) for i, v in enumerate(y))
        rows.append(
            {
                "depth": depth,
                "degree": len(y) - 1,
                "radix_bits": radix_bits,
                "signed_phase_bits": high.bit_length() + 1,
                "signed_output_bits": y[0].bit_length() + 1,
            }
        )
        s, a = new_s, y
    return rows


def fixture_check():
    """Exact phase simulation for two slots at opposite ends of the real test fixture."""
    from tpu_clear_ffn import fixture

    x0, layers, digest = fixture()
    assert digest == "ff5abc2aa407ec4728d6af3f84c4242aaded003e026e82b8bce9244fbee5d4b9"
    p = 2**255 - 19
    rng = random.Random(283)

    def ints(vals, scale):
        return [round(float(x) * scale) for x in vals]

    def mv(x, w):
        return [sum(a * b for a, b in zip(x, col, strict=True)) for col in w]

    def stack(x, radix):
        degree = 1
        scale = 2000
        for w, b, out, c in layers:
            bias = (96 * scale // 1000) * radix**degree
            joined = [
                u + bias * v
                for u, v in zip(
                    mv(x, [ints(q, 96) for q in w.T]), ints(b, 1000), strict=True
                )
            ]
            gate = [a * b for a, b in zip(joined[:128], joined[128:], strict=True)]
            down = mv(gate, [ints(q, 96) for q in out.T])
            new_scale = 96 * (96 * scale) ** 2
            carry = (new_scale // scale) * radix**degree
            degree *= 2
            bias = (new_scale // 1000) * radix**degree
            x = [
                u + v * carry + z * bias
                for u, v, z in zip(down, x, ints(c, 1000), strict=True)
            ]
            yield x
            scale = new_scale

    counts = {}
    for kind in ("direct", "offline"):
        budget = ffn_budget(1 if kind == "direct" else p // 2 + 1)
        radix = 1 << budget[-1]["radix_bits"]
        checked = 0
        for row in [0, -1]:
            x = ints(x0[row], 2000)
            errors = [rng.randrange(2) - rng.randrange(2) for _ in x]
            key = rng.randrange(1, p)
            if kind == "direct":
                slopes = errors
                r = [(a + key * t) % p for a, t in zip(x, slopes, strict=True)]
            else:
                r = [rng.randrange(p) for _ in x]
                slopes = [
                    center((b - a) * pow(key, -1, p) - e, p) + e
                    for a, b, e in zip(x, r, errors, strict=True)
                ]
            lifted = [a * radix + t for a, t in zip(x, slopes, strict=True)]
            for depth, (encoded, clear, tag) in enumerate(
                zip(stack(lifted, radix), stack(x, 1), stack(r, 1), strict=True), 1
            ):
                for z, y, target in zip(encoded, clear, tag, strict=True):
                    value = 0
                    for _ in range(2**depth):
                        t = center(z, radix)
                        value = ((value + t) * key) % p
                        z = (z - t) // radix
                    assert z == y
                    assert (value + z - target) % p == 0
                    assert (value + z + 1 - target) % p != 0
                    checked += 1
        counts[kind] = checked
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O so controls are active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fixture", action="store_true")
    args = parser.parse_args()
    print(
        json.dumps(
            {
                "control": exhaustive(),
                "fixture": fixture_check() if args.fixture else None,
                "native_error": ffn_budget(1),
                "offline_p25519": ffn_budget((2**255 - 19) // 2 + 1),
            },
            indent=2,
        )
    )
