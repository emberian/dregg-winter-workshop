"""An architecture experiment: encode before a bilinear gate, test after it.

Run with python3 -B scripts/epoch27/product_code.py (NumPy required).
Synthetic, exact integer arithmetic at the Bonsai 27B FFN widths. No GGUF,
encryption, or claim of equivalent model quality. The two pre-gate maps
would be learned as part of the model. An observer must independently
obtain the actual gate output. Code membership alone cannot bind weights.

For independent vectors u,v, the product Singleton bound limits distance
of the span of coordinatewise products of two full-support [n,k] codes
to max(1,n+2-2k) (https://arxiv.org/abs/1305.4840). We use expansion
already present in the FFN. An NTT example over a small prime and a Walsh
example over the integers illustrate two different arithmetic contracts.
"""

from itertools import combinations

import numpy as np

WIDTH, HIDDEN, BLOCK = 5120, 17408, 128
GROUPS = HIDDEN // BLOCK
ROWS = 9


def support(k):
    """Walsh labels on seven bits. The degree-three terms share bit 0."""
    small = [a for a in range(BLOCK) if a.bit_count() <= 2]
    triples = [a for a in range(BLOCK) if a.bit_count() == 3 and a & 1]
    assert len(small) <= k <= len(small) + len(triples)
    return small + triples[: k - len(small)]


def fwht(x):
    """Unnormalized integer Walsh transform on the last axis."""
    out = x.copy()
    for level in range(7):
        stride = 1 << level
        pair = out.reshape(-1, 2, stride)
        a, b = pair[:, 0].copy(), pair[:, 1].copy()
        pair[:, 0], pair[:, 1] = a + b, a - b
    return out


def walsh(k, groups, rng):
    labels = support(k)
    product = sorted({a ^ b for a in labels for b in labels})
    # Character products XOR labels. Even two triples have degree <=4.
    # A nonzero degree-r multilinear polynomial on {+1,-1}^7 has weight
    # >=2^(7-r): choose a highest-degree monomial and fix all other bits.
    # Its coefficient survives every fixing, so each restriction is nonzero.
    assert max(i.bit_count() for i in product) == 5
    forbidden = sorted(set(range(BLOCK)) - set(product))

    def encode(s):
        out = np.zeros((*s.shape[:-1], BLOCK), np.int64)
        out[..., labels] = s
        return fwht(out)

    def valid(y):
        return not np.any(fwht(y)[..., forbidden])

    # Stand-ins for two learned projections, quantized before expansion.
    a, b = rng.integers(-511, 512, (2, ROWS, groups, k), dtype=np.int64)
    assert BLOCK * (k * 511) ** 2 < 2**63
    u, v = encode(a), encode(b)
    y = u * v
    assert valid(y)
    assert np.array_equal(fwht(fwht(y)), BLOCK * y)

    # Check an independent product-spectrum oracle for one row.
    spec = np.zeros(BLOCK, np.int64)
    for i, j in np.ndindex(k, k):
        spec[labels[i] ^ labels[j]] += a[0, 0, i] * b[0, 0, j]
    assert np.array_equal(fwht(y[0, 0]), BLOCK * spec)

    triples = np.arange(BLOCK - 2)
    edited = np.tile(y[0, 0], (len(triples), 1))
    for off, delta in enumerate([1, -2, 1]):
        edited[triples, triples + off] += delta
    assert np.all(np.any(fwht(edited)[:, forbidden] != 0, axis=1))

    # Distance is exactly four. A product of five (1+character) terms
    # has support four. Its first three factors fit the first input code
    # and the last two fit the second. This even gives a valid gate output.
    bits = [1, 2, 4, 8, 16]

    def indicator(factors):
        coef = np.zeros(k, np.int64)
        for n in range(len(factors) + 1):
            for choice in combinations(factors, n):
                coef[labels.index(sum(choice))] = 1
        return encode(coef)

    invisible = indicator(bits[:3]) * indicator(bits[3:])
    assert np.count_nonzero(invisible) == 4 and valid(y[0, 0] + invisible)
    # Substituting a pre-gate map can change every coordinate and still pass.
    other = a.copy()
    other[..., 0] *= -1
    alt = encode(other) * v
    assert np.any(alt != y) and valid(alt)
    # One ordinary pointwise rescale with rounding breaks the exact support.
    rounded = (y + 128) // 256
    failures = int(np.count_nonzero(np.any(fwht(rounded)[..., forbidden], axis=-1)))
    assert failures > 0
    print(
        f"Walsh k={k} groups={groups} checked={groups * ROWS} product_dim={len(product)} "
        f"checks={len(forbidden)} distance=4 triple_edits_rejected={len(triples)} "
        f"four_edit=pass alternate_map=pass rounded_rejected={failures}"
    )


def fourier(k, rng):
    # A prime with a primitive 128th root. Independent of C127's chain.
    p = 12289
    w = next(a for a in range(2, p) if pow(a, BLOCK // 2, p) == p - 1)
    transform = np.array(
        [[pow(w, i * j, p) for i in range(BLOCK)] for j in range(BLOCK)], dtype=np.int64
    )

    def encode(v):
        return transform[:, : len(v)] @ v % p

    a, b = rng.integers(0, p, (2, k), dtype=np.int64)
    y = encode(a) * encode(b) % p
    assert np.array_equal(encode(np.convolve(a, b)), y)

    # A polynomial of degree <=2k-2 has <=2k-2 roots. Attain the bound
    # with disjoint roots of the two degree-(k-1) branches.
    def rooted(start):
        result = np.array([1], dtype=np.int64)
        for i in range(start, start + k - 1):
            result = np.convolve(result, [-pow(w, i, p), 1]) % p
        return result

    example = encode(rooted(0)) * encode(rooted(k - 1)) % p
    distance = BLOCK + 2 - 2 * k
    assert np.count_nonzero(example) == distance
    print(
        f"Fourier k={k} product_dim={2 * k - 1} distance={distance} "
        f"degree4_span={min(BLOCK, 4 * (k - 1) + 1)}"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    rng = np.random.default_rng(20261216)
    k0, extra = divmod(WIDTH, GROUPS)
    assert (GROUPS - extra) * k0 + extra * (k0 + 1) == WIDTH
    for dim, count in [(k0, GROUPS - extra), (k0 + 1, extra)]:
        walsh(dim, count, rng)
        fourier(dim, rng)
