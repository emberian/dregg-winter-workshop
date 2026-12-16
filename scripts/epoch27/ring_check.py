"""Fold the raw C127 int8 ciphertext GEMM into dsig-field integer identities.

This tests arithmetic on synthetic canonical Montgomery words, before scale
grafting, key switching, rescaling or bias. No encryption, PCS, soundness
reduction for Fiat-Shamir, zero knowledge or network transport. Both operands
and all projection witnesses are visible locally. Deterministic test coins
stand in for fresh independent verifier coins after binding the trace.

The words in c127_coeff_gemm.rs:coeff_gemm_residues are Montgomery
residues. W is plain signed int8, so both ciphertext components satisfy
Y=XW mod p without conversion. Stack the components vertically. Fix X,Y,W
before sampling r=2^14 hi+lo uniformly from [0,2^28) per coordinate. A
nonzero error row in any fixed output channel determines at most one value
of its challenge coordinate conditional on all others, since p>2^28 is
prime. Thus five independent folds miss with probability at most 2^-140
before commitment and proof errors. Reusing the five vectors over primes
or projections of one frozen trace gives the same bound by choosing any
one false claim. Reusing a coordinate across positions does not.

The prover supplies high and low quotient/remainder pairs for each folded
input. For a folded output the exact uW term replaces the low remainder.
The seven witness arrays are small compared to the input/output words, and
the two equations per channel hold over dsig-field's P by the range bounds.
One must still authenticate the linear forms of X and Y, their ranges, and
the W commitment. A verifier directly reading internal ciphertexts may learn
intermediate plaintexts if it has the key. The fold values may reveal W.
Do not treat this arithmetic control as a release protocol.

Run python3 -B scripts/epoch27/ring_check.py [--full]. NumPy required.
"""

from argparse import ArgumentParser
from math import isqrt

import numpy as np

P = (1 << 61) - (1 << 54) + 1  # dsig-field/src/fp.rs
B = 1 << 14
REPS = 5
QMAX = 3 << 29  # 31 bits, forbidding both high bits set
RMAX = 1 << 30
KMAX = 17408


def primes(n, length):
    """Mirror Chain::primes_below(n, 30, ...) in c127_ctct_lora.rs."""
    step = 254 * n
    first = (RMAX - 1) // step * step + 1
    ps = []
    for p in range(first, B * B, -step):
        if all(p % d for d in range(3, isqrt(p) + 1, 2)):
            ps.append(p)
            if len(ps) == length:
                return ps
    raise ValueError("unsupported chain")


def limits(m, k, p):
    # m=2*18*n, both components concatenated with independent probe entries.
    assert 0 < m <= 2 * 18 * 2048 and 0 < k <= KMAX and B * B < p < RMAX
    # Exact quotient magnitudes on honest words; signed output carry uses
    # offset 128*k. Input and output side integers cannot differ by P even
    # if a malicious prover chooses arbitrary *in-range* carries/residues.
    off = 128 * k
    assert m * (B - 1) + B + 2 * off < QMAX
    lhs = m * (B - 1) * (p - 1) + B * (RMAX - 1)
    assert lhs + 2 * off * (RMAX - 1) < P
    assert p * (QMAX - 1) + RMAX + 2 * off * (RMAX - 1) < P


def small(a, bound):
    return bool(np.all((a >= 0) & (a < bound)))


def make_witness(x, w, y, p, hi, lo):
    """Four small Fp witnesses per input, three per output per probe."""
    qx, rx = np.divmod(hi @ x, p)
    qy, ry = np.divmod(hi @ y, p)
    ql, u = np.divmod(lo @ x + B * rx, p)
    # Fold the W-product quotient into the low-limb carry. A wrong opening
    # will usually have nonzero remainder, rejected by the exact equality.
    qo = (lo @ y + B * ry - u @ w) // p + 128 * len(w)
    return qx, rx, ql, u, qy, ry, qo


def check(x, w, y, p, hi, lo, aux):
    """Direct stand-in for checking these same equations on committed tables."""
    qx, rx, ql, u, qy, ry, qo = aux
    m, k = x.shape
    limits(m, k, p)
    assert w.shape == (k, y.shape[1]) and y.shape[0] == m
    assert hi.shape == lo.shape == (REPS, m)
    assert all(
        a.shape == (REPS, width)
        for a, width in zip(aux, [k] * 4 + [y.shape[1]] * 3, strict=True)
    )
    assert all(v.dtype == np.int64 for v in (x, w, y, hi, lo, *aux))
    if not (
        small(x, p)
        and small(y, p)
        and small(hi, B)
        and small(lo, B)
        and np.all((w >= -128) & (w < 128))
        and all(small(a, QMAX) for a in (qx, qy, ql, qo))
        and all(small(a, RMAX) for a in (rx, u, ry))
    ):
        return False

    def equal(a, b):
        return bool(np.all((a - b) % P == 0))

    return (
        equal(hi @ x, p * qx + rx)
        and equal(hi @ y, p * qy + ry)
        and equal(lo @ x + B * rx, p * ql + u)
        and equal(lo @ y + B * ry, p * (qo - 128 * k) + u @ w)
    )


def falsify(x, w, y, p, hi, lo, aux):
    # Final word of the second component, with freshly derived witnesses.
    wrong = y.copy()
    wrong[-1, -1] = (wrong[-1, -1] + 1) % p
    altered = make_witness(x, w, wrong, p, hi, lo)
    assert not check(x, w, wrong, p, hi, lo, altered)
    # Without a range check, solving for qo in Fp would admit any result.
    _, _, _, u, _, ry, qo = altered
    z = int((lo @ wrong + B * ry - u @ w)[0, -1])
    forged = (z * pow(p, -1, P) + 128 * len(w)) % P
    assert (p * (forged - 128 * len(w)) - z) % P == 0
    assert forged >= QMAX
    qo[0, -1] = forged
    assert not check(x, w, wrong, p, hi, lo, altered)
    # Noncanonical output passes a check of residues alone.
    wrong[-1, -1] = y[-1, -1] + p
    assert not check(x, w, wrong, p, hi, lo, make_witness(x, w, wrong, p, hi, lo))
    # A challenge repeated across a and b permits cancellation. With distinct
    # coefficients the same change fails.
    other = y.copy()
    half = len(x) // 2
    other[half - 1, 0] = (other[half - 1, 0] + 1) % p
    other[-1, 0] = (other[-1, 0] - 1) % p
    assert not check(x, w, other, p, hi, lo, make_witness(x, w, other, p, hi, lo))
    same = [np.tile(t[:, :half], (1, 2)) for t in (hi, lo)]
    assert check(x, w, other, p, *same, make_witness(x, w, other, p, *same))
    corrupted = [a.copy() for a in aux]
    corrupted[1][0, 0] ^= 1
    assert not check(x, w, y, p, hi, lo, corrupted)


def suite(full):
    rng = np.random.default_rng(20261216)
    # Each gate/up pair shares one input. Counts include every active prime,
    # every layer and both ciphertext components even in the small test.
    raw_outputs = words = aux_scalars = aux_bits = folded_macs = raw_macs = cases = 0
    for n in (1024, 2048):
        ps = primes(n, 10 if n == 1024 else 18)
        for p in ps:
            limits(2 * 18 * n, KMAX, p)
    ps = primes(1024, 10)
    for layer, level in enumerate((10, 8, 6)):
        for k, width, lvl in [(64, 256, level), (128, 64, level - 1)]:
            m = 2 * 18 * 1024
            raw_outputs += m * width * lvl
            words += m * (k + width) * lvl
            aux_scalars += REPS * (4 * k + 3 * width) * lvl
            aux_bits += REPS * (122 * k + 92 * width) * lvl
            raw_macs += m * k * width * lvl
            folded_macs += REPS * k * width * lvl
            if not full:
                k, width = 5, 7
            w = rng.integers(-128, 128, size=(k, width), dtype=np.int64)
            for p in ps[:lvl]:
                x = rng.integers(p, size=(m, k), dtype=np.int64)
                y = (x @ w) % p
                hi, lo = rng.integers(B, size=(2, REPS, m), dtype=np.int64)
                aux = make_witness(x, w, y, p, hi, lo)
                assert check(x, w, y, p, hi, lo, aux)
                if not cases:
                    falsify(x, w, y, p, hi, lo, aux)
                cases += 1
    print(f"synthetic_cases={cases} widths={'64/128' if full else '5/7'} controls=pass")
    print(
        "64/128 profile counts (excludes trace commitments, masks, ranges and proof):"
    )
    print(
        f"{raw_outputs=} {words=} {aux_scalars=} {aux_bits=} {raw_macs=} {folded_macs=}"
    )
    print(
        f"fold_input_products={2 * REPS * words} challenge_bits_per_lane=28 lanes={REPS}"
    )


if __name__ == "__main__":
    options = ArgumentParser()
    options.add_argument("--full", action="store_true")
    suite(options.parse_args().full)
