#!/usr/bin/env python3
"""Exact bounds for one ideal iid ternary JL block. See docs/foundations/norm-batch.md.
All inequalities use integers, without sampling or assumptions on a concrete hash.
"""
from fractions import Fraction
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "dsig-v2/crates/dsig-lattice-pcs"
ROWS, WIDTH, COEFF = 256, 16 * 70, 4
B2 = WIDTH * COEFF**2


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def source_scope():
    # Stop if this fixture has drifted. These checks do not certify the Rust code.
    for file, fragments in {
        "src/ring71.rs": ["const DEG71: usize = 70;"],
        "src/jl.rs": ["const JL_ROWS: usize = 256;", "checked_mul(256)?.div_ceil(30)",
                      "match (byte >> (2 * sub)) & 3 { 0 => 1, 1 => -1, _ => 0,"],
        "examples/norm_batch.rs": ["const NROW: usize = 16;", "NROW * DEG71 * 16",
                                  "rng.next_u64() % 9) as i64 - 4", "<= 256 * B2"],
    }.items():
        text = " ".join((ROOT / file).read_text().split())
        for fragment in fragments:
            require(fragment in text, f"review {file} before reusing fixture {fragment}")


def lower_tail():
    # N counts nonzeros in column one. Given N=n, Z+n has distribution
    # Binomial(2n,1/2) for Z the column inner product.
    a, b = 391, 7
    limit = (ROWS * B2 + 29) // 30
    require(a*a + b*b > limit, "witness must exceed the planner limit")
    probability = Fraction()
    for n in range(ROWS + 1):
        # Bound column two by ROWS. Include all Z for which this suffices.
        z = (ROWS * B2 - a*a*n - b*b*ROWS) // (2*a*b)
        if z >= -n:
            ways = sum(comb(2*n, j) for j in range(min(n+z, 2*n)+1))
            probability += Fraction(comb(ROWS, n) * ways, 1 << (ROWS + 2*n))
    require(probability * (1 << 128) > Fraction(1087, 1000), "lower-tail bound")
    print(f"factor 30, witness ({a},{b}), projection acceptance > 1.087 * 2^-128")


def upper_tail(cutoff, q, upper, bits):
    """Lower bound on honest rejection by exponential tilting and Cantelli.

    For an all-4 witness a row is 4X with X=Binomial(2240,1/2)-1120.
    Keep only |X|<=168. Put J=floor(X²/64), S=sum J. A sufficiently large
    S implies rejection. Let t=(q+1)/q. Under the auxiliary iid law proportional
    to P(X=x)*t^J on the retained values, more mass lies in the rejection region.
    For L<S<U, P(event) >= Q(event)*Z^ROWS/t^U, where Z is the per-row
    normalizer against the ORIGINAL distribution. No discarded mass is credited.
    """
    bucket, cap = 64, 168
    left = (cutoff * B2) // (bucket * COEFF**2)
    max_j = cap**2 // bucket
    mass = first = second = 0
    for x in range(cap+1):
        j = x*x // bucket
        count = (1 if x == 0 else 2) * comb(2*WIDTH, WIDTH+x)
        weight = count * (q+1)**j * q**(max_j-j)
        mass += weight
        first += j*weight
        second += j*j*weight
    mean = ROWS * Fraction(first, mass)
    variance = ROWS * Fraction(second*mass - first**2, mass**2)
    require(left < mean < upper and variance > 0, "bad tilt or interval")

    def tail(distance):
        return variance / (variance + distance**2)

    inside = 1 - tail(mean - left) - tail(upper - mean)
    require(inside > 0, "empty Cantelli lower bound")
    # Compare P(event) > 2^-bits by cross multiplication.
    numerator = inside.numerator * mass**ROWS * q**upper
    denominator = inside.denominator * ((1 << (2*WIDTH))*q**max_j)**ROWS * (q+1)**upper
    require((numerator << bits) > denominator, "honest rejection bound")
    print(f"cutoff {cutoff} B², all-{COEFF} witness, {left}<S<{upper}, "
          f"projection rejection > 2^-{bits}")


if __name__ == "__main__":
    source_scope()
    for cutoff, expected in ((256, 167612), (233, 152553)):
        threshold = cutoff * B2
        # Rounded-up squared ceiling at the cited factor 27.37.
        ceiling = (100*threshold + 2736) // 2737
        require(ceiling == expected, "sizing arithmetic")
        print(f"cutoff {cutoff} B² = {threshold}, squared ceiling {ceiling} at factor 27.37")
    lower_tail()
    upper_tail(256, 31, 5393, 107)
    upper_tail(233, 34, 4937, 84)
