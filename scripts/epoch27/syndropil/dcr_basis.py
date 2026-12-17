"""Part I's indicator dictionary vs a terminal test for signed trit scores.

All coins and toy moduli are public. This checks plaintext identities and
finite distributions, without claiming security, verification or deployment.
"""

from collections import Counter
from fractions import Fraction
from itertools import pairwise, product
from math import comb, gcd, lcm, prod
from random import Random

from private_readout_fold import witness

WIDTH = 5120
LIMIT = WIDTH * 511 * 255


def phase_bound():
    # On wt <= w, dropping just the w-way terms from OR/2 incurs a sharp
    # error 2^(-w-1) modulo 1. Prove the matching upper bound via differences.
    for w in range(1, 17):
        delta = Fraction(1, 2 ** (w + 1))
        target = [Fraction(t > 0, 2) for t in range(w + 1)]
        best = [v + (-1) ** t * delta for t, v in enumerate(target)]

        def differences(values):
            return [b - a for a, b in pairwise(values)]

        coeff = []
        rows = best
        while rows:
            coeff.append(rows[0])
            rows = differences(rows)
        assert coeff[-1] == 0 and coeff[-2] != 0
        assert all(
            sum(comb(t, j) * coeff[j] for j in range(w)) == best[t]
            for t in range(w + 1)
        )
        # Test that arbitrary integer windings cannot remove the obstruction.
        lifted = [v + (13 * t * t + 5) % 11 for t, v in enumerate(target)]
        for _ in range(w):
            lifted = differences(lifted)
        assert lifted[0] % 1 == Fraction(1, 2)
        assert delta * (1 << w) == Fraction(1, 2)
        if w in (1, 2, 3, 4, 8, 16):
            terms = sum(comb(WIDTH, j) for j in range(1, w + 1))
            print(
                f"order={w} error_without_order={delta} direct_terms={terms} bytes_at_768={768 * terms}"
            )


class Toy:
    def __init__(self, p, q):
        self.n = p * q
        self.lam = lcm(p - 1, q - 1)
        self.inv = pow(self.lam, -1, self.n)
        self.rng = Random(2770)

    def unit(self):
        while True:
            a = self.rng.randrange(1, self.n)
            if gcd(a, self.n) == 1:
                return a

    def enc(self, m, r=None):
        n = self.n
        r = self.unit() if r is None else r
        return (1 + m * n) * pow(r, n, n * n) % (n * n)

    def dec(self, c):
        n = self.n
        y = pow(c, self.lam, n * n) - 1
        assert y % n == 0
        return y // n * self.inv % n

    def affine(self, c, multiplier, offset=0, r=None):
        return pow(c, multiplier, self.n**2) * self.enc(offset, r) % self.n**2


def intersection():
    key = Toy(7, 11)
    n = key.n
    step = min(range(1, n, 2), key=lambda b: abs(4 * b - n))
    intercept = (n - 3 * step) // 2
    vectors = list(product((0, 1), repeat=5))
    queries = [[64 * v for v in row] for row in vectors]
    zero = [0] * 5
    pairs = promised = misses_at_three = 0
    for trits in vectors:
        winners, _ = witness([zero, [4 * b for b in trits], zero], queries)
        for x, winner in zip(vectors, winners, strict=True):
            t = sum(i * j for i, j in zip(x, trits, strict=True))
            encrypted = [key.enc(i) for i in x]
            c = prod(v for v, b in zip(encrypted, trits, strict=True) if b) % (n * n)
            assert key.dec(c) == t
            y = key.dec(key.affine(c, key.unit()))
            assert int(y != 0) == winner
            pairs += 1
            for sign in (-1, 1):
                lane = key.dec(key.affine(c, sign * step, sign * intercept))
                bit = int(n < 4 * lane < 3 * n)
                if t <= 2:
                    assert bit == winner
                    promised += 1
                elif t == 3:
                    assert bit != winner
                    misses_at_three += 1
    assert misses_at_three > 0
    # Enumerate even the output ciphertext law, including rerandomization.
    units = [i for i in range(1, n) if gcd(i, n) == 1]

    def law(t, phase):
        c = key.enc(t)
        choices = (-1, 1) if phase else units
        m, b = (step, intercept) if phase else (1, 0)
        return Counter(key.affine(c, s * m, s * b, r) for s in choices for r in units)

    assert law(1, True) == law(2, True) != law(3, True)
    assert all(law(t, False) == law(1, False) for t in range(2, 6))
    assert law(0, False).keys().isdisjoint(law(1, False))
    # Without the unit condition a nonzero residue can have a different law.
    assert law(7, False) != law(1, False)
    # On an interval whose nonzero differences are units, every nonconstant
    # affine zero test singles out at most one point, even for a nonunit slope.
    for a in range(1, n):
        for b in range(n):
            assert sum((a * x + b) % n == 0 for x in range(-3, 4)) <= 1
    assert (11 * 0) % n == (11 * 7) % n == 0
    neg, _ = witness([zero, [-4, 0, 0, 0, 0], zero], [[64, 0, 0, 0, 0]])
    assert neg == [0] and key.dec(key.affine(key.enc(-1), key.unit())) != 0
    print(
        f"intersection_pairs={pairs} phase_sign_cases={promised} failures_at_three={misses_at_three}"
        f" odd_phase=({intercept}+{step}t)/{n} ciphertext_distribution_checks=pass"
    )


def signed_band():
    # Two known Mersenne primes, chosen only for range. All possible differences
    # in this test are zero or units. Never use these factors for real keys.
    p, q = 2**31 - 1, 2**61 - 1
    key = Toy(p, q)
    lo, hi = -LIMIT // 256, LIMIT // 256
    assert 2 * LIMIT + 255 < p < q
    scores = [-LIMIT, -513, -512, -257, -256, -255, -1, 0, 1, 255, 256, 257, LIMIT]
    checks = 0
    for s in scores:
        c = key.enc(s)
        for candidate in range(max(lo, s // 256 - 1), min(hi, s // 256 + 1) + 1):
            reply = []
            for j in range(256):
                unit = key.unit()
                target = candidate * 256 + j
                reply.append(key.affine(c, unit, -target * unit))
            key.rng.shuffle(reply)
            lanes = [key.dec(z) for z in reply]
            assert lanes.count(0) == int(s // 256 == candidate)
            assert all(not y or gcd(y, key.n) == 1 for y in lanes)
            checks += 1

    # One shared unit and a permutation still preserve ratios. In the simple
    # two-target version, differences (2,1) and (3,2) have disjoint ratios.
    def ratios(s):
        scaled = [s * 7 % key.n, (s - 1) * 7 % key.n]
        return {a * pow(b, -1, key.n) % key.n for a, b in (scaled, scaled[::-1])}

    assert ratios(2).isdisjoint(ratios(3))
    sign_lanes = WIDTH * 511 - 255
    print(
        f"signed_band_cases={checks} lanes={checks * 256} max_difference={2 * LIMIT + 255}"
        f" reuse_distinguishes=True signed_winner_zero_tests={sign_lanes}"
        f" signed_winner_bytes={768 * sign_lanes}"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("retain assertions, run without -O")
    phase_bound()
    intersection()
    signed_band()
