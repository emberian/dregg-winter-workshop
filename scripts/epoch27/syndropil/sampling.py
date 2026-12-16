"""Exact finite Gumbel readout on a synthetic recurrent Walsh/GroupSort trajectory.

No cryptography. Random is a reproducible fixture, not a randomness ceremony.
"""
from decimal import Decimal, localcontext
from fractions import Fraction
from json import dumps
from pathlib import Path
from random import Random
from sys import path

path.insert(0, str(Path(__file__).resolve().parents[1]))
from sort_energy import norm, walsh, winner

WIDTH, DEPTH, DRAWS, VOCAB, TEMP = 128, 64, 64, 16, 256
M, SCALE = 1 << 16, 1 << 24


def gumbel_table():
    # Enclose each correctly rounded Decimal ln by adjacent representables.
    # The midpoint, nearest integer and half-cell edges are exact here.
    with localcontext() as ctx:
        ctx.prec = 30
        result = []
        for word in range(M):
            u = Decimal(2 * word + 1) / (2 * M)
            a = -u.ln()
            lo = (-a.next_plus().ln()).next_minus()
            hi = (-a.next_minus().ln()).next_plus()
            tick = round(lo * SCALE)
            assert (2*tick-1) / Decimal(2*SCALE) < lo <= hi < (2*tick+1) / Decimal(2*SCALE)
            assert -(1 << 31) <= tick < 1 << 31
            result.append(tick)
        return result


def layer(x, indices, signs, rounded):
    z = [x[j] * s for j, s in zip(indices, signs)]
    out, spills, charge = [], 0, 0
    for i in range(0, WIDTH, 4):
        v = walsh(z[i:i+4])
        for a, b in (v[:2], v[2:]):
            h, l = max(a,b), min(a,b)
            if rounded:
                h, l, t = (h+1)//2, l//2, a % 2
                assert 2*(h+l) == a+b and 2*h-t >= max(a,b)
                spills += t
                charge += 4*t*(h-l) - 2*t*t
            out.extend((h,l))
    return out, spills, charge


def scores(x, denominator, noise):
    return [a*SCALE + TEMP*denominator*g for a,g in zip(x, noise)]


def run():
    if not __debug__:
        raise RuntimeError("checks require assertions")
    rng = Random(5016)
    layers = [(rng.sample(range(WIDTH), WIDTH), rng.choices((-1,1), k=WIDTH))
              for _ in range(DEPTH)]
    start = [rng.randint(-511,511) for _ in range(WIDTH)]
    table = gumbel_table()
    assert all(a <= b for a, b in zip(table, table[1:]))
    tape = [[table[rng.randrange(M)] for _ in range(VOCAB)] for _ in range(DRAWS)]
    # The exact oracle is independent of proposal precision. Every unrounded
    # layer doubles the denominator. The previous ID rotates the carried state.
    oracle, x, prev = [], start, 0
    for t, noise in enumerate(tape, 1):
        x = x[prev:] + x[:prev]
        for indices, signs in layers:
            x, _, _ = layer(x, indices, signs, False)
        den = 1 << (t*DEPTH)
        assert norm(x) == norm(start)*den*den
        prev = winner(scores(x, den, noise))
        oracle.append((prev, x))
    rows = []
    for frac in (0, 4, 8, 10, 12, 14, 16):
        unit = 1 << frac
        y = [a*unit for a in start]
        initial = norm(y)
        spills = charge = matches = passes = prev = 0
        prefix = DRAWS
        for t, (noise, (truth, x)) in enumerate(zip(tape, oracle), 1):
            y = y[prev:] + y[:prev]
            for indices, signs in layers:
                y, m, c = layer(y, indices, signs, True)
                spills += m
                charge += c
            assert 4*(norm(y)-initial) == charge
            # Independent oracle check on the propagated bound in tick units.
            n = t*DEPTH
            assert 2*norm([(a << n)-b*unit for a,b in zip(y,x)]) <= (n*spills << (2*n))
            s = scores(y, unit, noise)
            a, b = sorted(s, reverse=True)[:2]
            accept = (a-b)**2 > SCALE**2*n*spills
            right = winner(s) == truth
            assert not accept or right
            if not accept:
                prefix = min(prefix, t-1)
            matches += right
            passes += accept
            # On abstention the exact oracle supplies the token, never a new
            # random word. Continue the proposal with the entire old budget.
            prev = truth
        rows.append(dict(fractional_bits=frac, matches=matches, certified=passes,
                         uninterrupted_prefix=prefix, spills=spills))
    # Uniform reference versus moving the last atom to the first.
    # Midpoints avoid endpoint conventions. One in V units moves, yet every
    # shared quantile except the first changes its token.
    p, q = [1]*VOCAB, [2]+[1]*(VOCAB-2)+[0]
    def draw(mass, k):
        return next(i for i in range(len(mass)) if sum(mass[:i+1]) > k)
    changes = sum(draw(p,k) != draw(q,k) for k in range(VOCAB))
    assert changes == VOCAB-1
    # At equality the reference can tie, preferring a different ID.
    assert winner([0,0]) != winner([-1,1])
    assert 2**2 == 2*norm([-1,1])
    # Uniform over unseen histories too. Use e > 2.718 and rational
    # comparisons for the displayed upper bounds, independent of the tape.
    epsilon = VOCAB*(Fraction(1,2*M) + Fraction(1000,2718*2*SCALE))
    finite_tv = 1-(1-epsilon)**DRAWS
    ideal_kl = Fraction(sum((t*DEPTH)**2*(WIDTH//2) for t in range(1,DRAWS+1)),
                        2*(1 << 12)**2*4*TEMP**2)
    assert epsilon < Fraction("0.00012225") and finite_tv < Fraction("0.00780")
    assert ideal_kl < Fraction("0.00266552") and ideal_kl/2 < Fraction("0.03651")**2
    print(dumps(dict(seed=5016, width=WIDTH, depth=DEPTH, draws=DRAWS,
                     vocab=VOCAB, temperature=TEMP, table_size=M, scale=SCALE,
                     cdf_changes=changes, uniform_ideal_kl_f12=float(ideal_kl),
                     finite_tv_bound=float(finite_tv), results=rows), indent=2))


if __name__ == "__main__":
    run()
