#!/usr/bin/env python3
"""Clear arithmetic falsifier and payload model for docs/notes/softmax-buckets.md."""
from math import exp, sqrt, fsum, ceil

G, T, D = 4, 8192, 256
H, F, TICK = 1/16, 12, 1/65536
PAD = 1/1024


def proposal(score, neighbor, jitter):
    # Representative allowed tick roundings. At an exact knot the window cannot advance.
    t = round(score / TICK) + jitter
    b, dx = divmod(t, 1 << F)
    if neighbor and dx:
        b, dx = b + 1, dx - (1 << F)
    knot = b * H
    assert -128 <= knot < 128 and abs(t * TICK - score) < 2 * TICK
    strip = b // 128
    # Interpolate the exponential for this knot's strip on BOTH sides.
    center = exp(knot - 8 * (strip + 1))
    a = sqrt(3) / 2
    left, right = center * exp(-a * H), center * exp(a * H)
    coefs = center, (right-left)/(2*a), (right+left-2*center)/(2*a*a)
    raw = sum(round(c * 2**(54-F*j)) * dx**j for j, c in enumerate(coefs))
    assert 0 < raw < (1 << 55)
    return b // 32, strip, round(raw / 2**26)


def private_factors(parts):
    """Clear simulation of the three blocks, exact zero flags and linear selector."""
    counts = [[0]*128 for _ in range(3)]
    for i, (j, _, _) in enumerate(parts):
        counts[i//2731][j+64] += 1
    present = [1]*128 + [0]
    for b in range(1, 128):
        suffix = [sum(block[b:]) for block in counts]
        assert max(suffix) < 4096
        x, y, z = [int(c == 0) for c in suffix]
        present[b] = 1 - x*y*z
    winner = [x-y for x, y in zip(present, present[1:])]
    assert sum(winner) == 1 and min(winner) == 0
    assert winner.index(1)-64 == max(p[0] for p in parts)
    return [sum(winner[j+64]*round(2**30*exp(8*(l+1)-2*(j+1)-PAD))
                for j in range(4*l, 64)) for l in range(-16, 16)]


def row(scores, neighbor, jitter):
    parts = [proposal(s, neighbor, jitter) for s in scores]
    shift = 2 * (1 + max(p[0] for p in parts)) + PAD
    assert max(scores) <= shift < max(scores) + 2 + H + PAD + 2*TICK
    factors = private_factors(parts)
    out = []
    for _, strip, mantissa in parts:
        factor = factors[strip+16]
        assert factor == round(2**30 * exp(8 * (strip + 1) - shift))
        product = mantissa * factor
        assert 0 <= product < (1 << 58)
        out.append(round(product / 2**30))
    assert (1 << 25) <= sum(out) < (1 << 42)
    max_score = max(scores)
    exact = [exp(s - max_score) for s in scores]
    den, ref = sum(out), fsum(exact)
    return fsum(abs(x/den - y/ref) for x, y in zip(out, exact))


def payload(k, f, n):
    # rnsspline::gate_bytes, quadratic or one tick, 4 views, 4096 gate cap
    bits, extra, length = (f+2, 4, 3) if f else (1, 1, 1)
    keys = 2*(8+16*(k+1)+32*length)
    per = keys + 32*bits + 80 + 8*(16*(bits+extra)+8*(6*bits+10*extra))
    return per*n + (256+8*80)*ceil(n/4096)


if __name__ == "__main__":
    rows = [[s]*T for s in (-127, -8.5, 26, 127)]
    rows += [[s]+[s-gap]*(T-1) for s in (-8.5, 0, 7.99999, 26, 127)
             for gap in (8, 16, 21, 24, 32)]
    rows += [[((i*997)%8192 - 4096) / 33 for i in range(T)],
             [1.99999, 2.00001, 7.99999, 8.00001]*(T//4)]
    errors = [row(r, w, j) for r in rows for w in (False, True) for j in (-1, 0, 1)]
    print(f"{len(errors)} synthetic rows, max probability L1 {max(errors):.8g}")
    assert max(errors) < 1e-3
    # Without tying both outputs to the same knot, the two sides of zero
    # would scale a score just below zero by exp(-8) in the upgraded window.
    assert proposal(-TICK, False, 0)[1] == -1
    assert proposal(-TICK, True, 0)[1] == 0
    n = G*T
    print("Zm aggregate bytes before framing and flush")
    print("ReLU tree", sum(payload(12,0,G*(T>>i)) for i in range(1,14)))
    for name, p in [("exp at width 256",payload(11,13,n)), ("mantissa",payload(12,12,n)),
                    ("counts",payload(12,0,G*3*127)), ("strip replication",48*n*32),
                    ("factor replication",48*G*32), ("factor output authentication",48*n),
                    ("extra truncation",80*n)]:
        print(name, p)
