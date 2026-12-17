# SPDX-License-Identifier: Apache-2.0 OR MIT
"""Integer predicate for the 27B portable head and projected score bits.

This clear arithmetic control handles private witness values directly.
See docs/notes/syndropil/rounded-cells.md for the hiding obligations.
"""
from __future__ import annotations

import math
import random
import struct

SIGN = 1 << 31
INF = 0x7f800000
FRAC = (1 << 23) - 1
HEAD_DOT = 511 * 127 * 5120
HEAD_LIMIT = HEAD_DOT * ((1 << 26) - 1)


def parts(scale: int) -> tuple[int, int]:
    """Nonnegative finite binary32 bits -> significand and unit exponent."""
    if not 0 <= scale < INF:
        raise ValueError("expected finite scale with clear sign bit")
    exp = scale >> 23
    return (scale & FRAC) + ((exp != 0) << 23), max(exp, 1) - 150


def cut(b: int, g: int, width: int) -> int:
    """First n >= 0 with RN32(RN64(n * 2^g)) > float32_from_bits(b).

    The sentinel 2^width is one past the largest admissible magnitude.
    """
    if b == INF:
        return 1 << width
    q, e = parts(b)
    # Midpoint K * 2^(e-1), including the virtual neighbor of max finite.
    k = 2 * q + 1
    h = 54 - k.bit_length()
    odd = b & 1
    numerator = (k << h) + 1 - 2 * odd
    shift = e - 1 - h - g
    # The numerator is always odd and has exactly 54 bits.
    if shift >= width - 53:
        return 1 << width
    if shift >= 0:
        return (numerator << shift) + 1 - odd
    return (numerator >> min(-shift, 54)) + 1


def cell(word: int, g: int, width: int, multiplier: int = 1,
         limit: int | None = None) -> tuple[int, int]:
    """Inclusive integer interval with numerical score word, merging ±0.

    Domain |v| <= limit, |v * multiplier| < 2^width. Empty iff L > U.
    """
    b = word & (SIGN - 1)
    if not 0 <= word < 2 * SIGN or b > INF:
        raise ValueError("invalid or NaN score")
    if limit is None:
        limit = (1 << width) - 1
    if multiplier < 0 or limit < 0 or limit * multiplier >= 1 << width:
        raise ValueError("bad cell domain")

    def last_at_most(code: int) -> int:
        if multiplier == 0:
            return limit
        cap = min(cut(code, g, width) - 1, multiplier * limit)
        return cap // multiplier

    hi = last_at_most(b)
    if b == 0:
        return -hi, hi
    lo = 1 + last_at_most(b - 1)
    return (-hi, -lo) if word & SIGN else (lo, hi)


def head_cell(scale: int, word: int) -> tuple[int, int]:
    m, e = parts(scale)
    return cell(word, e - 38, 79, m, HEAD_LIMIT)


def winner(ticks: list[int], scale: int, index: int, word: int) -> bool:
    """Witness check. Only index is the released result. Ticks are A_j*d_j."""
    if not 0 <= index < len(ticks):
        return False
    lo, hi = head_cell(scale, word)
    # Bind the actual winning bits too, even when the numerical score is zero.
    if ticks[index] < lo or bool(word & SIGN) != (ticks[index] < 0):
        return False
    return all(-HEAD_LIMIT <= v <= HEAD_LIMIT and v <= (lo - 1 if j < index else hi)
               for j, v in enumerate(ticks))


def first_product(d: int, m: int) -> int:
    """RN64(d*m) as a signed integer, for |d|<2^30 and 0<=m<2^24."""
    if abs(d) >= 1 << 30 or not 0 <= m < 1 << 24:
        raise ValueError("unsupported dot or scale")
    z = d * m
    if abs(z) >= 1 << 53 and z & 1:
        z += (z & 3) - 2
    return z


def projected(d: int, scale: int, u: int, f: int, word: int) -> bool:
    """Exact output bits for a trunk row with registered scale u * 2^f."""
    if not (0 < u < 1 << 24 and -47 <= f <= -32):
        raise ValueError("bad compact coefficient")
    m, e = parts(scale)
    z = first_product(d, m) * u
    lo, hi = cell(word, e + f, 78)
    return lo <= z <= hi and bool(word & SIGN) == (d < 0)


# Independent floating-point reference and deterministic differential tests.
def bits(x: float) -> int:
    try:
        return int.from_bytes(struct.pack(">f", x), "big")
    except OverflowError:
        return INF | (SIGN if x < 0 else 0)


def value(word: int) -> float:
    return struct.unpack(">f", word.to_bytes(4, "big"))[0]


def reference(d: int, scale: int, u: int, f: int) -> int:
    return bits(float(d) * value(scale) * math.ldexp(u, f))


def boundaries() -> int:
    # Hit all binary32 exponent fields, including the power-of-two changes
    # of binary64 spacing in the subnormal range. Probe both sides of the cut.
    codes = {(e << 23) + frac for e in range(255)
             for frac in (0, 1, 2, FRAC - 1, FRAC)}
    codes.update((1 << i) + offset for i in range(23) for offset in (-1, 0, 1))
    count = 0
    for b in sorted(codes):
        q, e = parts(b)
        for shift in (-60, -54, -53, -29, -1, 0, 1, 24, 25, 26):
            g = e - 1 - (54 - (2*q + 1).bit_length()) - shift
            c = cut(b, g, 78)
            for n in (c - 1, c):
                if n == 1 << 78:
                    continue
                actual = bits(math.ldexp(float(n), g))
                assert (actual > b) == (n == c), (b, g, c, n, actual)
                count += 1
    return count


def controls() -> None:
    u = 3 << 22
    for sign in (-1, 1):
        # Removing the first RN64 changes an actual output bit.
        for d, m in [(566291827, 16777193), (640671411, 16777175)]:
            d *= sign
            s = bits(m)
            actual = reference(d, s, u, -38)
            skipped = bits(math.ldexp(float(d*m*u), -38))
            assert actual != skipped
            assert projected(d, s, u, -38, actual)
            assert not projected(d, s, u, -38, skipped)
        # Exact 3*d*m is one integer to either side of a binary32 midpoint.
        # RN64 pulls it onto that midpoint, changing the final RN32.
        for d, m, delta in [(206234213, 16777167, 1), (237901521, 16777029, -1)]:
            k, rem = divmod(3*d*m - delta, 1 << 29)
            assert rem == 0 and k % 4 == 2 - delta
            s = bits(m)
            actual = reference(sign*d, s, u, -38)
            one_round = bits(math.ldexp(float(sign*(3*d*m + 4*delta)), -16))
            assert actual != one_round
            assert winner([sign*d*u], s, 0, actual)
            assert not winner([sign*d*u], s, 0, one_round)
        # Lower ID has the smaller integer but wins the rounded tie.
        tick = sign * (1 << 24)
        pair = sorted([tick, tick + sign])
        assert winner(pair, bits(1 << 38), 0, bits(tick))
        assert not winner(pair, bits(1 << 38), 1, bits(tick))
    for scale in (0, 1):
        assert winner([-1, 1], scale, 0, SIGN)
        assert not winner([-1, 1], scale, 1, 0)
        assert not winner([-1, 1], scale, 0, 0)
    assert not winner([0, 1], bits(1 << 38), 0, bits(2))
    assert not winner([0, 1], bits(1 << 38), 0, bits(0))


def main() -> None:
    if not __debug__:
        raise RuntimeError("run without -O to enable test assertions")
    controls()
    total = boundaries()
    rng = random.Random(27)
    scales = [0, 1, FRAC, FRAC + 1, bits(1), INF - 1]
    corrections = 0
    draws = 5000
    rows = 8
    for i in range(draws):
        s = scales[i % len(scales)] if i % 7 == 0 else rng.randrange(INF)
        m, _ = parts(s)
        ticks, expected = [], []
        for _ in range(rows):
            d = rng.randint(-697866057, 697866057)
            u = rng.randrange(1 << 22, 1 << 24)
            f = rng.randint(-47, -32)
            y = reference(d, s, u, f)
            corrections += first_product(d, m) != d*m
            assert first_product(d, m) == int(float(d*m))
            assert projected(d, s, u, f, y)
            assert not projected(d, s, u, f, y ^ SIGN)
            assert not projected(d, s, u, f, y + (-1 if y & (SIGN-1) == INF else 1))

            d = rng.randint(-HEAD_DOT, HEAD_DOT)
            a = rng.randrange(1, 1 << 26)
            a >>= max(0, a.bit_length() - 24)
            a <<= rng.randrange(27 - a.bit_length())
            ticks.append(d * a)
            expected.append(reference(d, s, a, -38))
        best = max(range(rows), key=lambda j: value(expected[j]))
        for j, y in enumerate(expected):
            lo, hi = head_cell(s, y)
            assert lo <= ticks[j] <= hi
            assert winner(ticks, s, j, y) == (j == best)
            assert not winner(ticks, s, j, expected[best] ^ SIGN)
    print(f"{total} cut probes, {draws*rows} trunk outputs ({corrections} corrected), "
          f"{draws*rows} head outputs, {draws} first maxima, controls passed")


if __name__ == "__main__":
    main()
