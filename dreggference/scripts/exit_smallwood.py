"""Partial arithmetic cost for an illustrative SmallWood+ LCS, paper 2026/2880.

No opening, gas estimate or proof of security. Count GF(2^16) multiplications
for dense and Toeplitz challenge matrices. The latter is a proposed change.
"""
from functools import cache
from itertools import product
from math import ceil, comb, log2
from random import Random

N = 2048
BITS = 128
# 19 permutations and four groups. Only CICO inputs and checkpoint states.
WORDS = 19 * (1344 + 3 * 1600) // 16


def geometry(s):
    # Equations (5), LCS query error and section 4 size formulas.
    for q in range(1, 200):
        dp, dq = s+q-1, 2*s+q-1
        if (comb(dq, q) << BITS) <= comb(N, q):
            break
    else:
        raise ValueError("no admissible query count in this screen")
    h = ceil((BITS+log2(comb(N, dp+2)))/16)
    assert (comb(N, dp+2) << BITS) <= (1 << (16*h))
    cols = ceil(WORDS/s) + 8*ceil((dq+1)/(dp+1))
    return h, cols, q


def mul(x, y):
    # Polynomial basis modulo X^16+X^12+X^3+X+1.
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x = (x << 1) ^ (0x1100B if x >> 15 else 0)
    return z


@cache
def cost(h, n):
    if not h or not n:
        return 0
    if h == 1 or n == 1:
        return h*n
    if h//2 != n//2:
        d = min(h, n)
        return cost(d, d) + cost(h-d, n) + cost(h, n-d)
    # Split the largest even square, peel any remaining column and row.
    return 3*cost(h//2, n//2) + (h%2)*n + (n%2)*(h-h%2)


def apply(seed, vector, h, structured):
    """Hankel form of a Toeplitz matrix, reversing the input column order."""
    n = len(vector)
    assert len(seed) == h+n-1
    if not structured or h == 1 or n == 1:
        out = [0]*h
        for i in range(h):
            for j in range(n):
                out[i] ^= mul(seed[i+j], vector[j])
        return out, h*n
    # A Hankel split has equal off-diagonal blocks only for square blocks.
    a, b = h//2, n//2
    l = a+b-1
    def sub(offset):
        return seed[offset:offset+l]

    def plus(x, y):
        return [i ^ j for i, j in zip(x, y, strict=True)]

    lo, hi = vector[:b], vector[b:2*b]
    # The three-product identity works if the two off-diagonals agree.
    # Split the wider or taller dimension into squares first.
    if a != b:
        d = min(h, n)
        if n > h:
            x, cx = apply(seed[:2*d-1], vector[:d], h, True)
            y, cy = apply(seed[d:], vector[d:], h, True)
            return plus(x, y), cx+cy
        x, cx = apply(seed[:2*d-1], vector, d, True)
        y, cy = apply(seed[d:], vector, h-d, True)
        return x+y, cx+cy

    mid, cm = apply(sub(a), plus(lo, hi), a, True)
    x, cx = apply(plus(sub(0), sub(a)), lo, a, True)
    y, cy = apply(plus(sub(a+b), sub(a)), hi, a, True)
    out = plus(mid, x) + plus(mid, y)
    count = cm+cx+cy
    if n%2:
        for i in range(2*a):
            out[i] ^= mul(seed[i+2*b], vector[-1])
            count += 1
    if h%2:
        tail, extra = apply(seed[2*a:], vector, 1, False)
        out += tail
        count += extra
    return out, count


def test():
    # Each nonzero binary input gives all possible outputs equally often.
    for h, n in product(range(1, 5), repeat=2):
        for vector in product(range(2), repeat=n):
            if not any(vector):
                continue
            freq = {}
            for seed in product(range(2), repeat=h+n-1):
                out, _ = apply(seed, vector, h, False)
                key = tuple(out)
                freq[key] = freq.get(key, 0)+1
            assert len(freq) == 2**h and set(freq.values()) == {2**(n-1)}
    rng = Random(20262880)
    for s in [32, 36, 64, 89, 128]:
        h, n, q = geometry(s)
        seed = [rng.randrange(65536) for _ in range(h+n-1)]
        for _ in range(q):
            col = [rng.randrange(65536) for _ in range(n)]
            actual, used = apply(seed, col, h, True)
            assert actual == apply(seed, col, h, False)[0] and used == cost(h, n)
        print(f"width={s} rows={h} cols={n} queries={q} "
              f"dense={q*h*n} structured={q*used} challenge_words={h+n-1}")
    for f in (1, 2, 4, 8):
        cells = 19*(1344+(f-1)*1600)//16
        print(f"flatten={f} checkpoint_and_input_cells={cells}")
    for size in [37900, 41300, 45000, 49475]:
        print(f"bytes={size} floor={21000+40*size} "
              f"verification_allowance={2000000-21000-16*size-87384}")


def verify_vectors(path):
    count = 0
    with open(path) as lines:
        for line in lines:
            n, h, *words = map(int, line.split())
            assert len(words) == 2*(n+h)-1
            vector = words[:n]
            seed = words[n:-h]
            assert apply(seed, vector, h, False)[0] == words[-h:]
            assert apply(seed, vector, h, True)[0] == words[-h:]
            count += h
    assert count == 46
    print(count, "Lean output words matched direct and recursive products")


def verify_answers(gamma, opened, answers, draw, h, b):
    """One fixed job. Columns contain already opened (P, M) only.

    The interactive verifier draws fresh *after* fixing every record and answer.
    Cost excludes authentication, transcript, reconstruction and terminal work.
    """
    # The verifier owns draw. Snapshot even mutable caller buffers before
    # requesting verifier coins. This models an interactive checker only.
    gamma = tuple(gamma)
    opened = tuple((tuple(p), tuple(m)) for p, m in opened)
    answers = tuple(tuple(r) for r in answers)
    n = len(gamma)-h+1
    q = len(opened)
    if min(h, b, n, q) <= 0 or len(answers) != q:
        raise ValueError("inconsistent matrix dimensions")
    if any(len(p) != n or len(m) != h for p, m in opened) or any(len(r) != h for r in answers):
        raise ValueError("incomplete column")
    def check_words(words):
        if not all(type(x) is int and 0 <= x < 65536 for x in words):
            raise ValueError("non-canonical field word")

    check_words(gamma)
    for (p, m), r in zip(opened, answers, strict=True):
        check_words(p)
        check_words(m)
        check_words(r)
    fresh = tuple(draw(q+b-1))
    if len(fresh) != q+b-1:
        raise ValueError("wrong second challenge size")
    check_words(fresh)
    # B projects the columns. Use linearity to project R-M just once.
    values = [apply(fresh, col, b, True)[0] for col in zip(*(p for p, _ in opened), strict=True)]
    residual = [tuple(x ^ y for x, y in zip(r, m, strict=True))
                for r, (_, m) in zip(answers, opened, strict=True)]
    expected = [apply(fresh, col, b, True)[0] for col in zip(*residual, strict=True)]
    for v, r in zip(zip(*values, strict=True), zip(*expected, strict=True), strict=True):
        if tuple(apply(gamma, v, h, True)[0]) != r:
            return False
    return True


def tightness_test():
    # Binary subfield. For each nonzero error on one row, exactly 4 of
    # the 16 two-row seeds accept. With late choice some error always works.
    zeros = [([0], [0])]*3
    seeds = list(product(range(2), repeat=4))
    possible = set()
    for err in product(range(2), repeat=3):
        if not any(err):
            continue
        accepted = {s for s in seeds if verify_answers(
            (0,), zeros, [(x,) for x in err], lambda _, s=s: s, 1, 2)}
        assert len(accepted) == 4
        possible |= accepted
    assert possible == set(seeds)
    mutable = [[1], [0], [0]]

    def reveal(_):
        mutable[0][0] = 0
        return (1, 0, 0, 0)

    assert not verify_answers((0,), zeros, mutable, reveal, 1, 2)
    assert mutable[0][0] == 0
    for x in (-1, 65536):
        try:
            verify_answers((0,), zeros, [(x,), (0,), (0,)], reveal, 1, 2)
        except ValueError:
            pass
        else:
            raise AssertionError("non-canonical answer accepted")
    print("Binary exhaustive check: fixed errors 4/16 each, adaptive union 16/16")


def team_test():
    tightness_test()
    # The same two-row Hankel matrix on independent unit vectors
    # has only 8 joint images. A dense binary matrix has all 16.
    vectors = ([1, 0], [0, 1])
    joint = {tuple(tuple(apply(seed, v, 2, False)[0]) for v in vectors)
             for seed in product(range(2), repeat=3)}
    assert len(joint) == 8 and all(x[1] == y[0] for x, y in joint)
    # A challenge-dependent vector and the zero vector both fail the premise.
    assert apply([1, 1], [1, 1], 1, False)[0] == [0]
    assert apply([7, 9, 2], [0, 0], 2, False)[0] == [0, 0]
    rng = Random(1341)  # Reproducible arithmetic test, never a real challenge.
    rand = lambda n: tuple(rng.randrange(65536) for _ in range(n))
    h, n, per = geometry(36)
    assert (h, n, per) == (34, 219, 28)
    b, wallets = 9, 22
    q = wallets*per
    # Same two terms as SmallWoodExtract.team_extraction, multiplied
    # through by 65536^(h+b). Count a whole adaptive answer as one test.
    def fits(size, rows):
        return ((size*comb(N, 65)*65536**rows + 65536**h) << BITS) <= 65536**(h+rows)
    assert fits(22, 9) and not fits(23, 9) and not fits(1, 8)
    gamma = rand(n+h-1)
    opened = tuple((rand(n), rand(h)) for _ in range(q))
    answers = tuple(tuple(x ^ y for x, y in zip(apply(gamma, p, h, True)[0], m, strict=True))
                    for p, m in opened)
    # Only demonstration inputs and opened messages are used here.
    assert verify_answers(gamma, opened, answers, rand, h, b)
    for size in (1, 2, 4, 8, 16, 22):
        cols = size*per
        direct = cols*cost(h, n)
        shared = b*cost(h, n) + (n+h)*cost(b, cols)
        print(f"wallets={size} direct={direct} assisted={shared} extra_bytes={2*h*cols}")
    # Two different wallets' errors cancel exactly in a naive sum.
    def change(r):
        return (r[0] ^ 7, *r[1:])

    wrong = (change(answers[0]), *answers[1:-1], change(answers[-1]))
    assert (wrong[0][0] ^ wrong[-1][0]) == (answers[0][0] ^ answers[-1][0])
    assert not verify_answers(gamma, opened, wrong, rand, h, b)
    try:
        verify_answers(gamma, opened, answers[:-1], rand, h, b)
    except ValueError:
        pass
    else:
        raise AssertionError("missing answer accepted")
    # A replacement can recompute from the opened data. Recheck a single
    # contribution by the original computation if the group check fails.
    for j in (0, q-1):
        p, m = opened[j]
        direct = tuple(x ^ y for x, y in zip(apply(gamma, p, h, False)[0], m, strict=True))
        assert direct == answers[j] and direct != wrong[j]
    print("Joint distribution, cancellation, missing answer and replacement controls passed")


if __name__ == "__main__":
    import argparse
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--team", action="store_true")
    parser.add_argument("--vectors")
    args = parser.parse_args()
    if args.vectors:
        verify_vectors(args.vectors)
    test()
    if args.team:
        team_test()
