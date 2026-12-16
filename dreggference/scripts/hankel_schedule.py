"""Exact binary-CRT schedules for the interactive SmallWood+ arithmetic screen.

For a test vector u, u^T H(s) x = <s, u*x>, with * polynomial product.
Reduce both factors modulo pairwise coprime binary polynomials f whose
degrees sum to at least h+n-1. Bilinear formulas inside each residue give

    u*x = sum_k C[k] * parity(A[k], u) * parity(B[k], x).

Here A, B and C are binary masks. C lifts a local output through CRT.
The identity survives scalar extension to GF(2^16), even if f splits there.
Therefore H(s)x = A^T diag(C s) B x. Prepare C s once per challenge.
No extra coins, field inversions, fixed scalar multiplications or messages.
This is a field-operation count, not a runtime or gas estimate.

Run with python3 hankel_schedule.py. Strip widths are upper bounds on tile
width, with 0 denoting the previous recursive algorithm. The direct and
assisted XOR totals include the indicated one-time seed setup costs (Gamma
only for direct, Gamma and B for assisted). Counts omit the common h*q
mask XORs and all circuit synthesis, transport, and non-matrix checks.
"""
from functools import cache
from random import Random
from math import comb, log2
from fractions import Fraction

from exit_smallwood import apply, cost, geometry, mul


# Polynomials over F_2, low coefficient first.
def times(a, b):
    acc = 0
    while b:
        acc ^= a << ((b & -b).bit_length()-1)
        b &= b-1
    return acc


def rem(x, f):
    while x.bit_length() >= f.bit_length():
        x ^= f << (x.bit_length()-f.bit_length())
    return x


@cache
def factors(length):
    # For these sizes trial division by earlier irreducibles suffices.
    found = []
    for f in range(2, 512):
        d = f.bit_length()-1
        if all(rem(f, g) for g in found if 2*(g.bit_length()-1) <= d):
            found.append(f)
    # Minimum rank among these subsets, with overshoot allowed.
    choices = {0: (0, ())}
    for f in found:
        d = f.bit_length()-1
        count = len(list(leaves(d)))
        for used, (rank, group) in list(choices.items()):
            size = min(length, used+d)
            option = (rank+count, group+(f,))
            if size not in choices or option < choices[size]:
                choices[size] = option
    if length not in choices:
        raise ValueError("tile requires irreducible factors above degree eight")
    return choices[length][1]


def remainders(n, f):
    masks = [0]*(f.bit_length()-1)
    for i in range(n):
        word = rem(1 << i, f)
        for j in range(len(masks)):
            masks[j] |= ((word >> j) & 1) << i
    return masks


def leaves(d):
    """Yield a shared input parity mask and an output polynomial weight."""
    if d == 1:
        yield 1, 1
        return
    if d in (3, 5):
        # Recover each off-diagonal pair from its sum product and two
        # diagonals, folding those diagonals into their output weights.
        for i in range(d):
            w = 1 << (2*i)
            for j in range(d):
                if i != j:
                    w ^= 1 << (i+j)
                if i < j:
                    yield (1 << i) ^ (1 << j), 1 << (i+j)
            yield 1 << i, w
        return
    half = (d+1)//2
    keep = (1 << d)-1
    for m, w in leaves(half):
        yield m, w ^ (w << half)
        if (m << half) & keep:
            yield (m << half) & keep, (w << half) ^ (w << (2*half))
        yield (m ^ (m << half)) & keep, w << half


def decomposition(h, n):
    length = h+n-1
    fs = factors(length)
    mod = 1
    for f in fs:
        mod = times(mod, f)
    left, right, offset = [], [], 0
    masks, lifts = [], []
    for f in fs:
        other = 1
        for g in fs:
            if f != g:
                other = times(other, g)
        inv = next(i for i in range(1, 1 << (f.bit_length()-1))
                   if rem(times(other, i), f) == 1)
        left.extend(remainders(h, f))
        right.extend(remainders(n, f))
        d = f.bit_length()-1
        for m, w in leaves(d):
            masks.append(m << offset)
            lifts.append(rem(times(times(other, inv), w), mod) & ((1 << length)-1))
        offset += d
    return left, right, masks, lifts


class Linear:
    """Balanced parity trees with shared subexpressions. Wire 0 is input 0."""
    def __init__(self, width, masks):
        self.width = width
        self.ops = []
        wires = {1 << i: i for i in range(width)}

        def wire(m):
            assert m
            if m not in wires:
                # Split at a dyadic boundary, maximizing opportunities for reuse.
                first = (m & -m).bit_length()-1
                last = m.bit_length()-1
                split = last & -(1 << ((first ^ last).bit_length()-1))
                low = m & ((1 << split)-1)
                pair = wire(low), wire(m ^ low)
                wires[m] = width+len(self.ops)
                self.ops.append(pair)
            return wires[m]

        self.outputs = [wire(m) for m in masks]
        # Reverse circuit adds all incoming contributions to a wire, with
        # the first contribution assigned. Every internal wire is used.
        self.transpose_xors = len(self.ops)+len(self.outputs)-width
        assert all(any(m & (1 << i) for m in masks) for i in range(width))

    def forward(self, words):
        assert len(words) == self.width
        values = list(words)
        for a, b in self.ops:
            values.append(values[a] ^ values[b])
        return [values[i] for i in self.outputs]

    def transpose(self, words):
        values = [None]*(self.width+len(self.ops))

        def add(i, x):
            values[i] = x if values[i] is None else values[i] ^ x

        for i, word in zip(self.outputs, words, strict=True):
            add(i, word)
        for i, (a, b) in enumerate(reversed(self.ops), 1):
            add(a, values[-i])
            add(b, values[-i])
        return values[:self.width]


@cache
def tile(h, n):
    a, b, m, c = decomposition(h, n)
    return Linear(h, a), Linear(n, b), Linear(len(a), m), Linear(n+h-1, c)


class Schedule:
    """Column strips share an output accumulator, with overlapping seed slices."""
    def __init__(self, h, n, strip):
        if min(h, n, strip) < 8 or 0 < n % strip < 8:
            raise ValueError("this screen requires at least 8 rows and 8 columns per strip")
        self.h, self.n = h, n
        self.parts = [tile(h, min(strip, n-i)) for i in range(0, n, strip)]
        self.setup = sum(len(c.ops) for _, _, _, c in self.parts)
        self.products = sum(len(c.outputs) for _, _, _, c in self.parts)
        self.xors = sum(len(b.ops)+a.transpose_xors+len(m.ops)+m.transpose_xors
                        for a, b, m, _ in self.parts)
        self.xors += h*(len(self.parts)-1)

    def prepare(self, seed, multiply=mul):
        assert len(seed) == self.n+self.h-1
        offset = 0
        weights = []
        for _, b, _, c in self.parts:
            weights.append(c.forward(seed[offset:offset+c.width]))
            offset += b.width

        def run(x):
            assert len(x) == self.n
            start = 0
            out = None
            for (a, b, m, _), w in zip(self.parts, weights, strict=True):
                v = b.forward(x[start:start+b.width])
                part = a.transpose(m.transpose(map(multiply, w, m.forward(v))))
                out = part if out is None else [i ^ j for i, j in zip(out, part, strict=True)]
                start += b.width
            return out
        return run


@cache
def recursive_xors(h, n):
    """Seed and online XORs for exit_smallwood.apply with hoisted seed work.

    Count first assignments as free, including the initial XOR into zero.
    """
    if min(h, n) == 1:
        return 0, h*(n-1)
    if h//2 != n//2:
        d = min(h, n)
        s, v = recursive_xors(d, d)
        if n > h:
            t, w = recursive_xors(h, n-d)
            return s+t, v+w+h
        t, w = recursive_xors(h-d, n)
        return s+t, v+w
    d = h//2
    s, v = recursive_xors(d, d)
    return 3*s+2*(2*d-1), 3*v+3*d+(n%2)*2*d+(h%2)*(n-1)


def check(schedule, rng):
    h, n = schedule.h, schedule.n
    # Pack all binary seed basis vectors into bitsets. Each binary x gives
    # binary right factors, so ordinary multiplication by 0 or 1 suffices.
    # Together these basis pairs check every coefficient of the bilinear map.
    basis = schedule.prepare([1 << i for i in range(n+h-1)], int.__mul__)
    x = [0]*n
    for j in range(n):
        x[j] = 1
        assert basis(x) == [1 << (i+j) for i in range(h)]
        x[j] = 0
    # Independent differential check in the actual field with seed reuse.
    seed = [rng.randrange(65536) for _ in range(n+h-1)]
    run = schedule.prepare(seed)
    for _ in range(3):
        x = [rng.randrange(65536) for _ in range(n)]
        expected, _ = apply(seed, x, h, False)
        assert run(x) == expected == apply(seed, x, h, True)[0]


def report():
    h, n, per = geometry(36)
    assert (h, n, per) == (34, 219, 28)
    b = 9
    rng = Random(20262880)  # reproducible arithmetic controls only

    @cache
    def counts(height, width, strip):
        if strip == 0:
            setup, xors = recursive_xors(height, width)
            return cost(height, width), xors, setup
        plan = Schedule(height, width, min(strip, width))
        check(plan, rng)
        return plan.products, plan.xors, plan.setup

    # One seed setup per matrix. Exclude the common h*q mask XORs, helper
    # work, challenge transport, authentication, hashes and memory traffic.
    print("gamma_strip b_strip wallets direct_mul direct_xor assisted_mul assisted_xor"
          " answer_bytes gamma_setup_xor b_setup_xor")
    for g_strip, b_strip in [(0, 0), (219, 56), (219, 14), (73, 14)]:
        gm, gx, gs = counts(h, n, g_strip)
        for wallets in (1, 2, 4, 8, 16, 22):
            q = wallets*per
            bm, bx, bs = counts(b, q, b_strip)
            print(g_strip, b_strip, wallets, q*gm, gs+q*gx,
                  b*gm+(n+h)*bm, gs+b*gx+bs+(n+h)*bx, 2*h*q, gs, bs)


def sampling_screen():
    """Conditional arithmetic. Count degree, helper and subset terms only."""
    print("t h b max_attempts minus_log2 direct_mul direct_xor assisted_mul assisted_xor answer_bytes")
    rng = Random(20261215)
    n = 219
    for t, h, b, attempts in [(28,34,9,1), (30,35,9,1), (34,37,10,65536)]:
        degree = Fraction(comb(2048,37+t), 65536**h)
        sampling = Fraction(comb(71+t,t), comb(2048,t))
        helper = Fraction(1, 65536**b)
        budget = attempts*(22*(degree+sampling)+helper)
        assert (budget*2**128 <= 1) == (t > 28)
        q = 22*t
        g, proj = Schedule(h,n,219), Schedule(b,q,56)
        check(g, rng)
        check(proj, rng)
        print(t,h,b,attempts,f"{-log2(budget):.5f}",g.products*q,g.setup+g.xors*q,
              g.products*b + proj.products*(h+n),
              g.setup + proj.setup + g.xors*b + proj.xors*(h+n), 2*h*q)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    report()
    sampling_screen()
