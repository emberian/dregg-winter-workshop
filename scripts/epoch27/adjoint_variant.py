"""Interactive, commitment-free sumchecks for public residual bilinear networks.

Run with NumPy and Python 3.10+. See docs/notes/adjoint-variant.md.
Each transcript is an interactive test. Offline replay with the same coins
only measures cost. It does not produce a noninteractive proof.
"""

import argparse
import random
import secrets
from copy import copy
from math import prod
from time import perf_counter

import numpy as np
from adjoint_chain import (
    P,
    Rejected,
    Shape,
    bits,
    cubic,
    equal,
    fold,
    mle,
    play,
    record,
    require,
    table,
)
from proof_arch import KronBank, factor_forward


class Fast(KronBank):
    """Use BLAS for bounded integer products. Preserve P before gating."""

    def apply(self, layer, x):
        _, branches, u, v, a, b = self.shape
        assert x.dtype == np.int64 and x.min() >= 0 and x.max() < P
        # Both GEMM stages have absolute sum <= rank*49*a*b*(P-1).
        assert self.left.shape[2] * 49 * a * b * (P - 1) < 2**53
        out = np.zeros((len(x), branches, self.out), np.int64)
        xx = x[:, : a * b].reshape(len(x), a, b).astype(float)
        for j in range(branches):
            z = factor_forward(
                xx,
                self.left[layer, j].astype(float),
                self.right[layer, j].astype(float),
            )
            out[:, j, : u * v] = z.reshape(len(x), u * v).astype(np.int64) % P
        return out


def layers(bank):
    """Views into a public KronBank, one for each local reduction."""
    result = []
    for i in range(bank.shape[0]):
        m = copy(bank)
        m.shape = (1, *bank.shape[1:])
        m.left, m.right = bank.left[i : i + 1], bank.right[i : i + 1]
        result.append(m)
    return result


def transposed(d, g):
    """D^T g for a general adjoint. Signed factors keep all sums in int64."""
    _, c, u, v, a, b = d.shape
    assert c == 1 and len(g) == d.out and g.min() >= 0 and g.max() < P
    dtype = float if isinstance(d, Fast) else np.int64
    assert d.left.shape[2] * 49 * u * v * (P - 1) < 2**53
    value = factor_forward(
        g[: u * v].reshape(u, v).astype(dtype),
        d.left[0, 0].transpose(0, 2, 1).astype(dtype),
        d.right[0, 0].transpose(0, 2, 1).astype(dtype),
    )
    out = np.zeros(d.inp, np.int64)
    out[: a * b] = value.ravel().astype(np.int64) % P
    return out


def project(bank, point):
    return np.asarray(bank.project(point), np.int64)


def forward(s, w, d, x, *, cache=True, corrupt=None):
    """One forward pass, retaining hidden vectors and optionally preactivations."""
    state = x.reshape(s.jobs, s.hidden)
    trace = []
    for i in range(s.layers):
        uv = w.apply(i, state)
        if i == corrupt:
            uv[0, 0, 0] = (int(uv[0, 0, 0]) + 1) % P
        if cache is not None:
            trace.append((state, uv if cache else None))
        t = (uv[:, 0] * uv[:, 1]) % P
        state = (state + d.apply(i, t)[:, 0]) % P
    return state.ravel(), trace


def fold_first(x, r):
    for a in r:
        x = fold(x, a)
    return x[0]


def mul_sum(a, b):
    """Modulo after each product, then reduce a vector of <2^32 residues."""
    return int(((a * b) % P).sum()) % P


def eval_jobs(mask, down, u, v, residual):
    # mask and residual index jobs only, down indexes gates only.
    products = ((u * v % P) * down % P).sum(axis=1)
    return mul_sum(mask, (products + residual) % P)


def eval_gates(weight, down, u, v, residual):
    return (weight * (mul_sum(u * v % P, down) + residual)) % P


def small_fold(x, t):
    n = len(x) // 2
    if t == 0:
        return x[:n]
    return (x[:n] + t * (x[n:] - x[:n])) % P


def first(mask, down, u, v, residual):
    """Cubic sumcheck over (job,gate). Carry the skip on gate zero."""
    jobs = []
    while len(mask) > 1:
        row = [
            eval_jobs(
                small_fold(mask, t),
                down,
                small_fold(u, t),
                small_fold(v, t),
                small_fold(residual, t),
            )
            for t in (0, 2, 3)
        ]
        r = yield row
        jobs.append(r)
        mask, u, v, residual = [fold(a, r) for a in (mask, u, v, residual)]
    u, v = u[0], v[0]
    skip = term = int(residual[0])
    gates = []
    while len(down) > 1:
        row = [
            eval_gates(
                int(mask[0]),
                small_fold(down, t),
                small_fold(u, t),
                small_fold(v, t),
                term * (1 - t),
            )
            for t in (0, 2, 3)
        ]
        r = yield row
        gates.append(r)
        term = term * (1 - r) % P
        down, u, v = [fold(a, r) for a in (down, u, v)]
    return jobs, gates, (int(u[0]), int(v[0]), skip)


def second(g, h):
    """Quadratic sumcheck on the hidden axis. Only the value of h is sent."""
    point = []
    while len(g) > 1:
        row = [mul_sum(small_fold(g, t), small_fold(h, t)) for t in (0, 2)]
        r = yield row
        point.append(r)
        g, h = fold(g, r), fold(h, r)
    return point, int(h[0])


def prove(s, w, d, trace, mode):
    r, h = yield
    g = table(h)
    for i in reversed(range(s.layers)):
        x, uv = trace[i]
        if uv is None:
            uv = w[i].apply(0, x)
        down = project(d[i], h) if mode == "point" else transposed(d[i], g)
        residual = (x * g % P).sum(axis=1) % P
        r, f, tips = yield from first(table(r), down, uv[:, 0], uv[:, 1], residual)
        mix, skip = yield tips
        g = (project(w[i], [mix] + f) + skip * g) % P
        if mode == "point":
            h, c = yield from second(g, fold_first(x, r))
            yield (c,)
            g = table(h)
    yield None


def quadratic(a, b, c, t):
    return (a + t * (b - a) + t * (t - 1) * (c - 2 * b + a) * pow(2, -1, P)) % P


def verify(s, w, d, x, y, proof, mode, coins):
    """No private trace, product witness or opening callback."""
    require(mode in ("point", "direct"), "mode")
    for data in (x, y):
        require(
            data.shape == (s.jobs * s.hidden,)
            and data.dtype == np.int64
            and data.min() >= 0
            and data.max() < P,
            "public",
        )

    def read(challenge, n):
        msg = proof.send(challenge)
        require(
            isinstance(msg, (list, tuple))
            and len(msg) == n
            and all(type(t) is int and 0 <= t < P for t in msg),
            "message",
        )
        return msg

    def draw():
        return coins()

    def reduce(claim, rounds, ask, degree):
        point = []
        for _ in range(rounds):
            a, *tail = read(ask, degree)
            ask = draw()
            point.append(ask)
            interpolate = cubic if degree == 3 else lambda v, t: quadratic(*v, t)
            claim = interpolate((a, (claim - a) % P, *tail), ask)
        return point, claim, ask

    b, f, h = map(bits, (s.jobs, s.gates, s.hidden))
    require(next(proof) is None, "init")
    r = [draw() for _ in range(b)]
    q = [draw() for _ in range(h)]
    g = table(q)
    claim = mle(y, r + q)
    ask = r.copy(), q.copy()
    for i in reversed(range(s.layers)):
        p, goal, ask = reduce(claim, b + f, ask, 3)
        u, v, c = read(ask, 3)
        a, z = p[:b], p[b:]
        down = d[i].open(q + z) if mode == "point" else mle(transposed(d[i], g), z)
        expected = equal(r, a) * (down * u * v + equal([0] * f, z) * c) % P
        require(expected == goal, "gate")
        r = a
        mix, skip = draw(), draw()
        claim = ((1 - mix) * u + mix * v + skip * c) % P
        ask = mix, skip
        if mode == "point":
            new, goal, ask = reduce(claim, h, ask, 2)
            (claim,) = read(ask, 1)
            val = (w[i].open([mix] + z + new) + skip * equal(q, new)) % P
            require(val * claim % P == goal, "projection")
            q = new
            ask = None
        else:
            g = (project(w[i], [mix] + z) + skip * g) % P
    require(proof.send(ask) is None, "finish")
    expected = (
        mle(x, r + q)
        if mode == "point"
        else mul_sum(fold_first(x.reshape(s.jobs, s.hidden), r), g)
    )
    require(claim == expected, "input")


def costs(s, mode):
    b, g, h = map(bits, (s.jobs, s.gates, s.hidden))
    point = int(mode == "point")
    messages = s.layers * (b + g + 1 + (h + 1) * point)
    words = s.layers * (3 * (b + g) + 3 + (2 * h + 1) * point)
    numerator = b + h + s.layers * (3 * (b + g) + 1 + 2 * h * point)
    return {
        "prover_messages": messages,
        "prover_words": words,
        "error_numerator": numerator,
    }


def fixture(jobs, full, fast=False):
    bank = Fast if fast else KronBank
    ab, uv = ((80, 64), (136, 128)) if full else ((3, 2), (3, 4))
    w = bank(64, 2, uv, ab, seed=1)
    d = bank(64, 1, ab, uv, seed=2)
    s = Shape(jobs, 64, w.out, w.inp)
    gen = random.Random(190)
    x = np.array(
        [
            gen.randrange(P) if i < prod(ab) else 0
            for _ in range(jobs)
            for i in range(w.inp)
        ],
        np.int64,
    )
    return s, w, d, x


def expect_rejection(s, w, d, x, y, proof, mode, tape):
    try:
        verify(s, w, d, x, y, proof, mode, iter(tape).__next__)
    except Rejected as reason:
        return str(reason)
    raise AssertionError("accepted altered statement")


def bench(jobs, modes, full, cache, fast):
    s, up, down, x = fixture(jobs, full, fast)
    w, d = layers(up), layers(down)
    # Warm one forward, then time a clear baseline that retains no trace.
    forward(s, up, down, x, cache=None)
    start = perf_counter()
    reference, _ = forward(s, up, down, x, cache=None)
    clear = perf_counter() - start
    start = perf_counter()
    y, trace = forward(s, up, down, x, cache=cache)
    fwd = perf_counter() - start
    assert np.array_equal(reference, y)
    if fast:
        # Cross-check each reconstructed intermediate with signed int64.
        def check(up, down):
            state = x.reshape(s.jobs, s.hidden)
            for i, (old, pair) in enumerate(trace):
                assert np.array_equal(state, old)
                uv = KronBank.apply(up, i, state)
                assert np.array_equal(
                    uv, pair if pair is not None else up.apply(i, state)
                )
                state = (
                    state + KronBank.apply(down, i, uv[:, 0] * uv[:, 1] % P)[:, 0]
                ) % P
            assert np.array_equal(state.ravel(), y)

        check(up, down)
    print(
        "clear seconds",
        clear,
        "captured seconds",
        fwd,
        "retained bytes",
        sum(a.nbytes for row in trace for a in row if a is not None),
        flush=True,
    )
    for mode in modes:
        msgs = []
        tape = []

        def draw(tape=tape):
            tape.append(secrets.randbelow(P))
            return tape[-1]

        start = perf_counter()
        verify(
            s,
            w,
            d,
            x,
            y,
            record(prove(s, w, d, trace, mode), msgs),
            mode,
            draw,
        )
        joint = perf_counter() - start
        start = perf_counter()
        verify(s, w, d, x, y, play(msgs), mode, iter(tape).__next__)
        local = perf_counter() - start
        stats = costs(s, mode)
        assert stats["prover_words"] == sum(len(m) for m in msgs[:-1])
        assert stats["prover_messages"] == len(msgs) - 1
        print(
            mode,
            stats,
            {"joint_s": joint, "verifier_s": local, "combined": (joint + fwd) / clear},
            flush=True,
        )
        wrong = y.copy()
        wrong[0] = (int(wrong[0]) + 1) % P
        expect_rejection(s, w, d, x, wrong, play(msgs), mode, tape)
        for bank in (up, down):
            old = bank.left[-1, 0, 0, 0, 0]
            bank.left[-1, 0, 0, 0, 0] = int(old == 0)
            expect_rejection(s, w, d, x, y, play(msgs), mode, tape)
            bank.left[-1, 0, 0, 0, 0] = old
        expect_rejection(
            s, w, d, x, y, play(msgs), mode, [(tape[0] + 1) % P, *tape[1:]]
        )
        broken = msgs.copy()
        broken[0] = list(broken[0])
        broken[0][0] = (broken[0][0] + 1) % P
        expect_rejection(s, w, d, x, y, play(broken), mode, tape)

        # If output is allowed to change after the initial challenges, a
        # two-coordinate edit preserves its evaluation and every message.
        row = table(tape[: bits(s.jobs) + bits(s.hidden)])
        edit = y.copy()
        edit[0], edit[1] = (y[0] + row[1]) % P, (y[1] - row[0]) % P
        assert not np.array_equal(y, edit)
        verify(s, w, d, x, edit, play(msgs), mode, iter(tape).__next__)

        # With another input, every gate check can pass. The last link
        # to X is the only test that distinguishes this experiment.
        bad_input = x.copy()
        bad_input[0] = (int(x[0]) + 1) % P
        assert (
            expect_rejection(s, w, d, bad_input, y, play(msgs), mode, tape) == "input"
        )
        if not full:
            for i in range(s.layers):
                wrong, altered = forward(s, up, down, x, corrupt=i)
                assert not np.array_equal(wrong, y)
                # Recompute the complete suffix honestly on the edited
                # state and build a fresh argument for this wrong answer.
                expect_rejection(
                    s, w, d, x, wrong, prove(s, w, d, altered, mode), mode, tape
                )
            print(
                "rejected a changed preactivation at every layer with recomputed suffix"
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", type=int, choices=(1, 2, 4, 8, 16))
    parser.add_argument("--mode", choices=("point", "direct", "both"), default="both")
    parser.add_argument("--recompute", action="store_true")
    parser.add_argument("--blas", action="store_true")
    opts = parser.parse_args()
    if not __debug__:
        raise SystemExit("requires assertions")
    bench(
        opts.full or 4,
        ["point", "direct"] if opts.mode == "both" else [opts.mode],
        bool(opts.full),
        not opts.recompute,
        opts.blas,
    )
