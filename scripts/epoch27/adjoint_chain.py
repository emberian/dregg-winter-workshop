"""Residual bilinear network over M31, three sumchecks and three ideal openings.

Run python3 -B scripts/epoch27/adjoint_chain.py [--full JOBS] with NumPy.
See docs/notes/cox-adjoint.md for the
relation and costs. The verifier receives public X,Y and oracle access to
the pinned model W,D and the sole witness T. Random coins are deterministic
for tests. The ideal T opening scans the whole table. Structured public
weights are evaluated directly from the factors in proof_arch.py.
"""

import random
import sys
from dataclasses import dataclass
from itertools import product
from math import prod
from time import perf_counter

import numpy as np

P = 2**31 - 1


def bits(n):
    if n < 1 or n & (n - 1):
        raise ValueError("use positive powers of two")
    return n.bit_length() - 1


def weights(point):
    out = [1]
    for r in point:
        out = [v * b % P for v in out for b in (1 - r, r)]
    return out


def table(point):
    out = np.ones(1, dtype=np.int64)
    for r in point:
        out = (
            np.multiply.outer(out, np.asarray([1 - r, r], dtype=np.int64)).reshape(-1)
            % P
        )
    return out


def equal(x, y):
    """Multilinear extension of equality on two Boolean arguments."""
    return prod(((1 - i) * (1 - j) + i * j) % P for i, j in zip(x, y, strict=True)) % P


def before(x, y):
    """Multilinear extension of strict unsigned comparison, MSB first."""
    same = 1
    less = 0
    for i, j in zip(x, y, strict=True):
        less = (less + same * (1 - i) * j) % P
        same = same * ((1 - i) * (1 - j) + i * j) % P
    return less


def binary(i, n):
    return [(i >> b) & 1 for b in reversed(range(bits(n)))]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True)) % P


def fold(v, t):
    n = len(v) // 2
    return (v[:n] + (v[n:] - v[:n]) * t) % P


def mle(v, point):
    if isinstance(v, np.ndarray):
        assert len(v) == 1 << len(point)
        return int(combine(v, point)[0])
    return dot(v, weights(point))


def combine(v, point):
    """Fold the leading axes. Keep all suffix coordinates."""
    v = np.asarray(v, dtype=np.int64)
    for t in point:
        v = fold(v, t)
    return v


@dataclass(frozen=True)
class Shape:
    jobs: int
    layers: int
    gates: int
    hidden: int

    def rounds(self):
        b, l, f, h = map(bits, (self.jobs, self.layers, self.gates, self.hidden))
        return b + l + f, l + h, l + f


@dataclass(frozen=True)
class Oracle:
    w: object  # [layer, branch, gate, hidden]
    d: object  # [layer, hidden, gate]
    t: tuple | np.ndarray  # [job, layer, gate]

    def open(self, which, point):
        obj = getattr(self, which)
        if which != "t" and not isinstance(obj, tuple):
            return obj.open(point)
        return mle(obj, point)

    def project(self, which, axes, point):
        obj = getattr(self, which)
        if not isinstance(obj, tuple):
            return obj.project(point)
        l, outputs, inputs = axes
        vec = weights(point)
        stride = outputs * inputs
        return [
            dot(vec, obj[i * stride + k : (i + 1) * stride : inputs])
            for i, k in product(range(l), range(inputs))
        ]


def run_model(s, x, w, d, *, skip=None):
    """Column vectors. 'skip' corrupts one input without updating the residual."""
    b, l, f, h = s.jobs, s.layers, s.gates, s.hidden
    u, v, t, a, y = [], [], [], [], []
    for j in range(b):
        state = list(x[j * h : (j + 1) * h])
        for i in range(l):
            src = state.copy()
            if skip == (j, i):
                src[0] = (src[0] + 1) % P
            a.extend(src)
            offset = i * 2 * f * h
            uv = [dot(w[k : k + h], src) for k in range(offset, offset + 2 * f * h, h)]
            u.extend(uv[:f])
            v.extend(uv[f:])
            tt = [a1 * a2 % P for a1, a2 in zip(uv[:f], uv[f:], strict=True)]
            t.extend(tt)
            for k in range(h):
                q = (i * h + k) * f
                state[k] = (state[k] + dot(d[q : q + f], tt)) % P
        y.extend(state)
    return tuple(y), Oracle(tuple(w), tuple(d), tuple(t)), (u, v, a)


def cubic(values, t):
    a, b, c, d = values
    return (
        a
        + t * (b - a)
        + t * (t - 1) * (c - 2 * b + a) * pow(2, -1, P)
        + t * (t - 1) * (t - 2) * (d - 3 * c + 3 * b - a) * pow(6, -1, P)
    ) % P


def reduce_prover(tables, func):
    """Send evaluations at 0,2,3. The verifier reconstructs the value at 1."""
    point = []
    tables = [np.asarray(t, dtype=np.int64) for t in tables]
    # Reduce every product of two field elements before another multiply.
    # Each reduced summand is below 2^31, and each table has <2^32 entries.
    assert len(tables[0]) < 2**32 and all(t.shape == tables[0].shape for t in tables)
    for _ in range(bits(len(tables[0]))):
        row = []
        for t in (0, 2, 3):
            partial = [fold(a, t) for a in tables]
            row.append(int((func(*partial) % P).sum()) % P)
        r = yield row
        point.append(r)
        tables = [fold(a, r) for a in tables]
    return point, [int(u[0]) for u in tables]


def prove(s, oracle, trace, *, link=1):
    """Interactive prover. Only verifier challenges enter via send()."""
    l, f, h = s.layers, s.gates, s.hidden
    u, v, a = trace
    rho = yield
    p, (_, ur, vr, tr) = yield from reduce_prover(
        (table(rho), u, v, oracle.t), lambda e, u, v, t: e * ((u * v) % P - t)
    )
    mix = yield (ur, vr, tr)
    j0 = bits(s.jobs)
    rj, rl, rf = p[:j0], p[j0 : j0 + bits(l)], p[j0 + bits(l) :]
    projected = oracle.project("w", (l, 2 * f, h), [mix] + rf)
    mask = np.repeat(weights(rl), h)
    q, (_, _, hidden) = yield from reduce_prover(
        (mask, projected, combine(a, rj)), lambda e, w, a: (e * w % P) * a
    )
    delta, eps = yield (hidden,)
    ql, qh = q[: bits(l)], q[bits(l) :]
    down = oracle.project("d", (l, h, f), qh)
    mask = np.repeat(
        [(link * before(binary(i, l), ql) + delta) % P for i in range(l)], f
    )
    yield from reduce_prover(
        (mask, down, combine(oracle.t, rj), table(rl + rf)),
        lambda e, d, t, g: ((e * d % P + eps * g % P) % P) * t,
    )
    yield None


class Rejected(Exception):
    pass


def require(condition, stage):
    if not condition:
        raise Rejected(stage)


def verify(s, x, y, opening, proof, rng, *, link=1):
    """No direct access to weights, products or hidden activations."""

    def draw():
        return rng.randrange(P)

    def send(t, n):
        msg = proof.send(t)
        require(
            isinstance(msg, (list, tuple))
            and len(msg) == n
            and all(type(v) is int and 0 <= v < P for v in msg),
            "malformed",
        )
        return msg

    def reduce(claim, rounds, first):
        point = []
        ask = first
        for _ in range(rounds):
            a, c, d = send(ask, 3)
            ask = draw()
            claim = cubic((a, (claim - a) % P, c, d), ask)
            point.append(ask)
        return point, claim, ask

    require(link in (0, 1), "link flag")
    require(
        len(x) == len(y) == s.jobs * s.hidden
        and all(type(v) is int and 0 <= v < P for v in (*x, *y)),
        "public",
    )
    nr, nq, nz = s.rounds()
    j, l = bits(s.jobs), bits(s.layers)
    require(next(proof) is None, "start")
    rho = [draw() for _ in range(nr)]
    r, expected, reply = reduce(0, nr, rho)
    ur, vr, tr = send(reply, 3)
    require(expected == equal(rho, r) * (ur * vr - tr) % P, "product")
    rj, rl, rf = r[:j], r[j : j + l], r[j + l :]
    mix = draw()
    q, expected, reply = reduce(((1 - mix) * ur + mix * vr) % P, nq, mix)
    (hidden,) = send(reply, 1)
    ql, qh = q[:l], q[l:]
    w = opening("w", ql + [mix] + rf + qh)
    require(expected == equal(rl, ql) * w * hidden % P, "up")
    # The same rj and qh are uniform independent challenges for the fixed
    # public output. Reusing them is essential for a single T,D opening.
    delta, eps = draw(), draw()
    xx = mle(x, rj + qh)
    yy = mle(y, rj + qh)
    claim = (link * (hidden - xx) + delta * (yy - xx) + eps * tr) % P
    z, expected, reply = reduce(claim, nz, (delta, eps))
    require(proof.send(reply) is None, "finish")
    zl, zf = z[:l], z[l:]
    d = opening("d", zl + qh + zf)
    t = opening("t", rj + z)
    require(
        expected
        == ((link * before(zl, ql) + delta) * d + eps * equal(rl + rf, z)) * t % P,
        "residual",
    )


def costs(s):
    nr, nq, nz = s.rounds()
    return {
        "shape": s,
        "rounds": nr + nq + nz,
        "prover_field_elements": 3 * (nr + nq + nz) + 4,
        "opening_values": 3,
        "committed_products": s.jobs * s.layers * s.gates,
        "padded_dense_model_terms": 3 * s.layers * s.gates * s.hidden,
        "error_numerator": nr + 3 * (nr + nq + nz) + bits(s.jobs) + bits(s.hidden) + 2,
    }


def witness_kron(s, x, w, d):
    b, l, f, h = s.jobs, s.layers, s.gates, s.hidden
    state = np.array(x, dtype=np.int64).reshape(b, h)
    a = np.empty((b, l, h), np.int64)
    u, v, t = (np.empty((b, l, f), np.int64) for _ in range(3))
    for i in range(l):
        a[:, i] = state
        uv = w.apply(i, state)
        u[:, i], v[:, i] = uv[:, 0], uv[:, 1]
        t[:, i] = (uv[:, 0] * uv[:, 1]) % P
        state = (state + d.apply(i, t[:, i])[:, 0]) % P
    return (
        tuple(state.ravel().tolist()),
        Oracle(w, d, t.ravel()),
        (u.ravel(), v.ravel(), a.ravel()),
    )


def play(messages):
    yield
    # yield from would forward send(challenge) to the list iterator.
    for message in messages:  # noqa: UP028
        yield message


def record(proof, messages):
    ask = yield next(proof)
    while True:
        msg = proof.send(ask)
        messages.append(msg)
        if msg is None:
            break
        ask = yield msg
    yield None


def joint(jobs, full=False):
    from proof_arch import KronBank

    ab, uv = ((80, 64), (136, 128)) if full else ((3, 2), (3, 4))
    w = KronBank(64, 2, uv, ab, seed=1)
    d = KronBank(64, 1, ab, uv, seed=2)
    s = Shape(jobs, 64, w.out, w.inp)
    gen = random.Random(190)
    x = tuple(
        gen.randrange(P) if i < prod(ab) else 0
        for _ in range(jobs)
        for i in range(w.inp)
    )
    start = perf_counter()
    y, oracle, trace = witness_kron(s, x, w, d)
    forward = perf_counter() - start
    if not full:
        yd, dense, (ud, vd, hd) = run_model(s, x, w.dense(), d.dense())
        assert y == yd and tuple(oracle.t) == dense.t
        for local, expanded in zip(trace, (ud, vd, hd), strict=True):
            assert local.tolist() == expanded
    messages = []
    times = {}

    def opening(tag, point):
        t = perf_counter()
        z = oracle.open(tag, point)
        times[tag] = perf_counter() - t
        return z

    start = perf_counter()
    verify(
        s, x, y, opening, record(prove(s, oracle, trace), messages), random.Random(48)
    )
    prover_verifier = perf_counter() - start
    start = perf_counter()
    verify(s, x, y, oracle.open, play(messages), random.Random(48))
    playback = perf_counter() - start
    assert sum(len(m) for m in messages[:-1]) == costs(s)["prover_field_elements"]
    if not full:
        # Every prover message must equal the direct dense calculation.
        direct = []
        verify(
            s,
            x,
            y,
            dense.open,
            record(prove(s, dense, (ud, vd, hd)), direct),
            random.Random(48),
        )
        assert messages == direct

    # Replay the transcript against changed statements and a single changed
    # factor. For the latter, the verifier reads its own public factors.
    def reject(changed_y, stage):
        try:
            verify(s, x, changed_y, oracle.open, play(messages), random.Random(48))
        except Rejected as e:
            assert str(e) == stage
            return
        raise AssertionError("bad transcript accepted")

    reject(((y[0] + 1) % P, *y[1:]), "residual")
    for bank, stage in [(w, "up"), (d, "residual")]:
        old = bank.left.flat[0]
        bank.left.flat[0] = 1 if old == 0 else 0
        reject(y, stage)
        bank.left.flat[0] = old
    oracle.t[0] = (int(oracle.t[0]) + 1) % P
    reject(y, "residual")
    factor_words = sum(a.size for a in (w.left, w.right, d.left, d.right))
    a, b = ab
    i, j = uv
    macs = 3 * 64 * jobs * 2 * min(i * b * (a + j), a * j * (b + i))
    print("PASS changed W factor, D factor, public Y, product witness rejected")
    print("rank 2", costs(s), "factor_words", factor_words, "forward_factor_macs", macs)
    print(
        "seconds",
        {
            "forward": forward,
            "prover_and_verifier": prover_verifier,
            "verifier_replay": playback,
            "openings": times,
        },
    )


def experiment():
    for n in (1, 2, 4, 8):
        for i, k in product(range(n), repeat=2):
            assert before(binary(i, n), binary(k, n)) == int(i < k)
    s = Shape(4, 64, 16, 8)
    b, l, f, h = s.jobs, s.layers, s.gates, s.hidden
    seed = random.Random(0xB045A1)
    x = tuple(seed.randrange(127) for _ in range(b * h))
    w = tuple(seed.choice((P - 1, 0, 1)) for _ in range(l * 2 * f * h))
    d = tuple(seed.choice((P - 1, 0, 1)) for _ in range(l * h * f))
    y, registered, trace = run_model(s, x, w, d)
    points = {}

    def test(oracle, inner, output, *, link=1, coins=1, openers=None):
        proof = prove(s, oracle, inner, link=link)
        calls = []
        if openers is None:
            openers = Oracle(w, d, oracle.t)

        def opening(tag, point):
            calls.append(tag)
            points[tag] = point
            return openers.open(tag, point)

        try:
            verify(s, x, output, opening, proof, random.Random(coins), link=link)
        except Rejected as e:
            return str(e)
        assert calls == ["w", "d", "t"]
        return "accepted"

    assert test(registered, trace, y) == "accepted"
    # If the challenges are predictable, two errors can preserve the sole
    # public output evaluation. Recover its point from the opening requests.
    coeff = weights(points["t"][: bits(b)] + points["w"][-bits(h) :])
    changed = ((y[0] + coeff[1]) % P, (y[1] - coeff[0]) % P, *y[2:])
    assert y != changed
    assert test(registered, trace, changed, coins=1) == "accepted"
    assert test(registered, trace, changed, coins=2) == "residual"
    print(
        "two-coordinate output edit accepted on reused coins, rejected on fresh coins"
    )
    # The tempting shortcut omits the residual linkage but retains the
    # product, both input maps, and the entire weighted output correction.
    for i in range(l):
        bad, other, tr = run_model(s, x, w, d, skip=(i % b, i))
        assert bad != y
        assert test(other, tr, bad, link=0, coins=i) == "accepted"
        assert test(other, tr, bad, coins=i) == "residual"
    print("64/64 altered chains accepted without hidden link, 64/64 rejected with it")
    alt = list(w)
    alt[0] = 0 if w[0] else 1
    bad, other, tr = run_model(s, x, alt, d)
    assert bad != y
    assert test(other, tr, bad, openers=other) == "accepted"
    assert test(other, tr, bad) == "up"
    alt = list(d)
    alt[0] = 0 if d[0] else 1
    bad, other, tr = run_model(s, x, w, alt)
    assert bad != y and test(other, tr, bad) == "residual"
    assert test(registered, trace, y[:-1] + ((y[-1] + 1) % P,)) == "residual"
    tampered = Oracle(w, d, registered.t[:-1] + ((registered.t[-1] + 1) % P,))
    assert test(registered, trace, y, openers=tampered) == "residual"
    assert test(tampered, trace, y) == "product"
    print(
        "honest pass, changed W,D, output, product opening and product witness rejected"
    )
    print("executed", costs(s))
    print("illustrative padded geometry only", costs(Shape(16, 64, 32768, 8192)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    if len(sys.argv) == 1:
        experiment()
        joint(4)
    elif len(sys.argv) == 3 and sys.argv[1] == "--full":
        jobs = int(sys.argv[2])
        if jobs not in (1, 2, 4, 8, 16):
            raise SystemExit("choose 1, 2, 4, 8 or 16 jobs")
        joint(jobs, True)
    else:
        raise SystemExit("usage: adjoint_chain.py [--full JOBS]")
