"""Compile all unresolved linear dependencies of a 64-layer gated residual net.

Run with Python 3.10+ and NumPy. Deterministic algebra controls over F_65521.
All data and keys here are synthetic and public. See docs/notes/cox-ports.md.
"""

from dataclasses import dataclass

import numpy as np

P = 65521  # below 2^16. All fixture dot products fit signed 64-bit.
L = 64
F = np.int64


def columns(a):
    """Earliest independent columns and exact coordinates of remaining columns."""
    a = a.copy() % P
    pivots, dependent = [], []
    for col in range(a.shape[1]):
        j = len(pivots)
        candidates = np.flatnonzero(a[j:, col])
        if not candidates.size:
            dependent.append(col)
            continue
        i = j + candidates[0]
        a[[i, j]] = a[[j, i]]
        pivot = a[j] * pow(int(a[j, col]), -1, P) % P
        a = (a - a[:, col, None] * pivot) % P
        a[j] = pivot
        pivots.append(col)
    return pivots, dependent, a[: len(pivots), dependent]


@dataclass
class Step:
    read: np.ndarray
    keep: list
    drop: list
    spill: np.ndarray

    def advance(self, state, gate):
        v = np.concatenate((state, gate))
        return (v[self.keep] + self.spill @ v[self.drop]) % P


def compile_ports(layers, head):
    """Compile the response of future observations to arbitrary gate writes.

    Only the action of a state on future reads and the head is observable.
    The backward pass stores a basis for that row space at each cut.
    The forward pass stores representative columns E for the past writes.
    Values along invisible directions may differ from the original states.
    """
    observers = [head]
    for a, _, c in reversed(layers[1:]):  # no past writes at the input
        o = np.vstack((c, observers[-1] @ a % P))
        observers.append(o[columns(o.T)[0]])
    e = np.zeros((head.shape[1], 0), F)
    steps = []
    for (a, b, c), o in zip(layers, reversed(observers), strict=True):
        h = np.hstack((a @ e % P, b))
        k, drop, spill = columns(o @ h % P)
        # Projecting away just one gate read destroys at most that many ranks.
        assert sum(i < e.shape[1] for i in drop) <= c.shape[0]
        steps.append(Step(c @ e % P, k, drop, spill))
        e = h[:, k]
    return steps, head @ e % P


def resolve(program, base, gate):
    """The online client reads only the program and a single flat response."""
    steps, tail = program
    s = np.empty(0, F)
    y = []
    i = 0
    for layer, step in enumerate(steps):
        p = len(step.read)
        g = (base[i : i + p] + step.read @ s) % P
        s = step.advance(s, gate(layer, g))
        y.append(g)
        i += p
    y.append((base[i:] + tail @ s) % P)
    return np.concatenate(y)


def serial(layers, head, state, gate, base=None):
    """Uncompiled network. Optional external linear features at every gate."""
    p = len(layers[0][2])
    if base is None:
        base = np.zeros(len(layers) * p + len(head), F)
    reads = []
    for i, (a, b, c) in enumerate(layers):
        g = (c @ state + base[i * p : (i + 1) * p]) % P
        reads.append(g)
        state = (a @ state + b @ gate(i, g)) % P
    reads.append((head @ state + base[len(layers) * p :]) % P)
    return np.concatenate(reads)


def cost(program):
    steps, tail = program
    return sum(s.read.size + s.spill.size for s in steps) + tail.size


def check(rng, name, d, p, q, m, layers, head, gate):
    """Prove fixture equality on a spanning set of open input directions."""
    prog = compile_ports(layers, head)
    zero = np.zeros(d, F)
    zero_u = np.zeros(q, F)
    base = np.column_stack(
        [serial(layers, head, x, lambda *_: zero_u) for x in np.eye(d, dtype=F)]
    )
    empty = np.zeros(L * p + m, F)
    t = np.empty((len(empty), L * q), F)
    for col in range(L * q):
        j, offset = divmod(col, q)
        unit = np.eye(q, dtype=F)[offset]

        def impulse(i, _, j=j, unit=unit):
            return unit if i == j else zero_u

        t[:, col] = serial(layers, head, zero, impulse)
        assert np.array_equal(resolve(prog, empty, impulse), t[:, col])
    cuts = [len(columns(t[i * p :, : i * q])[0]) for i in range(L + 1)]
    assert cuts == [0] + [len(s.keep) for s in prog[0]]
    for _ in range(16):
        x = rng.integers(P, size=d, dtype=F)
        actual = serial(layers, head, x, gate)
        compiled = resolve(prog, base @ x % P, gate)
        assert np.array_equal(actual, compiled)
    print(
        f"{name} max_rank={max(cuts)} final_rank={cuts[-1]} "
        f"program={cost(prog)} triangular={L * (L - 1) // 2 * p * q + L * q * m}"
    )
    return base, prog, cuts


def square(_, x):
    return x * x % P


def displacement():
    """Short causal memory and low shift displacement are independent."""
    shift = np.eye(L, k=-1, dtype=F)
    for matrix, expected in (
        (shift * np.arange(1, L + 1, dtype=F), (1, L - 1)),
        (np.eye(L, k=-L // 2, dtype=F), (L // 2, 1)),
    ):
        peak = max(len(columns(matrix[i:, :i])[0]) for i in range(1, L))
        delta = (matrix - shift @ matrix @ shift.T) % P
        disp = len(columns(delta)[0])
        assert (peak, disp) == expected
        print(f"cut_rank={peak} displacement_rank={disp}")


def small(rng):
    d, p, q, m = 24, 3, 3, 5
    for name in ("dense", "bottleneck", "reset", "invisible"):
        layers = []
        for i in range(L):
            a = rng.integers(P, size=(d, d), dtype=F)
            b = rng.integers(P, size=(d, q), dtype=F)
            c = rng.integers(P, size=(p, d), dtype=F)
            if name == "bottleneck":
                # Guarantee the writes from every past gate lie in six dimensions.
                a[6:, :6] = 0
                b[6:] = 0
            if name == "reset" and i % 8 == 0:
                a[:] = 0
            if name == "invisible":
                c[:] = 0
            layers.append((a, b, c))
        head = rng.integers(P, size=(m, d), dtype=F)
        if name == "bottleneck":
            # A dense change of hidden coordinates hides the six-dimensional
            # subspace. I + J has inverse I - J/(d+1) for all-ones J.
            eye = np.eye(d, dtype=F)
            mix = eye + 1
            unmixed = (eye - pow(d + 1, -1, P)) % P
            assert np.array_equal(mix @ unmixed % P, eye)
            layers = [
                (mix @ a @ unmixed % P, mix @ b % P, c @ unmixed % P)
                for a, b, c in layers
            ]
            head = head @ unmixed % P
        if name == "invisible":
            head[:] = 0
        _, _, cuts = check(rng, name, d, p, q, m, layers, head, square)
        if name == "dense":
            assert cuts == [min(d, i * q, (L - i) * p + m) for i in range(L + 1)]
        elif name == "bottleneck":
            assert max(cuts) == 6
        elif name == "invisible":
            assert max(cuts) == 0

    # Rank one carries a 65-variable degree-65 monomial along the chain.
    d = L + 1
    a = np.eye(d, dtype=F)
    a[0] = 0
    b = np.eye(d, dtype=F)[:, :1]
    layers = [(a, b, np.eye(d, dtype=F)[[0, i + 1]]) for i in range(L)]

    def multiply(_, g):
        return np.array([g[0] * g[1] % P])

    base, prog, cuts = check(rng, "product", d, 2, 1, 1, layers, b.T, multiply)
    assert cuts[1:] == [1] * L
    x = np.ones(d, F)
    assert resolve(prog, base @ x % P, multiply)[-1] == 1
    for j in range(d):
        assert resolve(prog, (base @ x - base[:, j]) % P, multiply)[-1] == 0
    # Deliberately delete one active dependency.
    prog[0][31].read[:] = 0
    assert resolve(prog, base @ x % P, multiply)[-1] == 0


def wide(rng):
    """An actual dense 5120-column read, plus a bounded nonlinear update state.

    The complete network state h_i=(x,z_i) retains x unchanged. Its gate
    reads D_i x + C_i z_i and its head reads R x + S z_L. Stack D_i and R
    in Q. Compute Qx once before any gate has fired. The uncompiled oracle
    independently evaluates each D_i x only as its gate is reached.
    """
    d, p, q, m, r = 5120, 64, 64, 5120, 16
    n = L * p + m
    layers = [
        (
            rng.integers(P, size=(r, r), dtype=F),
            rng.integers(P, size=(r, q), dtype=F),
            rng.integers(P, size=(p, r), dtype=F),
        )
        for _ in range(L)
    ]
    head = rng.integers(P, size=(m, r), dtype=F)
    prog = compile_ports(layers, head)
    assert [len(s.keep) for s in prog[0]] == [r] * L
    # Allocate only compact uint16 weights. Widen per panel for exact dot.
    matrix = rng.integers(P, size=(n, d), dtype=np.uint16)
    panels = np.split(matrix, n // p)

    def apply(v):
        return np.concatenate([a @ v % P for a in panels])

    x = rng.integers(P, size=d, dtype=F)
    # One-use masks and a separate verifier projection. Predictable seed here
    # is for testing. Actual masks, keys and corrections must remain private.
    pad = rng.integers(P, size=d, dtype=F)
    corr = apply(pad)
    challenge = rng.integers(P, size=n, dtype=F)
    w = (
        sum(
            a.T @ b
            for a, b in zip(panels, np.split(challenge, len(panels)), strict=True)
        )
        % P
    )
    req = (x + pad) % P
    reply = apply(req)

    def accept(y):
        # Range checks ensure canonical finite-field elements.
        if y.shape != (n,) or y.dtype != np.int64 or np.any((y < 0) | (y >= P)):
            return False
        return (challenge @ y - w @ req) % P == 0

    assert np.all(challenge[[0, L * p, n - 1]] != 0)
    assert accept(reply)
    assert not accept(reply + P)
    for j in (0, L * p, n - 1):
        bad = reply.copy()
        bad[j] = (bad[j] + 1) % P
        assert not accept(bad)
    # Disclosure of the probe lets a two-entry change cancel.
    bad = reply.copy()
    bad[:2] = (bad[:2] + np.array([challenge[1], -challenge[0]])) % P
    assert accept(bad) and not np.array_equal(bad, reply)
    # The transposed probe must also stay secret, even if the output-side
    # challenge does. A two-coordinate change in its kernel changes many rows.
    diff = np.zeros(d, F)
    diff[:2] = [w[1], -w[0]]
    edited = (reply + apply(diff)) % P
    assert not np.array_equal(edited, reply) and accept(edited)
    other_x = rng.integers(P, size=d, dtype=F)
    assert np.array_equal((req - (other_x + pad)) % P, (x - other_x) % P)
    result = resolve(prog, (reply - corr) % P, square)
    z = np.zeros(r, F)
    direct = []
    for i, (a, b, c) in enumerate(layers):
        g = (panels[i] @ x + c @ z) % P
        z = (a @ z + b @ square(i, g)) % P
        direct.append(g)
    direct.append((np.concatenate([a @ x % P for a in panels[L:]]) + head @ z) % P)
    assert np.array_equal(result, np.concatenate(direct))
    tri = L * (L - 1) // 2 * p * q + L * q * m
    print(
        f"wide max_rank={r} program={cost(prog)} triangular={tri} "
        f"Q={matrix.size} clear_or_masked_payload_bytes={2 * (d + n)} "
        f"setup_pad_correction_bytes={2 * (d + n)} private_probe_bytes={2 * (d + n)} "
        f"compared_values={result.size} checks=1 edited=reject exposed_probe_edit=accept "
        f"exposed_transpose_edits={np.count_nonzero(reply != edited)}"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O to retain algebra checks")
    gen = np.random.default_rng(8491)
    displacement()
    small(gen)
    wide(gen)
