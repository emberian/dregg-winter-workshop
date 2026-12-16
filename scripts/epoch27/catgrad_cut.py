"""One sumcheck and one linear opening for the public Catgrad scalar DAG.

Run python3 -B scripts/epoch27/catgrad_cut.py. The order of arithmetic is
fixed by the SSA circuit in catgrad/chain.json. Ristretto scalar field,
public inputs, weights and output. Non-hiding research implementation.
The verifier never receives the product witness or an opening callback.
"""

import json
from functools import cache

import hidden_linear as group
from catgrad_hidden import CHAIN, Graph, P, vec

DOMAIN = b"epoch27/catgrad/cut/v1"


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True)) % P


def fold(values, t):
    n = len(values) // 2
    return [(a + t * (b - a)) % P for a, b in zip(values[:n], values[n:], strict=True)]


def eq(point):
    w = [1]
    for a in point:
        w = [s * t % P for s in w for t in (1 - a, a)]
    return w


def cubic(a, b, c, d, t):
    return (
        a
        + (b - a) * t
        + (a - 2 * b + c) * t * (t - 1) * pow(2, -1, P)
        + (-a + 3 * b - 3 * c + d) * t * (t - 1) * (t - 2) * pow(6, -1, P)
    ) % P


def pullback(g, left, right, last, *, broken=False):
    """Transpose the linear circuit after cutting every multiplication.

    Return the cotangent on all inputs and supplied product wires.
    At a copy, add. At a product, take the cotangent out as an obligation
    and inject the challenged coefficients on its two input ports.
    """
    adj = {g.output: last}
    slots = []

    def emit(i, a):
        adj[i] = (a + (0 if broken else adj.get(i, 0))) % P

    j = g.nm
    for kind, x, y, z in reversed(g.ops):
        s = adj.pop(z, 0)
        if kind == "mul":
            j -= 1
            slots.append(s)
            emit(x, left[j])
            emit(y, right[j])
        else:
            emit(x, s)
            emit(y, s if kind == "add" else -s)
    return [adj.get(i, 0) for i in g.inputs], slots[::-1]


class Transcript:
    def __init__(self, g, x, w, y):
        self.state = group._digest(DOMAIN, g.pin(), vec([x, *w, y]))

    def draw(self, label, *parts):
        self.state = group._digest(DOMAIN, self.state, label, *parts)
        return int.from_bytes(self.state, "little") % (P - 1) + 1


@cache
def basis(n):
    return tuple(group.generator(DOMAIN + b"/z/" + group.scalar(i)) for i in range(n))


def setup(g, x, w, y, commit):
    if g.nm < 2 or g.nm & (g.nm - 1):
        raise ValueError("use a power of two product count")
    log = g.nm.bit_length() - 1
    tr = Transcript(g, x, w, y)
    tr.draw(b"commit", commit)
    rho = [tr.draw(b"weight") for _ in range(log)]
    return tr, rho


def opening(g, tr, x, w, y, r, u, v, z):
    # Batch three openings and the terminal equation after all values
    # are bound. The public constants and latent products stay separate.
    a = tr.draw(b"left", vec([u, v, z]))
    b = tr.draw(b"right")
    c = tr.draw(b"output")
    e = eq(r)
    inputs, row = pullback(g, [a * i % P for i in e], [b * i % P for i in e], c)
    coeff = [(s + t) % P for s, t in zip(row, e, strict=True)]
    target = (a * u + b * v + z + c * y - dot(inputs, [x, *w])) % P
    return coeff, target, group.generator(DOMAIN + b"/query/" + tr.state)


def bases(gs, a):
    n = len(gs) // 2
    return [group.add(l, group.mul(a, r)) for l, r in zip(gs[:n], gs[n:], strict=True)]


def prove(g, x, w, y, trace):
    left, right, z = map(list, zip(*trace, strict=True))
    gs = basis(len(z))
    commit = group.msm(z, gs)
    tr, rho = setup(g, x, w, y, commit)
    tables = [eq(rho), left, right, z]
    proof = [commit]
    point = []
    # Degree at most three per variable. Recover the missing sample at
    # one from the running claim. No secret verifier coins enter here.
    for _ in rho:
        msg = []
        for t in (0, 2, 3):
            a, b, c, d = [fold(s, t) for s in tables]
            msg.append(
                sum(k * (u * v - q) for k, u, v, q in zip(a, b, c, d, strict=True)) % P
            )
        proof.append(vec(msg))
        t = tr.draw(b"sumcheck", proof[-1])
        point.append(t)
        tables = [fold(s, t) for s in tables]
    tips = [v[0] for v in tables[1:]]
    proof.append(vec(tips))
    coeff, _, unit = opening(g, tr, x, w, y, point, *tips)
    # Fold bases G_i + coeff_i U on demand. Keep scalars in the prover's
    # response vector private until one coordinate remains.
    for _ in rho:
        n = len(z) // 2
        l = group.add(group.msm(z[:n], gs[n:]), group.mul(dot(z[:n], coeff[n:]), unit))
        h = group.add(group.msm(z[n:], gs[:n]), group.mul(dot(z[n:], coeff[:n]), unit))
        proof.extend([l, h])
        t = tr.draw(b"ipa", l, h)
        inv = pow(t, -1, P)
        z = [(i + t * j) % P for i, j in zip(z[:n], z[n:], strict=True)]
        gs = bases(gs, inv)
        coeff = [(i + inv * j) % P for i, j in zip(coeff[:n], coeff[n:], strict=True)]
    return b"".join([*proof, vec(z)])


def verify(g, x, w, y, proof):
    if g.nm < 2 or g.nm & (g.nm - 1):
        return False
    if len(w) != g.nw or any(type(v) is not int or not 0 <= v < P for v in [x, *w, y]):
        return False
    log = g.nm.bit_length() - 1
    if not isinstance(proof, bytes) or len(proof) != 32 * (5 + 5 * log):
        return False
    commit = proof[:32]
    if not group.valid(commit):
        return False
    tr, rho = setup(g, x, w, y, commit)
    pos = 32
    claim = 0
    r = []
    for i in range(log + 1):
        msg = proof[pos : pos + 96]
        pos += 96
        a, b, c = [int.from_bytes(msg[j : j + 32], "little") for j in (0, 32, 64)]
        if max(a, b, c) >= P:
            return False
        if i == log:
            break
        t = tr.draw(b"sumcheck", msg)
        claim = cubic(a, (claim - a) % P, b, c, t)
        r.append(t)
    if claim != dot(eq(rho), eq(r)) * (a * b - c) % P:
        return False
    coeff, target, unit = opening(g, tr, x, w, y, r, a, b, c)
    total = group.add(commit, group.mul(target, unit))
    gs = basis(g.nm)
    for _ in rho:
        l, h = proof[pos : pos + 32], proof[pos + 32 : pos + 64]
        pos += 64
        if not (group.valid(l) and group.valid(h)):
            return False
        t = tr.draw(b"ipa", l, h)
        inv = pow(t, -1, P)
        total = group.add(total, group.add(group.mul(inv, l), group.mul(t, h)))
        gs = bases(gs, inv)
        n = len(coeff) // 2
        coeff = [(i + inv * j) % P for i, j in zip(coeff[:n], coeff[n:], strict=True)]
    v = int.from_bytes(proof[pos:], "little")
    return v < P and total == group.mul(v, group.add(gs[0], group.mul(coeff[0], unit)))


def test():
    g = Graph.load(json.loads(CHAIN.read_text()))
    x = 5
    w = [group.challenge(DOMAIN, b"weight", group.scalar(i)) for i in range(g.nw)]
    y, trace = g.execute(x, w)
    proof = prove(g, x, w, y, trace)
    assert verify(g, x, w, y, proof)
    assert not verify(g, x, w, (y + 1) % P, proof)
    assert not verify(g, x, w, (y + 1) % P, prove(g, x, w, (y + 1) % P, trace))
    assert not verify(g, x, w[:-1] + [(w[-1] + 1) % P], y, proof)
    assert not verify(g, x, w, y, proof[:-32] + P.to_bytes(32, "little"))
    for i in (0, 32, 608, len(proof) - 65, len(proof) - 1):
        bad = bytearray(proof)
        bad[i] ^= 1
        assert not verify(g, x, w, y, bytes(bad))
    # Syntactically different, extensionally identical on this input. The
    # transcript must bind the graph even when *every* wire has the same value.
    equal_weights = w.copy()
    equal_weights[74] = (x + sum(p for _, _, p in trace[:37])) % P
    same_y, same_trace = g.execute(x, equal_weights)
    data = json.loads(CHAIN.read_text())
    assert data["ops"][151] == ["add", 276, 279, 280]
    data["ops"][151][1] = 75
    other = Graph.load(data)
    assert (same_y, same_trace) == other.execute(x, equal_weights)
    bound = prove(g, x, equal_weights, same_y, same_trace)
    assert verify(g, x, equal_weights, same_y, bound)
    assert not verify(other, x, equal_weights, same_y, bound)
    # Prover evaluates an entirely coherent suffix from the wrong shared wire.
    for i in range(g.nm):
        products = [p for _, _, p in trace]
        products[i] = (products[i] + 1) % P
        for j in range(i + 1, g.nm):
            _, gates = g.execute(x, w, products)
            a, b, _ = gates[j]
            products[j] = a * b % P
        bad_y, bad = g.execute(x, w, products)
        assert bad_y != y
        assert not verify(g, x, w, bad_y, prove(g, x, w, bad_y, bad))
    # Exact transpose identity on arbitrary independent, possibly wrong writes.
    for i in range(g.nm):
        z = [int(i == j) for j in range(g.nm)]
        o, rows = g.execute(x, w, z)
        left, right, _ = zip(*rows, strict=True)
        a, b = w[: g.nm], w[g.nm :]
        target = (dot(left, a) + dot(right, b) + 7 * o) % P
        for broken in (False, True):
            v, k = pullback(g, a, b, 7, broken=broken)
            assert (target == (dot(v, [x, *w]) + dot(k, z)) % P) == (not broken)
    print(
        f"products={g.nm} sumcheck_rounds={g.nm.bit_length() - 1} openings=1 proof_bytes={len(proof)} bad_chains_rejected={g.nm} transpose_units={g.nm}"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    test()
