"""Private selection on a depth-n signed recurrence with no 2**n lookup.

The weights are secret, the choices are secret, and only one encrypted
bounded answer is returned. This is a scalar finite-state architecture
experiment, *not* an oblivious implementation of arbitrary Catgrad graphs.
See docs/notes/oblivious-variant.md for the limits and threat model.

Python 3.10+ with Ristretto255 libsodium, variable-time test code.
"""

import random
import sys
from dataclasses import dataclass
from hashlib import sha256
from itertools import product
from secrets import token_bytes
from time import perf_counter

import catgrad_hidden as register
import hidden_linear as h
import hidden_ports as fold
import oblivious_lookup as bitproof

G = bitproof.G
DOMAIN = b"epoch27/reflection/weights-2bit/ordered-LSB/v1"


def serial(x, w):
    if len(w) != 2 * len(x):
        raise ValueError("bad model shape")
    y = 0
    for i, b in enumerate(x):
        y = (1 - 2 * b) * y + w[2 * i + b]
    return y


def features(x):
    # Parity from the current bit through the last bit, inclusive.
    b = [0] * len(x)
    state = 0
    for i in reversed(range(len(x))):
        state ^= x[i]
        b[i] = state
    return b


def invert(b):
    return [a ^ c for a, c in zip(b, [*b[1:], 0], strict=True)]


def compile_weights(w):
    prev = 0
    slopes = []
    for a, b in zip(w[::2], w[1::2], strict=True):
        slopes.append(b - a - prev)
        prev = a + b
    return [sum(w[::2]), *slopes]


def linear(coeff, b):
    return coeff[0] + sum(c * x for c, x in zip(coeff[1:], b, strict=True))


@dataclass(frozen=True)
class Reflection:
    """A homogeneous compiler relation for the Catgrad hidden checker."""

    n: int

    def __post_init__(self):
        if type(self.n) is not int or not 1 <= self.n < 2**32:
            raise ValueError("invalid width")

    @property
    def nw(self):
        return 2 * self.n

    @property
    def nz(self):
        return 4 * self.n

    def pin(self):
        return sha256(DOMAIN + self.n.to_bytes(4, "little")).digest()

    def witness(self, w):
        if len(w) != self.nw or any(type(a) is not int or not 0 <= a <= 3 for a in w):
            raise ValueError("expected two-bit words")
        return [d for a in w for d in (a & 1, a >> 1)]

    def relation(self, w, z, t, rho):
        if len(w) != self.nw or len(z) != self.nz:
            raise ValueError("bad relation shape")
        # Each output coefficient is linear, even for masked evaluation.
        # Every residual is homogeneous quadratic, as required by register.
        s = 0
        for i, a in enumerate(w):
            lo, hi = z[2 * i : 2 * i + 2]
            for term in (lo * (lo - t), hi * (hi - t), t * (a - lo - 2 * hi)):
                s = (s * rho + term) % h.Q
        return [v % h.Q for v in compile_weights(w)], s


def job_id(machine, model, compiled, nonce):
    if (
        not h.valid(model)
        or not h.valid(compiled)
        or not isinstance(nonce, bytes)
        or len(nonce) != 32
    ):
        raise ValueError("bad context")
    return sha256(machine.pin() + model + compiled + nonce).digest()


def bit_check(bits, t, rho):
    # R(b,t) vanishes at t=1 on the Boolean cube.
    s = 0
    for v in bits:
        s = (rho * s + v * (v - t)) % h.Q
    return s


def query_id(job, pk, items):
    return sha256(DOMAIN + job + pk + b"".join(a + b for a, b in items)).digest()


def query_challenge(ctx, key_mask, masks, d0, d1):
    return register.coin(
        DOMAIN + b"/query", ctx, key_mask, *[v for pair in masks for v in pair], d0, d1
    )


def encrypt_vector(job, sk, bits):
    # This helper intentionally permits a non-Boolean witness so that
    # the tests can exercise invalid proof attempts with fresh masks.
    pk = h.mul(sk, G)
    coins = [h.random_scalar() for _ in bits]
    items = [bitproof.encrypt(pk, b, r) for b, r in zip(bits, coins, strict=True)]
    ctx = query_id(job, pk, items)
    rho = register.coin(DOMAIN + b"/bits", ctx)
    k = register.fresh()
    m = [register.fresh() for _ in bits]
    t = [register.fresh() for _ in bits]
    masks = [bitproof.encrypt(pk, b, r) for b, r in zip(m, t, strict=True)]
    q0 = bit_check(m, 0, rho)
    q1 = (
        bit_check(register.combine(m, 1, bits), 1, rho) - q0 - bit_check(bits, 1, rho)
    ) % h.Q
    u, v = register.fresh(), register.fresh()
    d0, d1 = h.commit([q0], u), h.commit([q1], v)
    c = query_challenge(ctx, h.mul(k, G), masks, d0, d1)
    # As in Schnorr, the checker reconstructs every mask, including d0.
    response = register.combine([k, u, *m, *t], c, [sk, v, *bits, *coins])
    return pk, items, d1 + register.vec([c, *response])


def request(machine, model, compiled, nonce, x, sk):
    if len(x) != machine.n or any(type(a) is not int or a not in (0, 1) for a in x):
        raise ValueError("bad input")
    return encrypt_vector(job_id(machine, model, compiled, nonce), sk, features(x))


def statement(machine, model, compiled, nonce, query):
    pk, items, proof = query
    n = machine.n
    job = job_id(machine, model, compiled, nonce)
    if (
        len(items) != n
        or not h.valid(pk)
        or pk == h.ZERO
        or not isinstance(proof, bytes)
    ):
        raise ValueError("bad query")
    for a, b in items:
        if a == h.ZERO or not h.valid(a) or not h.valid(b):
            raise ValueError("invalid ciphertext")
    d1 = proof[:32]
    scalars = bitproof.decode_scalars(proof[32:], 3 + 2 * n)
    if not h.valid(d1) or scalars is None:
        raise ValueError("malformed proof")
    c, key, u = scalars[:3]
    z, r = scalars[3 : 3 + n], scalars[3 + n :]
    ctx = query_id(job, pk, items)
    rho = register.coin(DOMAIN + b"/bits", ctx)
    key_mask = h.sub(h.mul(key, G), h.mul(c, pk))
    masks = []
    for (a, b), x, coin in zip(items, z, r, strict=True):
        s, t = bitproof.encrypt(pk, x, coin)
        masks.append((h.sub(s, h.mul(c, a)), h.sub(t, h.mul(c, b))))
    d0 = h.sub(h.commit([bit_check(z, c, rho)], u), h.mul(c, d1))
    if c != query_challenge(ctx, key_mask, masks, d0, d1):
        raise ValueError("expected a jointly authenticated input")
    # Linear in (intercept, slopes, commitment blind, output randomizer).
    bases = [(h.G(0), h.ZERO, G)]
    bases.extend((h.G(i + 1), a, b) for i, (a, b) in enumerate(items))
    bases.extend([(h.H, h.ZERO, h.ZERO), (h.ZERO, G, pk)])
    while len(bases) & (len(bases) - 1):
        bases.append(fold.Z)
    return sha256(ctx + proof).digest(), bases


def respond(machine, model, compiled, nonce, query, coeff, blind):
    ctx, bases = statement(machine, model, compiled, nonce, query)
    if len(coeff) != machine.n + 1:
        raise ValueError("wrong coefficient count")
    witness = [*coeff, blind, register.fresh()]
    witness.extend([0] * (len(bases) - len(witness)))
    target = fold.dot(witness, bases)
    if target[0] != compiled:
        raise ValueError("wrong compiled release")
    return target[1:], fold.prove_opening(ctx, bases, witness, target)


def receive(machine, model, compiled, registration, nonce, sk, query, reply, cert):
    """Require both proofs against the SAME compiled pin before decryption."""
    if not register.verify(machine, model, compiled, registration):
        raise ValueError("incorrect registration")
    if query[0] != h.mul(sk, G) or len(reply) != 2:
        raise ValueError("wrong recipient or reply shape")
    ctx, bases = statement(machine, model, compiled, nonce, query)
    if not fold.verify(ctx, bases, (compiled, *reply), cert):
        raise ValueError("incorrect result")
    y = h.sub(reply[1], h.mul(sk, reply[0]))
    for i in range(-3 * machine.n, 3 * machine.n + 1):
        if y == h.mul(i, G):
            return i
    raise ValueError("out of range")


def must_fail(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError("accepted invalid example")


def gauge(w, j, delta):
    # Shift one intermediate state by delta, and compensate at the next
    # transition with sign depending on which branch the next bit selects.
    v = w.copy()
    v[2 * j] += delta
    v[2 * j + 1] += delta
    v[2 * j + 2] -= delta
    v[2 * j + 3] += delta
    return v


def controls():
    # Exhaust a small input and weight domain independently of encryption.
    count = 0
    for w in product(range(4), repeat=6):
        c = compile_weights(w)
        for x in product((0, 1), repeat=3):
            b = features(x)
            assert tuple(invert(b)) == x and serial(x, w) == linear(c, b)
            count += 1
    return count


def run():
    n = 64
    machine = Reflection(n)
    w = [(i % 4) for i in range(2 * n)]
    # Place gauge changes within the legal two-bit domain.
    w[:4] = [1] * 4
    w2 = gauge(w, 0, 1)
    assert w != w2 and machine.witness(w2) and compile_weights(w2) == compile_weights(w)
    coeff = compile_weights(w)
    s, b = register.fresh(), register.fresh()
    model = h.commit(w, s)
    start = perf_counter()
    compiled, registration = register.prove(machine, w, s, machine.witness(w), b)
    assert register.verify(machine, model, compiled, registration)
    setup_ms = (perf_counter() - start) * 1e3
    assert compiled == h.commit(coeff, b)
    assert not register.verify(machine, h.commit(w2, s), compiled, registration)
    # The alternate genuinely has a valid certificate for its own
    # hidden release, and both compile to the same public commitment.
    second, other_cert = register.prove(machine, w2, s, machine.witness(w2), b)
    assert second == compiled
    assert register.verify(machine, h.commit(w2, s), second, other_cert)
    assert not register.verify(machine, model, compiled, other_cert)
    invalid = machine.witness(w)
    invalid[7] ^= 1
    tc, malformed = register.prove(machine, w, s, invalid, b)
    assert tc == compiled and not register.verify(machine, model, tc, malformed)
    nonce = token_bytes(32)
    sk = h.random_scalar()
    x = [int(i % 7 in (1, 2, 4)) for i in range(n)]
    start = perf_counter()
    query = request(machine, model, compiled, nonce, x, sk)
    queried = perf_counter()
    reply, proof = respond(machine, model, compiled, nonce, query, coeff, b)
    answered = perf_counter()
    result = receive(
        machine, model, compiled, registration, nonce, sk, query, reply, proof
    )
    verified = perf_counter()
    assert result == serial(x, w) == linear(coeff, features(x))
    print(
        f"inputs={2**n} coefficients={len(coeff)} answer={result} exhaustive={controls()}"
    )
    print(
        f"registration={len(registration)} pins=64 request={32 + 64 * n + len(query[2])} "
        f"response={64 + 96 + len(proof[1]) * 192 + 32} folds={len(proof[1])}"
    )
    print(
        f"register_and_check_ms={setup_ms:.2f} request_ms={(queried - start) * 1e3:.2f} "
        f"respond_ms={(answered - queried) * 1e3:.2f} receive_incl_registration_ms={(verified - answered) * 1e3:.2f}"
    )
    args = (machine, model, compiled, registration, nonce, sk, query)
    must_fail(receive, *args, (reply[0], h.add(reply[1], G)), proof)
    must_fail(receive, *args, reply, (proof[0], proof[1][:-1], proof[2]))
    must_fail(
        receive,
        machine,
        h.commit(w2, s),
        compiled,
        registration,
        nonce,
        sk,
        query,
        reply,
        proof,
    )
    must_fail(respond, machine, model, compiled, token_bytes(32), query, coeff, b)
    pk, items, qp = query
    swapped = (pk, [items[1], items[0], *items[2:]], qp)
    must_fail(respond, machine, model, compiled, nonce, swapped, coeff, b)
    for bad in ([2] + [0] * (n - 1), [2, 2] + [0] * (n - 2)):
        wrong = encrypt_vector(job_id(machine, model, compiled, nonce), sk, bad)
        must_fail(respond, machine, model, compiled, nonce, wrong, coeff, b)
    # Knowing the fold in advance would make illicit queries possible.
    assert bit_check([2, 2] + [0] * (n - 2), 1, h.Q - 1) == 0
    noncanonical = qp[:32] + h.Q.to_bytes(32, "little") + qp[64:]
    must_fail(
        respond, machine, model, compiled, nonce, (pk, items, noncanonical), coeff, b
    )

    # Exact same-answer coupling for two differing observable functions.
    # Choose x=0, so the unused branch 1 label can change freely.
    alternate = w.copy()
    alternate[1] += 1
    other = compile_weights(alternate)
    assert coeff != other and coeff[0] == other[0]
    coins = [h.random_scalar() for _ in x]
    cts = [bitproof.encrypt(pk, 0, r) for r in coins]

    def ct(c, u):
        a, b = zip(*cts, strict=True)
        mask = bitproof.encrypt(pk, c[0], u)
        return (h.add(h.msm(c[1:], a), mask[0]), h.add(h.msm(c[1:], b), mask[1]))

    assert ct(coeff, 0) != ct(other, 0)
    # Reusing a query nonce exposes whether two parity bits differ.
    a, b = bitproof.encrypt(pk, 0, coins[0])
    d, e = bitproof.encrypt(pk, 1, coins[0])
    assert a == d and h.sub(e, b) == G
    shift = sum(
        r * (i - j) for r, i, j in zip(coins, coeff[1:], other[1:], strict=True)
    )
    u = register.fresh()
    assert ct(coeff, u) == ct(other, (u + shift) % h.Q)
    # A client can reconstruct the entire observable function by 65
    # sanctioned choices. The simulation avoids doing 65 curve proofs.
    intercept = serial([0] * n, w)
    unit = [serial(invert([int(i == j) for j in range(n)]), w) for i in range(n)]
    assert coeff == [intercept, *(v - intercept for v in unit)]
    assert compile_weights(w) == compile_weights(w2)
    print(
        "changed_answer=reject wrong_model=reject wrong_job=reject swap=reject nonbit=reject "
        "gauge_identical=true raw_distinct=true rerandomized_coupled=true authorized_queries_to_recover_function=65"
    )


def signed_examples():
    """Vary depths, fold padding, zero choices, final reflections and signs."""
    rng = random.Random(72)
    trials = 0
    for n in (1, 2, 3, 7, 12, 16, 31, 64):
        m = Reflection(n)
        w = [rng.randrange(4) for _ in range(2 * n)]
        if n in (3, 7):
            w = [3] * (2 * n)
        c = compile_weights(w)
        s, r = register.fresh(), register.fresh()
        pin = h.commit(w, s)
        tc, registration = register.prove(m, w, s, m.witness(w), r)
        for x in ([0] * n, [0] * (n - 1) + [1], [rng.randrange(2) for _ in range(n)]):
            sk, nonce = h.random_scalar(), token_bytes(32)
            query = request(m, pin, tc, nonce, x, sk)
            output, cert = respond(m, pin, tc, nonce, query, c, r)
            assert receive(
                m, pin, tc, registration, nonce, sk, query, output, cert
            ) == serial(x, w)
            trials += 1
    print(f"signed_encrypted_examples={trials}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    if sys.argv[1:] not in ([], ["--extended"]):
        raise SystemExit("usage: python3 oblivious_variant.py [--extended]")
    run()
    if sys.argv[1:]:
        signed_examples()
