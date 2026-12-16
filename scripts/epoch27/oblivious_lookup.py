"""Two-choice private evaluation with a proof against a pinned hidden release.

Educational Ristretto255 control. Exponential ElGamal supports addition and
public-scalar multiplication. The server can use scalars known only to it.
The client proves its query encrypts one bit. The server proves a shared
opening of the release and the randomized encrypted result. The verifier
checks before decrypting. No shared secret, public activation or tag table.

The test assumes the client pins an authentic commitment to an in-range
table, with independent generators, fresh keys, job IDs and coins. It does
not prove those assumptions or implement signatures, query budgets, traffic
hiding, a range proof at registration, or a malicious-security reduction.
Variable-time Python. No claim about FHE, neural network speed or PQ security.
"""

from secrets import randbelow, token_bytes
from hidden_linear import (
    Q,
    ZERO,
    add,
    sub,
    mul,
    commit,
    generator,
    valid,
    scalar,
    challenge,
)

G = generator(b"lookup/message/v1")
DOMAIN = b"epoch27/oblivious-lookup/v1"
LIMIT = 256


def fresh():
    return randbelow(Q)


def decode_scalars(blob, count):
    if not isinstance(blob, bytes) or len(blob) != count * 32:
        return None
    out = [int.from_bytes(blob[i : i + 32], "little") for i in range(0, len(blob), 32)]
    return out if all(v < Q for v in out) else None


def statement(pin, job, query):
    pk, a, b = query
    if (
        not isinstance(job, bytes)
        or len(job) != 32
        or not all(map(valid, (pin, pk, a, b)))
    ):
        raise ValueError("bad public inputs")
    if pk == ZERO or a == ZERO:
        raise ValueError("degenerate key or query")
    return (DOMAIN, pin, job, pk, a, b)


def encrypt(pk, x, r):
    return mul(r, G), add(mul(r, pk), mul(x, G))


def query_first(query, bit, c, z):
    # OR proof. Reconstruct the branch's Chaum-Pedersen first message.
    pk, a, b = query
    return (sub(mul(z, G), mul(c, a)), sub(mul(z, pk), mul(c, sub(b, mul(bit, G)))))


def request(pin, job, pk, bit, r):
    if bit not in (0, 1):
        raise ValueError("expected one bit")
    query = (pk, *encrypt(pk, bit, r))
    ctx = statement(pin, job, query)
    c, z = [fresh(), fresh()], [fresh(), fresh()]
    k = fresh()
    branches = [query_first(query, i, c[i], z[i]) for i in range(2)]
    branches[bit] = (mul(k, G), mul(k, pk))
    total = challenge(*ctx, b"bit", *branches[0], *branches[1])
    c[bit] = (total - c[1 - bit]) % Q
    z[bit] = (k + c[bit] * r) % Q
    return query, b"".join(map(scalar, c + z))


def legal(ctx, query, proof):
    words = decode_scalars(proof, 4)
    if words is None:
        return False
    c, z = words[:2], words[2:]
    f = [query_first(query, i, c[i], z[i]) for i in range(2)]
    return sum(c) % Q == challenge(*ctx, b"bit", *f[0], *f[1])


def image(query, secrets):
    # A linear map in (weight0, weight1, release blind, fresh output randomizer).
    pk, a, b = query
    w0, w1, s, u = secrets
    d = (w1 - w0) % Q
    return (
        commit([w0, w1], s),
        add(mul(d, a), mul(u, G)),
        add(add(mul(d, b), mul(w0, G)), mul(u, pk)),
    )


def respond(pin, job, query, proof, table, blind):
    ctx = statement(pin, job, query)
    if not legal(ctx, query, proof):
        raise ValueError("invalid encrypted choice")
    if len(table) != 2 or any(type(v) is not int or not 0 <= v < LIMIT for v in table):
        raise ValueError("unsupported release")
    w = (*table, blind, fresh())
    check, d, e = image(query, w)
    if check != pin:
        raise ValueError("wrong release")
    masks = [fresh() for _ in w]
    first = image(query, masks)
    c = challenge(*ctx, b"answer", proof, d, e, *first)
    z = b"".join(scalar(v + c * x) for v, x in zip(masks, w, strict=True))
    return (d, e), scalar(c) + z


def verify(pin, job, query, proof, reply, certificate):
    ctx = statement(pin, job, query)
    words = decode_scalars(certificate, 5)
    if (
        words is None
        or len(reply) != 2
        or not all(map(valid, reply))
        or not legal(ctx, query, proof)
    ):
        return False
    c = words[0]
    first = [
        sub(t, mul(c, s))
        for t, s in zip(image(query, words[1:]), (pin, *reply), strict=True)
    ]
    return c == challenge(*ctx, b"answer", proof, *reply, *first)


def receive(sk, pin, job, query, proof, reply, certificate):
    if query[0] != mul(sk, G) or not verify(pin, job, query, proof, reply, certificate):
        raise ValueError("refused before decryption")
    msg = sub(reply[1], mul(sk, reply[0]))
    return next(v for v in range(LIMIT) if mul(v, G) == msg)


def run():
    # Equal authorized result at bit 0, different unselected values.
    table, other = (12, 41), (12, 73)
    s, t = fresh(), fresh()
    pin = commit(table, s)
    alt = commit(other, t)
    for bit in (0, 1):
        sk, r = 1 + randbelow(Q - 1), 1 + randbelow(Q - 1)
        pk, job = mul(sk, G), token_bytes(32)
        query, proof = request(pin, job, pk, bit, r)
        reply, cert = respond(pin, job, query, proof, table, s)
        assert receive(sk, pin, job, query, proof, reply, cert) == table[bit]
        assert not verify(pin, job, query, proof, (reply[0], add(reply[1], G)), cert)
        assert not verify(pin, token_bytes(32), query, proof, reply, cert)
        assert not verify(alt, job, query, proof, reply, cert)
        assert not verify(pin, job, query, proof, reply, cert[:-1])
        assert not verify(
            pin, job, query, proof, reply, Q.to_bytes(32, "little") + cert[32:]
        )
        # A client with a valid proof under a different statement cannot
        # use it to evaluate at an unrestricted scalar input.
        bad = (pk, *encrypt(pk, 2, r))
        assert not legal(statement(pin, job, bad), bad, proof)
        if bit == 0:
            # Raw evaluation leaks a difference in the first component.
            raw1 = image(query, (*table, s, 0))[1:]
            raw2 = image(query, (*other, t, 0))[1:]
            assert raw1[0] != raw2[0]
            # Exact coupling. Translation permutes the uniform coin space,
            # so both ciphertext distributions agree for the same answer.
            u = fresh()
            v = (u + (table[1] - other[1]) * r) % Q
            assert image(query, (*table, s, u))[1:] == image(query, (*other, t, v))[1:]
            # A separately valid proof for the alternate table cannot be
            # moved to the pinned release, even when the answer is identical.
            query2, proof2 = request(alt, job, pk, bit, r)
            reply2, cert2 = respond(alt, job, query2, proof2, other, t)
            assert receive(sk, alt, job, query2, proof2, reply2, cert2) == table[bit]
            assert not verify(pin, job, query, proof, reply2, cert2)
        print(
            f"choice={bit} matched=true input_proof={len(proof)} output_ct=64 output_proof={len(cert)}"
        )
    print(
        "same_answer_raw_distinct=true rerandomized_coupling=true invalid_choice_and_swaps=rejected"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    run()
