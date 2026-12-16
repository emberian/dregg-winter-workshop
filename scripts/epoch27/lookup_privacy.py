"""Two-world tests for register → lookup and register → reflection.

Only test tapes and public toy generators are used. Known relations between
commitment generators make the distribution coupling executable and invalidate
binding. Never use this setup to test integrity. See lookup-privacy.md.
"""

import json
from dataclasses import dataclass
from hashlib import sha256
from secrets import token_bytes
from unittest.mock import patch

import catgrad_hidden as reg
import hidden_linear as group
import hidden_ports as fold
import oblivious_lookup as bit
import oblivious_variant as variant

Q = group.Q


@dataclass
class Witness:
    w: list
    z: list
    table: list
    s: int
    t: int
    tape: list


def fresh(n):
    return [reg.fresh() for _ in range(n)]


def shift(mask, c, x, y):
    return [(k + c * (a - b)) % Q for k, a, b in zip(mask, x, y, strict=True)]


def coefficients(graph, w, z, rho, kw, kz):
    _, q2 = graph.relation(w, z, 1, rho)
    assert q2 == 0
    _, q0 = graph.relation(kw, kz, 0, rho)
    _, total = graph.relation(reg.combine(kw, 1, w), reg.combine(kz, 1, z), 1, rho)
    return q0, (total - q0) % Q


def opening_blind(logs, u, v, blind):
    return (
        blind + sum(k * (a - b) for k, a, b in zip(logs[: len(u)], u, v, strict=True))
    ) % Q


def tape_call(module, coins, fn, *args):
    with patch.object(module, "fresh", side_effect=coins) as stream:
        result = fn(*args)
        assert stream.call_count == len(coins)
    return result


def registration(graph, state):
    return tape_call(
        reg, state.tape, reg.prove, graph, state.w, state.s, state.z, state.t
    )


def move(graph, logs, state, w1):
    """Change hidden release while fixing all public commitments and masks."""
    z1 = graph.witness(w1)
    table1, _ = graph.relation(w1, z1, 1, 0)
    s1 = opening_blind(logs, state.w, w1, state.s)
    t1 = opening_blind(logs, state.table, table1, state.t)
    pin = group.commit(state.w, state.s)
    tc, proof = registration(graph, state)
    points = [proof[i : i + 32] for i in range(0, 192, 32)]
    stmt = (graph.pin(), pin, tc, points[0])
    rho = reg.coin(b"equations", *stmt)
    c = reg.coin(b"step", *stmt, *points[1:])
    h = state.tape[0]
    h1 = opening_blind(logs, state.z, z1, h)
    mask = state.tape[1:-5]
    a, b, d, e, f = state.tape[-5:]
    m1 = shift(mask, c, state.w + state.z, w1 + z1)
    a1, b1, d1 = shift([a, b, d], c, [state.s, h, state.t], [s1, h1, t1])
    q0, q1 = coefficients(
        graph, state.w, state.z, rho, mask[: graph.nw], mask[graph.nw :]
    )
    r0, r1 = coefficients(graph, w1, z1, rho, m1[: graph.nw], m1[graph.nw :])
    assert (q0 + c * q1 - r0 - c * r1) % Q == 0
    e1 = opening_blind(logs, [q0], [r0], e)
    f1 = opening_blind(logs, [q1], [r1], f)
    assert (e + c * f - e1 - c * f1) % Q == 0
    return Witness(w1, z1, table1, s1, t1, [h1, *m1, a1, b1, d1, e1, f1])


def releases(graph, wa, wb, logs):
    za = graph.witness(wa)
    table, _ = graph.relation(wa, za, 1, 0)
    first = Witness(
        wa, za, table, reg.fresh(), reg.fresh(), fresh(6 + graph.nw + graph.nz)
    )
    other = move(graph, logs, first, wb)
    pin = group.commit(first.w, first.s)
    assert pin == group.commit(other.w, other.s)
    tc, proof = registration(graph, first)
    assert (tc, proof) == registration(graph, other) and reg.verify(
        graph, pin, tc, proof
    )
    assert move(graph, logs, other, wa) == first
    return pin, tc, proof, first, other


def lookup_game(logs):
    graph = reg.Graph.load(json.loads(reg.CHAIN.read_text()))
    pin, tc, proof, left, right = releases(
        graph,
        reg.example_release(graph, [37, 173]),
        reg.example_release(graph, [37, 191]),
        logs,
    )
    previous = bytes(32)
    for i, pk in enumerate([group.H, bit.G, tc, group.generator(b"no-known-log")]):
        # The lookup admits arbitrary nonidentity recipient keys. No
        # decryption key is needed for this distribution argument.
        nonce = sha256(previous + i.to_bytes(4, "little")).digest()
        job = reg.context(graph, pin, tc, nonce)
        r = group.random_scalar()
        query, qp = bit.request(tc, job, pk, 0, r)
        args = (tc, job, query, qp)
        u, *m = fresh(5)
        v = (u + r * (left.table[1] - right.table[1])) % Q
        w = [*left.table, left.t, u]
        ww = [*right.table, right.t, v]
        assert bit.image(query, w) == bit.image(query, ww)
        out = tape_call(bit, [u, *m], bit.respond, *args, left.table, left.t)
        c = int.from_bytes(out[1][:32], "little")
        mm = shift(m, c, w, ww)
        assert out == tape_call(bit, [v, *mm], bit.respond, *args, right.table, right.t)
        assert shift(mm, c, ww, w) == m and bit.verify(*args, *out)
        previous = sha256(out[1] + b"".join(out[0])).digest()

    # Reusing one job and recipient key would still allow both legal
    # choices. A stateless verifier does not impose a query limit.
    sk = group.random_scalar()
    for x in (0, 1):
        query, qp = bit.request(tc, job, group.mul(sk, bit.G), x, group.random_scalar())
        received = []
        for state in (left, right):
            result = bit.respond(tc, job, query, qp, state.table, state.t)
            received.append(
                reg.receive_registered(
                    graph, pin, tc, proof, nonce, sk, query, qp, *result
                )
            )
        assert (received[0] == received[1]) == (x == 0)
    print(
        "lookup_same_answer_transcripts=4 arbitrary_keys=true same_nonce_both_legal=true"
    )


def reflection_game(logs):
    machine = variant.Reflection(64)
    wa = [(j % 4) for j in range(machine.nw)]
    wb = wa.copy()
    wb[1] += 1
    model, tc, proof, left, right = releases(machine, wa, wb, logs)
    previous = bytes(32)
    sk = group.random_scalar()
    for i in range(3):
        # Both functions agree on every input with first bit zero.
        # Derive subsequent private inputs from the actual prior proof.
        x = [0] + [(previous[j // 8] >> (j % 8)) & 1 for j in range(63)]
        nonce = previous
        job = variant.job_id(machine, model, tc, nonce)
        coins = [group.random_scalar() for _ in x]
        with patch.object(group, "random_scalar", side_effect=coins) as stream:
            query = variant.request(machine, model, tc, nonce, x, sk)
            assert stream.call_count == len(coins)
        args = (machine, model, tc, nonce, query)
        ctx, bases = variant.statement(*args)
        u = reg.fresh()
        v = (
            u
            + sum(
                (a - b) * k
                for a, b, k in zip(left.table[1:], right.table[1:], coins, strict=True)
            )
        ) % Q
        padding = [0] * (len(bases) - len(left.table) - 2)
        w = [*left.table, left.t, u, *padding]
        ww = [*right.table, right.t, v, *padding]
        public = fold.dot(w, bases)
        assert public == fold.dot(ww, bases)
        m = fresh(len(bases))

        def answer(tape, state, coin, args=args):
            with patch.object(fold, "randbelow", side_effect=tape) as stream:
                ret = tape_call(
                    reg, [coin], variant.respond, *args, state.table, state.t
                )
                assert stream.call_count == len(tape)
            return ret

        out = answer(m, left, u)
        c = fold.hash_scalar(
            fold.context(ctx, bases),
            b"schnorr",
            fold.pack(out[1][0]),
            fold.pack(public),
        )
        mm = shift(m, c, w, ww)
        assert out == answer(mm, right, v) and shift(mm, c, ww, w) == m
        value = variant.receive(machine, model, tc, proof, nonce, sk, query, *out)
        assert value == variant.serial(x, wa) == variant.serial(x, wb)
        previous = sha256(job + fold.pack(out[1][0]) + group.scalar(out[1][2])).digest()
    assert variant.serial([1] + [0] * 63, wa) != variant.serial([1] + [0] * 63, wb)
    print(
        "reflection_same_answer_transcripts=3 including_all_fold_rounds=true adaptive_inputs=true"
    )


def simulate_bit(ctx, query):
    """Use only public inputs. Return a simulated proof and ROM table."""
    raw = token_bytes(64)
    total = int.from_bytes(raw, "little") % Q
    c0, z0, z1 = fresh(3)
    c1 = (total - c0) % Q
    first = bit.query_first(query, 0, c0, z0)
    second = bit.query_first(query, 1, c1, z1)
    key = (b"challenge", *ctx, b"bit", *first, *second)
    return reg.vec([c0, c1, z0, z1]), {key: raw}


def simulate_vector(job, pk, items):
    """Simulate the exact nonzero challenge sampler, including rejections."""
    n = len(items)
    ctx = variant.query_id(job, pk, items)
    rho = reg.coin(variant.DOMAIN + b"/bits", ctx)
    raws = []
    for _ in range(256):
        raw = token_bytes(64)
        raws.append(raw)
        c = int.from_bytes(raw[:32], "little") & ((1 << Q.bit_length()) - 1)
        if 0 < c < Q:
            break
    else:
        raise ValueError("hash-to-field rejection limit")
    key, u = fresh(2)
    z, r = fresh(n), fresh(n)
    d1 = group.mul(reg.fresh(), group.H)
    key_mask = group.sub(group.mul(key, bit.G), group.mul(c, pk))
    masks = []
    for (a, b), v, w in zip(items, z, r, strict=True):
        s, t = bit.encrypt(pk, v, w)
        masks.extend([group.sub(s, group.mul(c, a)), group.sub(t, group.mul(c, b))])
    d0 = group.sub(group.commit([variant.bit_check(z, c, rho)], u), group.mul(c, d1))
    prefix = (reg.DOMAIN + variant.DOMAIN + b"/query", ctx, key_mask, *masks, d0, d1)
    programmed = {(*prefix, i.to_bytes(1, "little")): raw for i, raw in enumerate(raws)}
    return d1 + reg.vec([c, key, u, *z, *r]), programmed


def issuer_game():
    # Only the proof experiment has a programmable hash. The earlier
    # release and reply couplings use the ordinary unmodified hashes.
    digest = group._digest
    machine = variant.Reflection(64)
    pin, model, pk = [group.generator(tag) for tag in (b"table", b"model", b"key")]
    nonce = token_bytes(32)
    job = variant.job_id(machine, model, pin, nonce)
    for random_payload in (False, True):
        items = [
            bit.encrypt(pk, i % 2, group.random_scalar()) for i in range(machine.n)
        ]
        if random_payload:
            items = [(a, group.mul(reg.fresh(), bit.G)) for a, _ in items]
        query = (pk, *items[0])
        ctx = bit.statement(pin, job, query)
        one, oracle = simulate_bit(ctx, query)
        joint, other = simulate_vector(job, pk, items)
        assert oracle.keys().isdisjoint(other)
        oracle.update(other)
        remaining = set(oracle)

        def programmed(*key, oracle=oracle, remaining=remaining):
            if key in oracle:
                remaining.discard(key)
                return oracle[key]
            return digest(*key)

        with patch.object(group, "_digest", new=programmed):
            assert bit.legal(ctx, query, one)
            variant.statement(machine, model, pin, nonce, (pk, items, joint))
            assert not remaining
    # A maliciously chosen but honestly certified table can predetermine
    # what one bit of *post-decryption* feedback would disclose.
    graph = reg.Graph.load(json.loads(reg.CHAIN.read_text()))
    w = reg.example_release(graph, [0, 255])
    s, t = fresh(2)
    model = group.commit(w, s)
    tc, proof = reg.prove(graph, w, s, graph.witness(w), t)
    job = reg.context(graph, model, tc, nonce)
    for x in (0, 1):
        sk = group.random_scalar()
        query, qp = bit.request(tc, job, group.mul(sk, bit.G), x, group.random_scalar())
        reply, rp = bit.respond(tc, job, query, qp, [0, 255], t)
        y = reg.receive_registered(
            graph, model, tc, proof, nonce, sk, query, qp, reply, rp
        )
        assert (y == 255) == bool(x)
    print("programmable_query_checks=4 post_decryption_flag_equals_bit=true")


def run():
    # Draw the group generators with known coordinate representations.
    # Keep the independent ElGamal message generator and all hashes intact.
    logs = [group.random_scalar() for _ in range(256)]
    points = [group.mul(w, group.H) for w in logs]
    with patch.object(group, "G", side_effect=points.__getitem__):
        lookup_game(logs)
        reflection_game(logs)
    print("registration_tape_roundtrips=2 known_logs_test_only=true")
    issuer_game()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    run()
