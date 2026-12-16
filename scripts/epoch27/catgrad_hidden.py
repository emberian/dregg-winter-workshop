"""Compile an acyclic Catgrad scalar graph to a masked quadratic relation.

Register the secret weights once and certify an encrypted query table. A
query is one secret bit, the authorized answer one byte. See cox-catgrad.md
for the game, caveats and why the table does not scale to arbitrary inputs.
This experiment uses the Ristretto scalar field, not floating point.
"""

import json
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from secrets import randbelow, token_bytes

import hidden_linear as group
import oblivious_lookup as lookup

P = group.Q
DOMAIN = b"epoch27/catgrad/lookup/v1"
CHAIN = Path(__file__).with_name("catgrad") / "chain.json"


def fresh():
    return randbelow(P)


def vec(items):
    return b"".join(group.scalar(x) for x in items)


def coin(label, *items):
    # Rejection in [1,P). In the random-oracle model both challenges
    # are uniform nonzero scalars. The bound for degree d is d/(P-1).
    for i in range(256):
        raw = group._digest(DOMAIN + label, *items, i.to_bytes(1, "little"))
        x = int.from_bytes(raw[:32], "little") & ((1 << P.bit_length()) - 1)
        if 0 < x < P:
            return x
    raise ValueError("hash-to-field rejection limit")


def combine(x, c, y):
    return [(a + c * b) % P for a, b in zip(x, y, strict=True)]


@dataclass(frozen=True)
class Graph:
    inputs: tuple
    ops: tuple
    output: int

    @staticmethod
    def load(data):
        ins, ops, out = data["inputs"], data["ops"], data["outputs"]
        if len(out) != 1 or not ins or len(set(ins)) != len(ins):
            raise ValueError("invalid interface")
        seen = set(ins)
        for op, left, right, dest in ops:
            if (
                op not in ("add", "sub", "mul")
                or any(type(i) is not int for i in (left, right, dest))
                or left not in seen
                or right not in seen
                or dest in seen
            ):
                raise ValueError("expected topological order with a unique producer")
            seen.add(dest)
        if out[0] not in seen or not all(
            type(i) is int and i >= 0 for i in [*seen, *out]
        ):
            raise ValueError("invalid wire")
        return Graph(tuple(ins), tuple(tuple(o) for o in ops), out[0])

    def pin(self):
        return sha256(
            json.dumps(
                [self.inputs, self.ops, self.output], separators=(",", ":")
            ).encode()
        ).digest()

    @property
    def nw(self):
        return len(self.inputs) - 1

    @property
    def nm(self):
        return sum(op == "mul" for op, *_ in self.ops)

    @property
    def nz(self):
        return 2 * (self.nm + 8)

    def execute(self, x, w, products=None):
        # One assignment per quotient vertex. Only a multiplicative output
        # requires its own witness. Additive wires stay linear in the inputs.
        values = dict(zip(self.inputs, [x, *w], strict=True))
        gates = []
        for op, l, r, d in self.ops:
            a, b = values[l], values[r]
            if op == "mul":
                v = a * b % P if products is None else products[len(gates)]
                gates.append((a, b, v))
            else:
                v = (a + b if op == "add" else a - b) % P
            values[d] = v
        return values[self.output], gates

    def witness(self, w):
        words = []
        for bit in (0, 1):
            value, gates = self.execute(bit, w)
            if value >= 256:
                raise ValueError("answer does not fit one byte")
            words.extend(z for _, _, z in gates)
            words.extend((value >> i) & 1 for i in range(8))
        return words

    def relation(self, w, z, t, rho):
        # Homogenize with t. For any fixed rho, everything here has
        # degree two except the output map, which has degree one.
        if len(w) != self.nw or len(z) != self.nz:
            raise ValueError("wrong witness length")
        residuals = []
        table = []
        for bit in (0, 1):
            i = bit * (self.nm + 8)
            out, gates = self.execute(bit * t, w, z[i : i + self.nm])
            digits = z[i + self.nm : i + self.nm + 8]
            table.append(out)
            residuals.extend(a * b - t * c for a, b, c in gates)
            residuals.extend(v * (v - t) for v in digits)
            residuals.append(t * (out - sum(v << j for j, v in enumerate(digits))))
        total = 0
        for value in reversed(residuals):
            total = (rho * total + value) % P
        return table, total


def checks(graph, model, table, points, response, rho, c):
    """Verify one interactive transcript for specified public coins."""
    if not (0 < rho < P and 0 < c < P):
        return False
    zc, aw, az, at, d0, d1 = points
    w = response[: graph.nw]
    z = response[graph.nw : -4]
    out, residual = graph.relation(w, z, c, rho)
    for (claim, mask, public), blind in zip(
        ((w, aw, model), (z, az, zc), (out, at, table)), response[-4:-1], strict=True
    ):
        if group.commit(claim, blind) != group.add(mask, group.mul(c, public)):
            return False
    return group.commit([residual], response[-1]) == group.add(d0, group.mul(c, d1))


def prove(graph, weights, wblind, z, table_blind):
    # Caller pins model, table and circuit independently of proof bytes.
    # Allows inconsistent witnesses here deliberately for negative controls.
    zblind = fresh()
    model = group.commit(weights, wblind)
    table, _ = graph.relation(weights, z, 1, 0)
    tc = group.commit(table, table_blind)
    zc = group.commit(z, zblind)
    stmt = (graph.pin(), model, tc, zc)
    rho = coin(b"equations", *stmt)
    kw = [fresh() for _ in weights]
    kz = [fresh() for _ in z]
    kt, q0 = graph.relation(kw, kz, 0, rho)
    _, q2 = graph.relation(weights, z, 1, rho)
    _, total = graph.relation(combine(kw, 1, weights), combine(kz, 1, z), 1, rho)
    q1 = (total - q0 - q2) % P
    a, b, d, e, f = (fresh() for _ in range(5))
    masks = (
        group.commit(kw, a),
        group.commit(kz, b),
        group.commit(kt, d),
        group.commit([q0], e),
        group.commit([q1], f),
    )
    c = coin(b"step", *stmt, *masks)
    resp = combine(
        kw + kz + [a, b, d, e], c, weights + z + [wblind, zblind, table_blind, f]
    )
    return tc, zc + b"".join(masks) + vec(resp)


def verify(graph, model, tc, proof):
    if not isinstance(proof, bytes) or len(proof) != 32 * (6 + graph.nw + graph.nz + 4):
        return False
    points = tuple(proof[j : j + 32] for j in range(0, 192, 32))
    if not all(group.valid(p) for p in (model, tc, *points)):
        return False
    response = lookup.decode_scalars(proof[192:], graph.nw + graph.nz + 4)
    if response is None:
        return False
    stmt = (graph.pin(), model, tc, points[0])
    rho = coin(b"equations", *stmt)
    c = coin(b"step", *stmt, *points[1:])
    return checks(graph, model, tc, points, response, rho, c)


def simulate(graph, model, tc, rho, c):
    # Special honest-verifier simulation for the interactive equations
    # only. No control over either challenge in the hashed version.
    zc = group.mul(fresh(), group.H)
    w = [fresh() for _ in range(graph.nw)]
    z = [fresh() for _ in range(graph.nz)]
    out, res = graph.relation(w, z, c, rho)
    d1 = group.mul(fresh(), group.H)
    blinds = [fresh() for _ in range(4)]
    values = [w, z, out, [res]]
    masks = [
        group.sub(group.commit(v, b), group.mul(c, p))
        for v, b, p in zip(values, blinds, [model, zc, tc, d1], strict=True)
    ]
    return (zc, *masks, d1), w + z + blinds


def example_release(graph, labels):
    """Choose test weights whose final gate maps the two inputs to bytes."""
    assert graph.nw == 128 and graph.nm == 64 and P % 8 == 5
    for _ in range(128):
        prefix = [fresh() for _ in range(126)]

        def before_last(x, prefix=prefix):
            for a, b in zip(prefix[::2], prefix[1::2], strict=True):
                x = (x + (x + a) * (x + b)) % P
            return x

        u, v = map(before_last, (0, 1))
        if u == v:
            continue
        # Find roots a,b with prescribed a+b and ab in the scalar field.
        total = ((labels[1] - labels[0]) * pow(v - u, -1, P) - 1 - u - v) % P
        prod = (labels[0] - u * (u + 1 + total)) % P
        disc = (total * total - 4 * prod) % P
        root = pow(disc, (P + 3) // 8, P)
        if root * root % P != disc:
            root = root * pow(2, (P - 1) // 4, P) % P
        if root * root % P == disc:
            a = (total + root) * pow(2, -1, P) % P
            weights = prefix + [a, (total - a) % P]
            assert [graph.execute(bit, weights)[0] for bit in (0, 1)] == labels
            return weights
    raise ValueError("could not construct test weights")


def context(graph, model, tc, nonce):
    return sha256(DOMAIN + graph.pin() + model + tc + nonce).digest()


def receive_registered(
    graph, model, tc, cert, nonce, sk, query, query_proof, answer, answer_proof
):
    # Keep a single join port. The caller pins graph, model, nonce and original
    # query locally. No decryption occurs until both statements are verified.
    if len(nonce) != 32 or not verify(graph, model, tc, cert):
        raise ValueError("wrong graph, model or answer table")
    job = context(graph, model, tc, nonce)
    return lookup.receive(sk, tc, job, query, query_proof, answer, answer_proof)


def three_point_control(graph, w, z):
    # Deliberately reuse masks *only* in this interactive extraction test.
    # Returning the transcripts would reveal the model. For the false case
    # choose the line that hits the quadratic at exactly c=1 and c=2.
    rho = group.random_scalar()
    for wrong in (False, True):
        t = z.copy()
        if wrong:
            # Keep Booleanity but break one byte reconstruction equation.
            t[graph.nm] ^= 1
        k = [fresh() for _ in w]
        l = [fresh() for _ in t]
        a, b, d, e, f, g, h, j = (fresh() for _ in range(8))
        kt, q0 = graph.relation(k, l, 0, rho)
        table, q2 = graph.relation(w, t, 1, rho)
        assert bool(q2) == wrong
        _, qsum = graph.relation(combine(k, 1, w), combine(l, 1, t), 1, rho)
        q1 = (qsum - q0 - q2) % P
        model = group.commit(w, g)
        tc = group.commit(table, h)
        points = (
            group.commit(t, j),
            group.commit(k, a),
            group.commit(l, b),
            group.commit(kt, d),
            group.commit([(q0 - 2 * q2) % P], e),
            group.commit([(q1 + 3 * q2) % P], f),
        )
        responses = [
            combine(k + l + [a, b, d, e], c, w + t + [g, j, h, f]) for c in (1, 2, 3)
        ]
        accepted = [
            checks(graph, model, tc, points, msg, rho, c)
            for c, msg in enumerate(responses, 1)
        ]
        assert accepted == [True, True, not wrong]
        if not wrong:
            assert combine(responses[1], -1, responses[0]) == w + t + [g, j, h, f]
        assert not checks(graph, model, tc, points, responses[0], rho, 0)


def test():
    graph = Graph.load(json.loads(CHAIN.read_text()))
    for alias in [False, 0.0]:
        malformed = json.loads(CHAIN.read_text())
        malformed["ops"][0][1] = alias
        try:
            Graph.load(malformed)
        except ValueError:
            continue
        raise AssertionError("accepted non-integer wire")
    answers = [37, 173]
    w = example_release(graph, answers)
    wblind, tblind = fresh(), fresh()
    model = group.commit(w, wblind)
    z = graph.witness(w)
    tc, cert = prove(graph, w, wblind, z, tblind)
    assert tc == group.commit(answers, tblind) and verify(graph, model, tc, cert)
    rho, c = group.random_scalar(), group.random_scalar()
    three_point_control(graph, w, z)
    assert checks(graph, model, tc, *simulate(graph, model, tc, rho, c), rho, c)
    # Mutate coherent openings, then create fresh transcripts rather than
    # only flipping existing proof bytes. Includes a changed middle product
    # whose offset is cancelled at the last gate to keep the output fixed.
    for bit in range(2):
        start = bit * (graph.nm + 8)
        for offset in (0, 31, 63, 64, 71):
            bad = z.copy()
            bad[start + offset] = (bad[start + offset] + 1) % P
            if offset < 63:
                bad[start + 63] = (bad[start + 63] - 1) % P
            fake, proof = prove(graph, w, wblind, bad, tblind)
            if offset != 63:
                assert fake == tc
            assert not verify(graph, model, fake, proof)
    # Different hidden model agreeing on *both* permitted inputs.
    other = example_release(graph, answers)
    alt, proof = prove(graph, other, wblind, graph.witness(other), tblind)
    assert alt == tc and verify(graph, group.commit(other, wblind), alt, proof)
    assert not verify(graph, model, tc, proof)
    # A different permitted wiring is a different statement.
    ops = list(graph.ops)
    j = next(i for i, op in enumerate(ops) if op[0] == "mul")
    op, l, _, d = ops[j]
    ops[j] = (op, l, l, d)
    rewired = Graph.load(
        {"inputs": graph.inputs, "ops": ops, "outputs": [graph.output]}
    )
    assert not verify(rewired, model, tc, cert)
    assert not verify(graph, model, tc, cert[:-1])
    assert not verify(graph, model, tc, cert[:-32] + P.to_bytes(32, "little"))
    assert not verify(graph, model, tc, cert[:32] + b"\xff" * 32 + cert[64:])

    # Only issue a query using the independently pinned graph and model and
    # the table commitment whose certificate the client just checked.
    for bit in range(2):
        sk, r = group.random_scalar(), group.random_scalar()
        nonce = token_bytes(32)
        job = context(graph, model, tc, nonce)
        query, qp = lookup.request(tc, job, group.mul(sk, lookup.G), bit, r)
        reply, rp = lookup.respond(tc, job, query, qp, answers, tblind)
        assert (
            receive_registered(graph, model, tc, cert, nonce, sk, query, qp, reply, rp)
            == answers[bit]
        )
        bad = (reply[0], group.add(reply[1], lookup.G))
        assert not lookup.verify(tc, job, query, qp, bad, rp)
        assert not lookup.verify(
            tc, context(graph, model, tc, token_bytes(32)), query, qp, reply, rp
        )
        assert not lookup.verify(tc, job, query, qp, reply, rp[:-1])
        # Break the join: a valid standalone answer for an uncertified table.
        btab = [37, 174]
        newpin = group.commit(btab, tblind)
        other_job = context(graph, model, newpin, nonce)
        req, qproof = lookup.request(
            newpin, other_job, query[0], bit, group.random_scalar()
        )
        ans, rproof = lookup.respond(newpin, other_job, req, qproof, btab, tblind)
        assert lookup.verify(newpin, other_job, req, qproof, ans, rproof)
        assert not verify(graph, model, newpin, cert)
        for pin in [tc, newpin]:
            try:
                receive_registered(
                    graph, model, pin, cert, nonce, sk, req, qproof, ans, rproof
                )
            except ValueError:
                pass
            else:
                raise AssertionError(
                    "two individually valid statements with different table pins"
                )
    print(
        json.dumps(
            {
                "graph": graph.pin().hex(),
                "gates_per_branch": graph.nm,
                "hidden_weights": graph.nw,
                "auxiliary_words": graph.nz,
                "registration_proof_bytes": len(cert),
                "model_and_table_commitment_bytes": 64,
                "query_bytes_excluding_context": 96 + len(qp),
                "reply_bytes": 64 + len(rp),
                "tested_choices": 2,
                "wrong_witnesses_rejected": 10,
                "alternate_model_rejected": True,
                "uncertified_table_rejected": True,
                "interactive_simulator_accepts": True,
                "two_challenge_impostor_rejected_at_third": True,
            }
        )
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    test()
