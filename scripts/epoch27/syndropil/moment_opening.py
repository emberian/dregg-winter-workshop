"""Open M31 power moments on an externally pinned 16 × 64 signal.

Run python3 -B scripts/epoch27/syndropil/moment_opening.py with libsodium.
The verifier has a commitment, a job context and a fixed moment budget.
It never gets the registration witness. See the note for the trusted input
range, signal provenance and what the public syndromes themselves reveal.
"""

import json
import sys
from dataclasses import dataclass
from pathlib import Path
from secrets import token_bytes
from statistics import median
from time import perf_counter

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import hidden_linear as g
import log_opening as log
import trajectory_locator as loc
from weight_opening import scalar_commit

DOMAIN = b"epoch27/committed-m31-moments/v1"
P, Q = loc.P, g.Q
N = loc.ROWS * loc.LAYERS
BASES = tuple(loc.node(i % loc.ROWS, i // loc.ROWS) for i in range(N))
assert len(set(BASES)) == N == 1024
LIFT_BYTES = 9
BOUND = N * (P - 1) ** 2
assert BOUND < 1 << (8 * LIFT_BYTES) < Q
IPA_BYTES = 32 * (7 + 2 * (N - 1).bit_length())
MEASUREMENTS = (
    Path(__file__).resolve().parents[3] / "docs/notes/syndropil/frequency-live.json"
)


def _hash(*parts):
    return g._digest(DOMAIN, *parts)[:32]


def _powers(z):
    # Canonical M31 representatives as integers, before any Ristretto work.
    x = 1
    out = []
    for _ in range(N):
        out.append(x)
        x = x * z % P
    return out


def _queries(s):
    return [_powers(pow(loc.G, k, P)) for k in range(2 * s)]


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def _lifts(xs):
    return b"".join(x.to_bytes(LIFT_BYTES, "little") for x in xs)


def _unpack(raw):
    return [
        int.from_bytes(raw[i : i + LIFT_BYTES], "little")
        for i in range(0, len(raw), LIFT_BYTES)
    ]


def _compact(xs):
    return b"".join((x % P).to_bytes(4, "little") for x in xs)


def _canonical(signal):
    return len(signal) == N and all(type(x) is int and 0 <= x < P for x in signal)


@dataclass(frozen=True)
class Statement:
    # Both fields are inputs from an independent registrar, never parsed
    # from the proof. The context binds the job, units and ordering.
    context: bytes
    commitment: bytes

    def __post_init__(self):
        if (
            type(self.context) is not bytes
            or len(self.context) != 32
            or not g.valid(self.commitment)
        ):
            raise ValueError("malformed statement")

    @property
    def pin(self):
        return g.release_id([self.commitment], N)


@dataclass(frozen=True)
class Witness:
    values: tuple[int, ...]
    blind: int


def register(values, context):
    """The registrar must know that every committed coordinate is canonical."""
    v = tuple(values)
    if not _canonical(v):
        raise ValueError("need 1024 canonical M31 entries")
    b = g.random_scalar()
    return Statement(context, g.commit(v, b)), Witness(v, b)


def announce(witness, s):
    if s not in (4, 6):
        raise ValueError("budget")
    return _lifts(_dot(witness.values, w) for w in _queries(s))


def _point(state):
    # Rejection sample the entire field (including 0), not bytes modulo P.
    i = 0
    while True:
        v = int.from_bytes(_hash(b"point", state, g.scalar(i))[:4], "little") & P
        if v < P:
            return v
        i += 1


@dataclass(frozen=True)
class Session:
    statement: Statement
    budget: int
    first: bytes
    nonce: bytes

    @classmethod
    def begin(cls, statement, budget, first):
        """Verifier fixes the first message and only then issues fresh coins."""
        return cls(statement, budget, first, token_bytes(32))

    def __post_init__(self):
        if type(self.budget) is not int or self.budget not in (4, 6):
            raise ValueError("budget")
        if type(self.nonce) is not bytes or len(self.nonce) != 32:
            raise ValueError("nonce")
        if (
            type(self.first) is not bytes
            or len(self.first) != 2 * self.budget * LIFT_BYTES
            or max(_unpack(self.first)) > BOUND
        ):
            raise ValueError("invalid moment encoding")

    @property
    def state(self):
        return _hash(
            b"session",
            self.statement.context,
            self.statement.pin,
            g.scalar(self.budget),
            self.first,
            self.nonce,
        )

    def batch(self, extra):
        z = _point(self.state)
        values = _unpack(self.first + extra)
        queries = _queries(self.budget) + [_powers(z)]
        # Fix every lift, including the extra opening, before hashing
        # independent coefficients. Mix in the group field, not in M31.
        state = _hash(b"batch", self.state, g.scalar(z), extra)
        weights = [
            g.challenge(DOMAIN, b"mix", state, g.scalar(i)) for i in range(len(values))
        ]
        right = [_dot(weights, col) % Q for col in zip(*queries, strict=True)]
        return state, right, _dot(weights, values) % Q


def respond(session, witness):
    extra = _lifts([_dot(witness.values, _powers(_point(session.state)))])
    ctx, right, _ = session.batch(extra)
    packet, (_, gamma) = log.prove(
        session.statement.pin, ctx, [witness.values], [witness.blind], [1], right
    )
    return extra + g.scalar(gamma) + packet


def _decode(values, budget):
    candidate = loc.locate([x % P for x in values], budget=budget)
    if candidate is None:
        return None
    return {r + loc.ROWS * l: v for (r, l), v in candidate.items()}


def verify(session, body):
    """Only 'located' returns a certified sparse candidate, possibly empty.

    Other outcomes must never be interpreted as an all-zero residual.
    """
    if type(body) is not bytes or len(body) != LIFT_BYTES + 32 + IPA_BYTES:
        return "invalid", None
    extra = body[:LIFT_BYTES]
    gamma = int.from_bytes(body[LIFT_BYTES : LIFT_BYTES + 32], "little")
    packet = body[LIFT_BYTES + 32 :]
    observed = int.from_bytes(extra, "little")
    if observed > BOUND or gamma >= Q:
        return "invalid", None
    ctx, right, target = session.batch(extra)
    if scalar_commit(target, gamma) != packet[:32]:
        return "invalid", None
    pin = session.statement.pin
    if not log.verify(pin, ctx, [session.statement.commitment], [1], right, packet):
        return "invalid", None
    candidate = _decode(_unpack(session.first), session.budget)
    if candidate is None:
        return "no_sparse_solution", None
    z = _point(session.state)
    check = sum(v * pow(z, i, P) for i, v in candidate.items()) % P
    if check != observed % P:
        return "inconsistent", None
    # We have the stronger lifted values anyway. Enforce those as well
    # before returning a sparse answer, including its exact integer L1.
    for v, row in zip(
        _unpack(session.first + extra),
        _queries(session.budget) + [_powers(z)],
        strict=True,
    ):
        if sum(c * row[i] for i, c in candidate.items()) != v:
            return "inconsistent", None
    return "located", candidate


# If the application only wants complete sparse explanations, a different
# statement is cheaper: the decoded vector must open the entire commitment.
# An ordinary Schnorr proof of the residual blind makes this exact in the
# commitment field. No moment quotient, no opening for a dense fallback.
def _challenge(st, s, raw, announcement):
    return g.challenge(
        DOMAIN, b"exact-sparse", st.context, st.pin, g.scalar(s), raw, announcement
    )


def exact_prove(statement, s, witness):
    raw = _compact(_unpack(announce(witness, s)))
    k = g.random_scalar()
    a = g.mul(k, g.H)
    c = _challenge(statement, s, raw, a)
    return raw + a + g.scalar(k + c * witness.blind)


def exact_verify(statement, s, body):
    if (
        type(s) is not int
        or s not in (4, 6)
        or type(body) is not bytes
        or len(body) != 8 * s + 64
    ):
        return None
    raw, a, b = body[:-64], body[-64:-32], body[-32:]
    values = [int.from_bytes(raw[i : i + 4], "little") for i in range(0, len(raw), 4)]
    response = int.from_bytes(b, "little")
    if max(values) >= P or not g.valid(a) or a == g.ZERO or response >= Q:
        return None
    candidate = _decode(values, s)
    if candidate is None:
        return None
    c = _challenge(statement, s, raw, a)
    if c == 0:
        return None
    sparse = g.msm(candidate.values(), [g.G(j) for j in candidate])
    residual = g.sub(statement.commitment, sparse)
    if g.mul(response, g.H) != g.add(a, g.mul(c, residual)):
        return None
    return candidate


def fixtures():
    """Only use amplitudes actually determined by the retained counts."""
    data = json.loads(MEASUREMENTS.read_bytes())
    assert (data["rows"], data["layers"], data["p"], data["generator"]) == (
        loc.ROWS,
        loc.LAYERS,
        P,
        loc.G,
    )
    m = data["measurements"]
    cases = {}
    for label in ("honest_a", "honest_b", "one", "crossed"):
        record = m[label]
        n = record["changed_rows"]
        if label == "crossed":
            assert n == 64 * 6 and record["changed_words"] == n * 5120 - 1
            # We do not know which row contains the single equal word.
            values = [int(i % loc.ROWS >= 10) for i in range(N)]
            units = b"suffix-row-has-mismatch"
        else:
            coords = record["s6"]["locations"]
            assert record["s6"]["matches_exact"] and len(coords) == n
            assert record["changed_words"] == n * 5120
            values = [0] * N
            for row, layer in coords:
                assert (row, layer) in loc.DOMAIN and row >= 10
                values[loc.ROWS * layer + row] = 5120
            units = b"mismatching-word-count"
        assert sum(bool(x) for x in values) == n
        context = _hash(
            b"fixture", units, b"index=row+16*layer", bytes.fromhex(record["pin"])
        )
        cases[label] = (context, values)
    assert [j for j, x in enumerate(cases["one"][1]) if x] == list(range(602, 608))
    return cases


def controls(cases):
    from dataclasses import replace
    from locator_live import kernel

    def expect_error(fn, *args):
        try:
            fn(*args)
        except ValueError:
            return
        raise AssertionError("malformed input accepted")

    statement, witness = register(cases["one"][1], cases["one"][0])
    values = witness.values
    truth = {i: x for i, x in enumerate(values) if x}
    first = announce(witness, 6)
    session = Session.begin(statement, 6, first)
    body = respond(session, witness)
    short = exact_prove(statement, 6, witness)
    assert verify(session, body) == ("located", truth)
    assert exact_verify(statement, 6, short) == truth
    assert len(first) == 108 and len(body) == 905 and len(short) == 112

    # Do not conflate a valid proof with a successful sparse decode.
    for name, budget in [("honest_a", 4), ("honest_b", 6), ("one", 4), ("crossed", 6)]:
        context, a = cases[name]
        st, w = register(a, context)
        s = Session.begin(st, budget, announce(w, budget))
        outcome, answer = verify(s, respond(s, w))
        exact = exact_verify(st, budget, exact_prove(st, budget, w))
        if name.startswith("honest"):
            assert (outcome, answer, exact) == ("located", {}, {})
        else:
            assert (outcome, answer, exact) == ("no_sparse_solution", None, None)
        print(name, "s", budget, outcome)

    # Kernel addition lives on suffix rows of other layers. Use canonical
    # field entries. The integer moments differ, the M31 moments coincide.
    other = list(values)
    for (row, layer), v in kernel().items():
        other[loc.ROWS * layer + row] = v
    assert sum(bool(v) for v in other) == 19
    st, w = register(other, statement.context)
    h = announce(w, 6)
    assert h != first and _compact(_unpack(h)) == short[:48]
    s = Session.begin(st, 6, h)
    b = respond(s, w)
    assert _decode(_unpack(h), 6) == truth
    z = _point(s.state)
    assert (_dot(_powers(z), other) - _dot(_powers(z), values)) % P
    assert verify(s, b) == ("inconsistent", None)
    assert exact_verify(st, 6, exact_prove(st, 6, w)) is None
    assert exact_verify(st, 6, short) is None
    # Rebind the rows and forge a fresh transcript under the old pin.
    assert verify(session, respond(session, w))[0] == "invalid"
    print(
        "19-entry committed control: 12 M31 moments match; fresh evaluation and exact opening reject"
    )

    # Adding P preserves all advertised residues. Recompute the entire
    # proof against the false lifted header. The IPA alone is valid, but
    # its endpoint does not represent the mixed claimed value.
    claims = _unpack(first)
    claims[1] += P
    forged = Session.begin(statement, 6, _lifts(claims))
    fake = respond(forged, witness)
    ctx, right, _ = forged.batch(fake[:LIFT_BYTES])
    assert log.verify(
        statement.pin, ctx, [statement.commitment], [1], right, fake[LIFT_BYTES + 32 :]
    )
    assert verify(forged, fake)[0] == "invalid"
    assert verify(Session.begin(statement, 6, first), body)[0] == "invalid"
    for v in [-1, P, True]:
        expect_error(register, [v, *values[1:]], statement.context)
    for bad in [first[:-1], first + b"x", _lifts([BOUND + 1]) + first[9:]]:
        expect_error(Session.begin, statement, 6, bad)
    for bad in [
        body[:-1],
        body + b"x",
        _lifts([BOUND + 1]) + body[9:],
        body[:9] + Q.to_bytes(32, "little") + body[41:],
        body[:-32] + Q.to_bytes(32, "little"),
    ]:
        assert verify(session, bad)[0] == "invalid"
    for pos in (0, 9, 41, 73, len(body) - 1):
        changed = bytearray(body)
        changed[pos] ^= 1
        assert verify(session, bytes(changed))[0] == "invalid"
    for bad in [
        short[:-1],
        short + b"x",
        P.to_bytes(4, "little") + short[4:],
        short[:-32] + Q.to_bytes(32, "little"),
        short[:48] + g.ZERO + short[80:],
    ]:
        assert exact_verify(statement, 6, bad) is None
    # A false source context is not evidence of actual replay. A proposer
    # controlling the pin could legitimately certify zeros under that label.
    alternate, zero = register([0] * N, statement.context)
    zproof = exact_prove(alternate, 6, zero)
    assert exact_verify(alternate, 6, zproof) == {}
    assert exact_verify(statement, 6, zproof) is None
    reversed_pin, _ = register(values[::-1], statement.context)
    for wrong in [alternate, reversed_pin, replace(statement, context=token_bytes(32))]:
        assert verify(replace(session, statement=wrong), body)[0] == "invalid"
        assert exact_verify(wrong, 6, short) is None
    # No wraparound even on the maximal signal.
    dense = [P - 1] * N
    assert _dot(dense, dense) == BOUND
    print(
        "prefix, point nonce, endpoint, job, row order, scalar, framing, lift and registration controls passed"
    )


def benchmark(case, runs=9):
    context, values = case
    times = []
    for i in range(runs + 1):
        t0 = perf_counter()
        statement, witness = register(values, context)
        t1 = perf_counter()
        first = announce(witness, 6)
        session = Session.begin(statement, 6, first)
        body = respond(session, witness)
        t2 = perf_counter()
        status, answer = verify(session, body)
        t3 = perf_counter()
        short = exact_prove(statement, 6, witness)
        t4 = perf_counter()
        expected = exact_verify(statement, 6, short)
        t5 = perf_counter()
        assert status == "located" and expected == answer and len(answer) == 6
        if i:
            times.append(
                [
                    (b - a) * 1000
                    for a, b in zip(
                        [t0, t1, t2, t3, t4], [t1, t2, t3, t4, t5], strict=True
                    )
                ]
            )
    print(
        "median ms over",
        runs,
        "warm trials (register, mixed exchange, verify, exact prove, exact verify)",
        [round(median(col), 3) for col in zip(*times, strict=True)],
    )
    print(
        "bytes (commitment, lifted moments, nonce, response, exact instead)",
        len(statement.commitment),
        len(first),
        len(session.nonce),
        len(body),
        len(short),
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires enabled assertions")
    cases = fixtures()
    controls(cases)
    benchmark(cases["one"])
