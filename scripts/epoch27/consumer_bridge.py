"""Private signed floor argmax on log_opening.py's exact Pedersen points.

Run python3 -B scripts/epoch27/consumer_bridge.py. Requires libsodium, Cargo
nightly and cached crates (see consumer_bridge.rs). Variable-time control.
"""
import json
from functools import cache
from pathlib import Path
from secrets import token_bytes
from statistics import median
from subprocess import check_output
from time import perf_counter

import hidden_linear as g
import log_opening as log
from weight_opening import P, U, encode, fresh, scalar_commit

DOMAIN = b"epoch27/consumer-bridge/floor256-i32-first/v1"
D = 256
OFFSET = 1 << 31


@cache
def helper():
    output = check_output([
        "cargo", "+nightly", "-Zscript", "build", "--release", "--offline",
        "-j", "2", "--manifest-path", str(Path(__file__).with_suffix(".rs")),
        "--message-format=json-render-diagnostics",
    ])
    return next(a["executable"] for a in map(json.loads, output.splitlines())
                if a.get("executable"))


def ranges(mode, statement, items):
    # Separate process. The verify branch only receives the public points.
    n = len(items)
    if mode == "prove":
        payload = b"".join(v.to_bytes(4, "little") + g.scalar(b) for v, b in items)
    else:
        payload = b"".join(items)
        n -= 1  # final item is the proof
    return check_output([helper(), mode, str(n)], input=U + g.H + statement + payload)


def forms(scores, q, winner, *, public):
    """Same affine constraints on (value,blind) or on compressed points."""
    if public:
        add, sub = g.add, g.sub
        const = lambda x: g.mul(x, U)
        dq = g.mul(D, q)
    else:
        add = lambda a, b: ((a[0]+b[0]) % P, (a[1]+b[1]) % P)
        sub = lambda a, b: ((a[0]-b[0]) % P, (a[1]-b[1]) % P)
        const = lambda x: (x, 0)
        dq = (D*q[0] % P, D*q[1] % P)
    offset = const(OFFSET)
    shifted = [add(s, offset) for s in scores]
    r = sub(shifted[winner], dq)
    high = add(dq, const(D-1))
    low = sub(dq, const(1))
    gaps = [sub(low if j < winner else high, t)
            for j, t in enumerate(shifted) if j != winner]
    values = [q, r, sub(const(D-1), r), *shifted, *gaps]
    m = 1 << (len(values)-1).bit_length()
    return values + [const(0)] * (m-len(values))


def statement(context, packet, winner, quotient):
    return g._digest(DOMAIN, b"decision", context, packet, g.scalar(winner), quotient)[:32]


def prove(context, packet, openings):
    if any(type(v) is not int or not 0 <= v < P for pair in openings for v in pair):
        raise ValueError("noncanonical endpoint opening")
    scores = [(d + OFFSET) % P for d, _ in openings]
    if max(scores) >= 2*OFFSET:
        raise ValueError("not signed 32-bit scores")
    winner = max(range(len(scores)), key=lambda j: scores[j] // D)
    q = scores[winner] // D, fresh()
    quotient = scalar_commit(*q)
    digest = statement(context, packet, winner, quotient)
    proof = ranges("prove", digest, forms(openings, q, winner, public=False))
    return winner, quotient + proof


def _check_ranges(context, packet, n, winner, proof):
    """Call only after checking the ordered n-row opening against this job."""
    if (type(winner) is not int or not 0 <= winner < n or not isinstance(proof, bytes)
            or len(packet) < 32*n or not g.valid(proof[:32])):
        return False
    quotient = proof[:32]
    scores = [packet[i:i+32] for i in range(0, n*32, 32)]
    points = forms(scores, quotient, winner, public=True)
    # 4 commitments, 3 scalars, two points per IPA fold and 2 final scalars.
    rounds = (32*len(points)).bit_length()-1
    if len(proof) != 32*(1 + 9 + 2*rounds):
        return False
    digest = statement(context, packet, winner, quotient)
    return ranges("verify", digest, [*points, proof[32:]]) == b"\x01"


def request(job, releases, right):
    return g._digest(DOMAIN, job, *[pin for pin, _ in releases], encode(right))


def verify(job, releases, rows, right, packet, winner, proof, *, external_opening=True):
    """The caller pins an ordered list of single-row releases and a public input."""
    if (not job or any(width != len(right) for _, width in releases)
            or any(type(x) is not int or not 0 <= x < P for x in right)):
        return False
    context = request(job, releases, right)
    n = len(releases)
    return (log.verify_batch(releases, context, rows, [[1]] * n, right, packet,
                             external_opening=external_opening)
            and _check_ranges(context, packet, n, winner, proof))


def experiment(n, trials, *, external_opening=True):
    # The second and third rows tie after flooring. Raw maximum would pick 2.
    x = [256, 1, -32, 8, 3, -4, -7, 9]
    w = [[-1, -1], [-1, 0], [0, -1]] + [[-2-j%100, j%100] for j in range(n-3)]
    # Dense tail orthogonal to x. Integer weights stay in [-127,127].
    w = [row + [i%8, 4*(i%8), 3, 4, -1, 0] for i, row in enumerate(w)]
    right = [v % P for v in x]
    start = perf_counter()
    blinds = [fresh() for _ in w]
    rows = [[g.commit(row, b)] for row, b in zip(w, blinds, strict=True)]
    releases = [(g.release_id(row, len(x)), len(x)) for row in rows]
    registration = perf_counter() - start
    lefts = [[1]] * n
    job = token_bytes(32)
    context = request(job, releases, right)

    def check(packet, winner, proof):
        return verify(job, releases, rows, right, packet, winner, proof,
                      external_opening=external_opening)

    times = []
    for _ in range(trials+1):
        start = perf_counter()
        raw = [sum(a*b for a, b in zip(row, x, strict=True)) for row in w]
        ref = max(range(n), key=lambda i: raw[i] // D)
        t1 = perf_counter()
        packet, openings = log.prove_batch(releases, context, [[row] for row in w],
                                            [[b] for b in blinds], lefts, right,
                                            external_opening=external_opening)
        t2 = perf_counter()
        winner, proof = prove(context, packet, openings)
        t3 = perf_counter()
        assert log.verify_batch(releases, context, rows, lefts, right, packet,
                                external_opening=external_opening)
        t4 = perf_counter()
        assert _check_ranges(context, packet, n, winner, proof)
        t5 = perf_counter()
        assert winner == ref == 1 and raw[:3] == [-257, -256, -1]
        times.append((t1-start, t2-t1, t3-t2, t4-t3, t5-t4))
    assert check(packet, winner, proof)
    print(n, f"rows, external_opening={external_opening}, bytes (opening, consumer, total)", len(packet), len(proof),
          len(packet)+len(proof))
    print("median ms (clear, open P, decision P, open V, decision V), registration ms",
          *[round(1000*median(col), 4) for col in zip(*times[1:])],
          round(1000*registration, 4))
    if n != 7 or not external_opening:
        return

    # A valid proof for d_1 + 1, even under the original statement digest,
    # fails against the original verifier-derived commitments.
    altered = openings.copy()
    d, b = altered[1]
    altered[1] = (d+1, b)
    other_packet = packet[:32] + scalar_commit(*altered[1]) + packet[64:]
    other = prove(context, other_packet, altered)
    assert _check_ranges(context, other_packet, n, *other)
    assert not check(other_packet, *other)
    assert not check(packet, *other)
    assert not check(packet, *prove(context, packet, altered))
    assert not check(packet, *prove(context + b"!", packet, openings))
    assert not check(packet, 2, proof)
    assert not check(packet, winner, proof[:-1])
    assert not check(packet, winner, bytes([255])*32 + proof[32:])
    assert not verify(job + b"!", releases, rows, right, packet, winner, proof)
    assert not verify(job, releases[::-1], rows[::-1], right, packet, winner, proof)
    try:
        prove(context, packet, [*openings[:-1], (openings[-1][0]+P, openings[-1][1])])
    except ValueError:
        pass
    else:
        raise AssertionError("noncanonical scalar accepted")

    # A real proof for the WRONG winner if only the quotient bound is dropped.
    # Set q = t_2 / 256 in F_P so r=0, even though t_2 is 255 mod 256.
    q = ((OFFSET-1)*pow(D, -1, P) % P, fresh())
    quotient = scalar_commit(*q)
    fake = forms(openings, q, 2, public=False)
    assert fake[0][0] >= 2**32 and fake[1][0] == 0
    digest = statement(context, packet, 2, quotient)
    weak = ranges("prove", digest, [(0, 0), *fake[1:]])
    points = forms([packet[i:i+32] for i in range(0, n*32, 32)], quotient, 2, public=True)
    assert ranges("verify", digest, [g.ZERO, *points[1:], weak]) == b"\x01"
    assert not check(packet, 2, quotient + weak)
    print("crossed value, context, winner, length and scalar controls passed")
    print("unbounded quotient accepts false winner 2, full verifier rejects")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    helper()
    experiment(7, 3, external_opening=False)
    experiment(7, 5)
    experiment(127, 3)
