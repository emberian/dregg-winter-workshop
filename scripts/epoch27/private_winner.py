"""Leaks in selective readout and a one-round private refinement control.

Reads only the published counts and token IDs. The XOR retrieval test uses
synthetic open weights. See docs/notes/private-winner.md for assumptions.
"""

import json
import math
import random
import struct
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from secrets import randbits

DOC = Path(__file__).resolve().parents[2] / "docs/notes"


def leakage():
    raw = json.loads((DOC / "epoch27-refine.json").read_text())
    grouped = json.loads((DOC / "epoch27-head-certificate.json").read_text())
    exact = json.loads((DOC / "epoch27-teacher-exact.json").read_text())
    widths = [r["group_size"] for r in grouped["results"]]
    assert widths == [8, 16, 32, 64]
    direct = raw["counts_by_arm"][0]
    assert direct["bits"] == 8 and not direct["dither"] and not direct["uniform_bound"]
    tokens = [r["serial"] for r in exact["records"]]
    assert len(tokens) == 3 and all(len(t) == 24 and t[0] == 271 for t in tokens)
    assert tokens[0][:2] == tokens[1][:2]
    for name, counts in [
        ("8bit", direct["counts"]),
        *(
            (str(w), r["rows_opened_including_winner"])
            for w, r in zip(widths, grouped["results"], strict=True)
        ),
    ]:
        assert len(counts) == 72
        k = next(
            i
            for i in range(1, 25)
            if len({tuple(counts[j : j + i]) for j in (0, 24, 48)}) == 3
        )
        print(
            f"arm={name} first_counts={counts[::24]} second_counts={counts[1::24]} "
            f"unique_prefix_draws={k} singleton_counts={counts.count(1)} max={max(counts)}"
        )
        if name == "8bit":
            assert max(counts) == 3 and counts.count(1) == 61
        if name == "32":
            assert k == 1
    return raw["vocab"]


def cost(n, d, slots, rows):
    # Packed little-endian selector bits, signed byte coefficients,
    # one FP32 column scale per row, one Merkle path per bucket.
    buckets = (n + rows - 1) // rows
    query = (buckets + 7) // 8
    answer = rows * (d + 4) + 32 * (buckets - 1).bit_length()
    return {
        "rows_per_bucket": rows,
        "buckets": buckets,
        "query_bytes": slots * query,
        "response_bytes": slots * answer,
        "online_bytes": slots * (query + answer),
        "packed_client_stock": slots * (query + answer),
        "scan_bytes_before_XOR": buckets * answer,
    }


def correlations():
    # Group-energy exposure with a controlled chosen-hidden-row oracle.
    # Paired rows +w,-w make the global mean zero. Each query has the
    # required saturated coordinate x[0]=511, with h=floor(x/4).
    row = [2, -4, 7, 1, 0, -2, 3]

    def energy(x):
        s = sum(a * (b // 4) for a, b in zip(row, x, strict=True))
        return 2 * s * s

    base = [511] + [0] * (len(row) - 1)
    s = math.isqrt(energy(base) // 2)
    found = [s // 127]
    for i in range(1, len(row)):
        x = base.copy()
        x[i] = 4
        pos = energy(x)
        x[i] = -4
        neg = energy(x)
        found.append((pos - neg) // (8 * s))
    assert found == row
    # Conversely, with public paired groups ±(e₀ ± eᵢ), 2*(k-1)
    # energies and a known saturated first coordinate reveal the high part.
    x = [511, 80, -120, 0, 127, -511, 509]
    high = [v // 4 for v in x]
    recovered = [127]
    for v in high[1:]:
        pos, neg = 2 * (127 + v) ** 2, 2 * (127 - v) ** 2
        recovered.append((pos - neg) // (8 * 127))
    assert recovered == high
    print(
        f"paired_group_recovered_up_to_sign=true chosen_hidden_rows={2 * len(row) - 1}"
    )


D = 8
M = 3
SLOTS = 3
RECORD = struct.Struct(f"<{D}bf")
DOMAIN = b"epoch27/private-winner/v1"


def leaf(i, payload):
    return sha256(DOMAIN + b"leaf" + i.to_bytes(8, "little") + payload).digest()


def branch(a, b):
    return sha256(DOMAIN + b"node" + a + b).digest()


def database(weights):
    n = (len(weights) + M - 1) // M
    assert n >= 2
    weights = weights + [[0] * D] * (M * n - len(weights))
    chunks = [
        b"".join(RECORD.pack(*w, 1.0) for w in weights[i : i + M])
        for i in range(0, len(weights), M)
    ]
    levels = [[leaf(i, p) for i, p in enumerate(chunks)]]
    levels[0].extend(leaf(i, b"") for i in range(n, 1 << (n - 1).bit_length()))
    while len(levels[-1]) > 1:
        last = levels[-1]
        levels.append([branch(last[i], last[i + 1]) for i in range(0, len(last), 2)])
    rows = [
        payload + b"".join(level[(i >> j) ^ 1] for j, level in enumerate(levels[:-1]))
        for i, payload in enumerate(chunks)
    ]
    return rows, levels[-1][0]


def open_row(root, buckets, index, record):
    depth = (buckets - 1).bit_length()
    if not 0 <= index < M * buckets or len(record) != M * RECORD.size + 32 * depth:
        raise ValueError("bad opening shape")
    bucket, offset = divmod(index, M)
    data = record[: M * RECORD.size]
    digest = leaf(bucket, data)
    for j in range(depth):
        start = M * RECORD.size + j * 32
        other = record[start : start + 32]
        digest = branch(other, digest) if (bucket >> j) & 1 else branch(digest, other)
    if digest != root:
        raise ValueError("bad opening")
    *w, scale = RECORD.unpack_from(data, offset * RECORD.size)
    if scale != 1.0:
        raise ValueError("unit-scale fixture only")
    return w


def scan(rows, selector):
    # The untrusted server sees one uniformly masked bit vector. Scan cost
    # remains linear. Timing on this toy Python loop is not a privacy claim.
    word = 0
    if isinstance(selector, bytes):
        assert len(selector) == (len(rows) + 7) // 8
        selector = int.from_bytes(selector, "little")
    for i, row in enumerate(rows):
        if selector >> i & 1:
            word ^= int.from_bytes(row, "little")
    return word.to_bytes(len(rows[0]), "little")


@dataclass
class Stock:
    pad: int
    correction: bytes
    spent: bool = False

    def consume(self, bucket):
        if self.spent:
            raise ValueError("already consumed")
        self.spent = True
        return self.pad ^ (1 << bucket)


def prepare(rows):
    # Local trusted preprocessing has the whole public head. The server
    # must not know the pad or its correction. Never reuse either.
    masks = [randbits(len(rows)) for _ in range(SLOTS)]
    return [Stock(m, scan(rows, m)) for m in masks]


def score(w, x):
    return sum(a * b for a, b in zip(w, x, strict=True))


def bounds(weights, x):
    # In protocol use these are authenticated premises from the
    # deterministic coarse head. The fixture computes them independently.
    high = [v // 4 for v in x]
    return [4 * score(w, high) + 3 * sum(max(v, 0) for v in w) for w in weights]


def decide(root, upper, x, slots, server):
    # Choose exactly the highest K upper bounds, independent of any
    # provisionally claimed answer. Never prune by score alone on ties.
    order = sorted(range(len(upper)), key=lambda i: (-upper[i], i))
    ids = order[:SLOTS]
    buckets = (len(upper) + M - 1) // M
    queries = [
        slot.consume(i // M).to_bytes((buckets + 7) // 8, "little")
        for slot, i in zip(slots, ids, strict=True)
    ]
    replies = [server(q) for q in queries]
    scores = []
    for i, r, s in zip(ids, replies, slots, strict=True):
        bucket = bytes(a ^ b for a, b in zip(r, s.correction, strict=True))
        w = open_row(root, buckets, i, bucket)
        scores.append((score(w, x), -i))
    best = max(scores)
    if len(order) > SLOTS:
        first = order[SLOTS]
        if (upper[first], -first) > best:
            return None
    return -best[1]


def test():
    rng = random.Random(88)
    weights = [[rng.randrange(-8, 9) for _ in range(D)] for _ in range(32)]
    rows, root = database(weights)

    def serve(q):
        return scan(rows, q)

    decisions = Counter()
    for radius in (511, 2) * 128:
        x = [rng.randrange(-radius, radius + 1) for _ in range(D)]
        upper = bounds(weights, x)
        exact = [score(w, x) for w in weights]
        winner = max(range(len(weights)), key=lambda i: (exact[i], -i))
        required = 1 + sum(
            (u, -i) > (exact[winner], -winner)
            for i, u in enumerate(upper)
            if i != winner
        )
        y = decide(root, upper, x, prepare(rows), serve)
        assert (y is not None) == (required <= SLOTS)
        assert y is None or y == winner
        decisions["unresolved" if y is None else "certified"] += 1

    assert decisions["certified"] and decisions["unresolved"]
    # One secret low bit changes the *adaptive* count, despite identical
    # high input, all identical score bounds and the same true winner.
    w = [[1, 90] + [0] * (D - 2), [1, 2] + [0] * (D - 2)] + [[0] * D] * 4
    requests = []
    counts = []
    for low in (0, 1):
        x = [511, low] + [0] * (D - 2)
        u = bounds(w, x)
        assert score(w[0], x) >= score(w[1], x)
        counts.append(1 + sum(q > score(w[0], x) for q in u[1:]))
        requests.append(sorted(range(len(u)), key=lambda i: (-u[i], i))[:SLOTS])
    assert counts == [2, 1] and requests[0] == requests[1]
    print(
        f"same_high_same_winner_adaptive_counts={counts} nonadaptive_ids={requests[0]}"
    )
    # Deliberate ambiguity. Make three rows attractive only because of
    # missing low bits. Truncating to the best three would lose row 3.
    x = [511, 4, 0, 0, 0, 0, 0, 0]
    a = [[0, 0, 8, 0, 0, 0, 0, 0]] * 3 + [[0, 1, 0, 0, 0, 0, 0, 0]] + [[0] * D] * 4
    db, pin = database(a)
    assert max(range(len(a)), key=lambda i: score(a[i], x)) == 3
    assert decide(pin, bounds(a, x), x, prepare(db), lambda q: scan(db, q)) is None
    # The same bucket can appear repeatedly. Independent masks hide
    # equality. Reusing a mask instead exposes the pair of touched indices.
    for j in range(len(db)):
        assert Counter(mask ^ (1 << j) for mask in range(1 << len(db))) == Counter(
            range(1 << len(db))
        )
    r = randbits(len(db))
    assert ((r ^ 1) ^ (r ^ 2)) == 3
    stock = prepare(rows)
    stock[0].consume(0)
    try:
        stock[0].consume(1)
    except ValueError:
        pass
    else:
        raise AssertionError("reused")
    # The full set of queries goes out before any reply is interpreted.
    called = []
    upper = bounds(weights, x)

    def changed(q):
        called.append(q)
        y = scan(rows, q)
        return bytes([y[0] ^ 1]) + y[1:]

    try:
        decide(root, upper, x, prepare(rows), changed)
    except ValueError:
        assert len(called) == SLOTS
    else:
        raise AssertionError("accepted modified bucket")
    print(
        f"toy_decisions={dict(decisions)} overflow=unresolved corrupt=reject reuse=reject"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    n = leakage()
    correlations()
    test()
    # At least the payload below. The one-round version consumes all three
    # hints irrespective of duplicate buckets or early winners.
    print(
        min(
            (cost(n, 5120, SLOTS, m) for m in range(1, 17)),
            key=lambda c: c["online_bytes"],
        )
    )
