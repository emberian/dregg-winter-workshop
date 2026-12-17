"""Price fixed public 27B counts. Exercise masking, lift and ties on small controls."""
import itertools
import json
import math
from pathlib import Path
import random

NOTES = Path(__file__).resolve().parents[3] / "docs" / "notes"
P = {24: 16777213, 26: 67108859, 27: 134217689, 28: 268435399, 31: 2147483647}


def centered(value, p):
    return (value + p // 2) % p - p // 2


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def reports():
    for p in P.values():
        assert all(p % d for d in range(2, math.isqrt(p) + 1))
    teacher = json.loads((NOTES / "epoch27-teacher-exact.json").read_text())
    data = json.loads((NOTES / "epoch27-refine.json").read_text())
    assert data["sha256"] == teacher["sha256"]["gguf"]
    assert [len(rec["serial"]) for rec in teacher["records"]] == [24] * 3
    assert data["vocab"] == 248320 and data["draws"] == 72
    for arm in data["counts_by_arm"]:
        if arm["uniform_bound"] or arm["dither"]:
            continue
        bits = arm["bits"]
        width = bits + 20
        bound = (1 << (bits - 1)) * 127 * 5120
        assert 2 * bound < P[width]
        counts = arm["counts"]
        assert len(counts) == 72 and sum(counts) == arm["refined_including_winner"]
        assert max(counts) == arm["max"]
        print("head", bits, "prime", P[width], "bound", bound,
              "packed B", (5120 + data["vocab"]) * width // 8,
              "by sequence", [sum(counts[i:i+24]) for i in range(0, 72, 24)],
              "total", sum(counts), "max", max(counts),
              "unresolved at K=19", sum(n > 19 for n in counts))
    # Only the measured extremum is public. It bounds *all* the measured dots.
    stats = (NOTES / "syndropil/scale-absorption.md").read_text()
    ref = json.loads((NOTES / "epoch27.json").read_text())["reference"]
    assert ref["transcript"] in stats and "35,094,528" in stats
    largest = 81_757_823
    assert f"largest |d| was {largest:,}" in stats
    assert centered(largest, P[28]) == largest
    alias = centered(largest, P[27])
    assert alias != largest and (largest - alias) % P[31] != 0
    assert 697_866_057 + P[28] // 2 < P[31]
    print("France 27-bit alias of +max", alias, "packed 28/31/32 B",
          [9 * (2_162_688 + 3_899_392) * bits // 8 for bits in (28, 31, 32)])


def control():
    # Two scaled rows with integer scores and unit scales. Deterministic test coins.
    rng = random.Random(197)
    p = P[26]
    rows = [(1, 3), (3, -2), (-2, 3)]
    probes = [[rng.randrange(p) for _ in rows] for _ in range(5)]
    images = [[dot(col, b) % p for col in zip(*rows)] for b in probes]
    changed = ties = tried = standard = tightened = 0
    for x in itertools.product(range(-25, 26), repeat=2):
        h = [u // 16 for u in x]
        r = [rng.randrange(p) for _ in x]
        correction = [dot(r, w) % p for w in rows]
        query = [(u + v) % p for u, v in zip(h, r)]
        reply = [dot(query, w) % p for w in rows]

        def valid(z):
            return (len(z) == len(rows) and all(0 <= u < p for u in z)
                    and all((dot(z, b) - dot(query, a)) % p == 0
                            for b, a in zip(probes, images)))

        assert valid(reply) and not valid(reply[:-1])
        assert not valid([(reply[0]+1) % p] + reply[1:])
        assert not valid([reply[0]+p] + reply[1:])
        coarse = [centered(u - v, p) for u, v in zip(reply, correction)]
        assert coarse == [dot(h, w) for w in rows]
        upper = [(16 * v + 15 * sum(max(0, t) for t in w), -j)
                 for j, (w, v) in enumerate(zip(rows, coarse))]
        exact = [(dot(x, w), -j) for j, w in enumerate(rows)]
        winner = max(exact)
        standard += 1 + sum(u > winner and u[1] != winner[1] for u in upper)
        energy = sum((2 * (v % 16) - 15) ** 2 for v in x)
        for j, w in enumerate(rows):
            bound = 16 * coarse[j] + (15 * sum(w) + math.isqrt(energy * dot(w, w))) // 2
            upper[j] = min(upper[j], (bound, -j))
        best = None
        count = 0
        for u in sorted(upper, reverse=True):
            if best is not None and u <= best:
                break
            key = (dot(x, rows[-u[1]]), u[1])
            best = key if best is None else max(key, best)
            count += 1
        tightened += count
        assert best == winner and all(a <= u for a, u in zip(exact, upper))
        assert count == 1 + sum(u > best and u[1] != best[1] for u in upper)
        ties += sum(a[0] == best[0] for a in exact) > 1
        changed += coarse.index(max(coarse)) != -best[1]
        tried += 1
    assert changed and ties and tightened < standard
    print("synthetic cases", tried, "coarse errors", changed, "ties", ties,
          "exact rows box/intersection", standard, tightened)


if __name__ == "__main__":
    reports()
    control()
