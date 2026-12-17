"""Causal error budgets and exact sign-prefix certificates on archived 27B rows."""
import argparse
import csv
import hashlib
import json
import struct
from collections import Counter
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

FIXTURE = Path(__file__).with_suffix(".json")
NOTES = Path(__file__).resolve().parents[3] / "docs/notes"
PINS = [
    "77814acb2e6858cb9557847fb3739ec07189bd7d6b7e38ead02d5f3e1d01e0af",
    "a683d71097081f8bad237c3fd5f5d85723c98700b45526867c1287b7c3fbe870",
]
H = 256 * 127
UNIT = 10**10


def extract(v1, v2, static, oracle):
    """From the two --features outputs and the entropy_head.rs tables."""
    data = {}
    for seed, path in enumerate((v1, v2), 1):
        raw = path.read_bytes()
        if hashlib.sha256(raw).hexdigest() != PINS[seed - 1]:
            raise ValueError("wrong public replay file")
        decisions = []
        for record in struct.iter_unpack("<128b129I", raw):
            ids = record[128:256]
            assert len(set(ids)) == 128
            decisions.append([record[-1], ids.index(record[-1]), *record[:128]])
        data[f"v{seed}_id_rank_features"] = decisions
    # Match all five arms by row. The zero-temperature rows are the actual
    # greedy prefixes. Positive-temperature alternatives have no feedback.
    tables = {}
    for source in (static, oracle):
        with source.open() as stream:
            for r in csv.DictReader(stream):
                if int(r["q16"]):
                    continue
                arm = tables.setdefault(r["arm"], [])
                assert len(arm) == int(r["row"]) and r["clean"] == r["winner"]
                arm.append([int(r["clean"]), int(UNIT * Decimal(r["clean_gap"]))])
    assert len(tables) == 5 and all(t == tables["static"] for t in tables.values())
    data["greedy_id_gap_times_1e10"] = tables["static"]
    return data


def encode(data):
    # One numerical record per line, no vocabulary lists, logits or raw engine state.
    return "{\n" + ",\n".join(
        f'  "{k}": [\n    ' + ",\n    ".join(
            json.dumps(row, separators=(",", ":")) for row in rows
        ) + "\n  ]" for k, rows in data.items()
    ) + "\n}\n"


@dataclass
class Decision:
    selected: int
    rank: int
    u: tuple

    def __post_init__(self):
        assert len(self.u) == 128 and self.u[0] == 127 and min(self.u) >= -128
        assert all(a >= b for a, b in zip(self.u, self.u[1:]))
        assert 0 <= self.rank < 128
        # This bound covers both the real fixed point and all finite iterates.
        self.cap = [H] * 129
        self.suffix = [0] * 129
        for j in reversed(range(128)):
            self.cap[j] = max(0, 128*self.u[j] + (self.cap[j+1]+1)//2)
            self.suffix[j] = max(self.cap[j], self.suffix[j+1])

    def literal(self, signs):
        def drive(x):
            return [max(0, 256*v + s*t)
                    for v, s, t in zip(self.u, signs, x[1:] + x[:1], strict=True)]
        y = [0]*128
        for _ in range(15):
            y = [v//2 for v in drive(y)]
        residuals = [2*t-v for t, v in zip(y, drive(y))]
        assert min(residuals) >= -2 and max(residuals) <= 1
        radius = max(map(abs, residuals))
        first, second = sorted(y, reverse=True)[:2]
        return y.index(first), first-second, radius

    def solver(self, signs):
        rank, gap, radius = self.literal(signs)
        assert rank == self.rank and gap > 2*radius
        return gap, radius

    def endpoint(self, signs, z):
        # k = len(signs)+1. z is the *signed* incoming scalar at rank k-1.
        # All scores have denominator 2^k, and are computed without rounding.
        k = len(signs)+1
        values = [0]*k
        v = z << k
        for i in reversed(range(k)):
            if i < k-1:
                v *= signs[i]
            v = max(0, ((256*self.u[i] << k) + v) // 2)
            values[i] = v
        return values

    def check(self, signs, independent=False):
        """+1 forces this strict winner, -1 excludes it, zero needs subdivision."""
        k = len(signs)+1
        w = self.rank
        if 3*self.cap[w] < H:
            return -1
        if w >= k:
            return 0
        low = self.endpoint(signs, -self.cap[k])
        high = self.endpoint(signs, self.cap[k])
        if 3*max(low[w], high[w]) < H << k:
            return -1
        forced = (3*self.suffix[k] < H or
                  min(low[w], high[w]) > self.suffix[k] << k)
        for i in range(k):
            if i == w:
                continue
            if independent:
                worst = min(low[w], high[w]) - max(low[i], high[i])
                best = max(low[w], high[w]) - min(low[i], high[i])
            else:
                a, b = low[w] - low[i], high[w] - high[i]
                worst, best = min(a, b), max(a, b)
            if best <= 0:
                return -1
            forced &= worst > 0
        return int(forced)

    def finite_accepts(self, signs):
        """Sufficient for the original 15-step solver including its abort rule."""
        k = len(signs)+1
        if self.rank >= k:
            return False
        # Interval propagation through time on the known ranks, respecting
        # every floor. The last retained rank receives the unknown signed tail.
        low = high = [0]*k
        for t in range(15):
            b = self.cap[k] if t else 0
            a = [(x, y) if s > 0 else (-y, -x)
                 for s, x, y in zip(signs, low[1:], high[1:], strict=True)] + [(-b, b)]
            low = [max(0, 128*u + l//2) for u, (l, _) in zip(self.u, a)]
            high = [max(0, 128*u + h//2) for u, (_, h) in zip(self.u, a)]
        w = self.rank
        rival = max(high[:w] + high[w+1:] + [self.suffix[k]])
        if low[w] > rival + 4:
            return True
        # An exact vector with all omitted ranks zero and vanishing residual.
        if self.suffix[k] or low != high or low[w] <= rival:
            return False
        y = low + [0]*(128-k)
        for i, u in enumerate(self.u):
            b = y[(i+1) % 128]
            options = (signs[i],) if i < k-1 else (-1, 1)
            if any(2*y[i] != max(0, 256*u + s*b) for s in options):
                return False
        return True


def classify(rows, limit=32):
    """A cover by disjoint prefix cases. Never infer acceptance from timeout."""
    cases, rejected, pending = [], [], []
    work = [((), rows)]
    tests = 0
    while work:
        signs, active = work.pop()
        remaining = []
        for row in active:
            verdict = row.check(signs)
            tests += 1
            if verdict < 0:
                rejected.append(signs)
                break
            if not verdict:
                remaining.append(row)
        else:
            if not remaining:
                cases.append(signs)
            elif len(signs) == limit:
                pending.append(signs)
            else:
                work.extend((signs+(s,), remaining) for s in (-1, 1))
    assert sum(1 << (128-len(s)) for s in cases+rejected+pending) == 1 << 128
    return cases, rejected, pending, tests


def evaluate(seed, rows):
    signs = tuple(2*(hashlib.sha256(f"syndropil-v{seed}-{j}".encode()).digest()[0]&1)-1
                  for j in range(128))
    stats = [r.solver(signs) for r in rows]
    assert len(rows) == 64
    print(f"v{seed}: min gap {min(stats)[0]}, radii {Counter(r for g, r in stats)}")
    for independent in (False, True):
        costs = [next(k for k in range(33) if r.check(signs[:k], independent) == 1)
                 for r in rows]
        print("independent" if independent else "paired", "max", max(costs),
              "sum", sum(costs), "peak rows", [i for i, k in enumerate(costs)
                                               if k == max(costs)])
    cases, rejected, pending, tests = classify(rows)
    assert not pending and sum(signs[:len(s)] == s for s in cases) == 1
    nodes = len(cases)+len(rejected)-1
    print("accepted lengths", sorted(map(len, cases)), "internal nodes", nodes,
          "row checks", tests, "fraction", sum(Fraction(1, 1 << len(s)) for s in cases))
    print("finite interval exceptions by prefix length",
          [(len(s), [i for i, r in enumerate(rows) if not r.finite_accepts(s)]) for s in cases])
    return signs, cases


def finite_cases(r, prefix):
    """Exact decisions when interval propagation cannot settle the stop test."""
    import numpy as np
    # A sign on a permanently zero output or zero successor has no effect.
    free = [i for i in range(len(prefix), 128) if r.cap[i] and r.cap[(i+1) % 128]]
    if len(free) > 16:
        raise ValueError("unresolved finite cutoff exceeds the enumeration budget")
    outcomes = []
    base = 256*np.asarray(r.u, dtype=np.int32)[:, None]
    caps = np.asarray(r.cap[:128], dtype=np.int32)[:, None]
    n = 1 << len(free)
    for start in range(0, n, 1024):
        code = np.arange(start, min(n, start+1024), dtype=np.int32)
        signs = np.ones((128, len(code)), dtype=np.int32)
        signs[:len(prefix)] = np.asarray(prefix)[:, None]
        for bit, slot in enumerate(reversed(free)):
            signs[slot] = 2*((code >> bit) & 1)-1
        x = np.zeros_like(signs)
        for _ in range(15):
            x = np.maximum(0, base + signs*np.roll(x, -1, axis=0))//2
            assert (x <= caps).all()
        residual = 2*x - np.maximum(0, base + signs*np.roll(x, -1, axis=0))
        assert residual.min() >= -2 and residual.max() <= 1
        radius = np.max(np.abs(residual), axis=0)
        winner = x[r.rank].copy()
        x[r.rank] = 0
        gap = winner-np.max(x, axis=0)
        outcomes.extend((gap > 2*radius).astype(int).tolist())
    return free, outcomes


def finite_cover(rows, cases):
    # Shared ordered binary decision diagram. 0 and 1 are the two constants.
    dag = {}

    def node(i, a, b):
        return a if a == b else dag.setdefault((i, a, b), 2+len(dag))

    branches = {}
    for signs in cases:
        uncertain = [j for j, row in enumerate(rows) if not row.finite_accepts(signs)]
        if not uncertain:
            branches[signs] = 1
            continue
        # If there were several undecided rows we would have to correlate
        # their signs. Each ambiguous public prefix here has exactly one.
        assert len(uncertain) == 1
        j = uncertain[0]
        free, bits = finite_cases(rows[j], signs)
        print(f"finite: depth {len(signs)} row {j} passes {sum(bits)}/{len(bits)}")
        for i in reversed(free):
            bits = [node(i, a, b) for a, b in zip(bits[::2], bits[1::2], strict=True)]
        assert len(bits) == 1
        branches[signs] = bits[0]

    def compile_tree(p):
        if p in branches:
            return branches[p]
        if not any(s[:len(p)] == p for s in branches):
            return 0
        return node(len(p), compile_tree(p+(-1,)), compile_tree(p+(1,)))

    root = compile_tree(())
    fractions = [Fraction(0), Fraction(1)]
    for (i, a, b), n in dag.items():
        assert n == len(fractions)
        fractions.append((fractions[a]+fractions[b])/2)
    print("finite: nodes", len(dag), "tested sign indices", sorted({i for i, a, b in dag}),
          "fraction", fractions[root])
    return [None, None] + list(dag), root


def follow(dag, root, signs):
    while root > 1:
        i, a, b = dag[root]
        root = a if signs[i] == -1 else b
    return root


def bridge(margins, energy):
    """Greedy minimum exact anchors with and without active future endpoints."""
    n = len(margins)
    # t is 1-based. A closed interval has a known zero centered error at b.
    def safe(a, b):
        for t in range(a+1, b if b is not None else n+1):
            resistance = Fraction((t-a)*(b-t), b-a) if b is not None else t-a
            if margins[t-1]**2 <= 2*energy*resistance:
                return False
        return True

    forward = []
    for t, margin in enumerate(margins, 1):
        if margin**2 <= 2*energy*(t-(forward[-1] if forward else 0)):
            forward.append(t)
    both, a = [], 0
    while not safe(a, None):
        a = next(b for b in range(n, a, -1) if safe(a, b))
        both.append(a)
    # Independently minimize over every possible next bridge or open end.
    dp = [0]*(n+1)
    for a in reversed(range(n)):
        if not safe(a, None):
            dp[a] = 1+min(dp[b] for b in range(a+1, n+1) if safe(a, b))
    assert len(both) == dp[0] <= len(forward)
    return forward, both


def bridges(data):
    rows = data["greedy_id_gap_times_1e10"]
    source = json.loads((NOTES/"epoch27-teacher-exact.json").read_text())
    assert [i for i, _ in rows] == [i for r in source["records"] for i in r["serial"]]
    # Decimal lower bounds at least 1e-10 below the printed upper grid point.
    margins = [Fraction(g-1, UNIT) for _, g in rows]
    assert min(margins) > 0
    menu = json.loads((FIXTURE.parents[1]/"decision_menu.json").read_text())
    for row in menu["budgets"]:
        d = Fraction(row["budget_logits"])
        assert all(abs(m-d) > Fraction(2, UNIT) for m in margins)
        assert sum(m < d for m in margins) == row["draws_with_challenger"]
    for energy in map(Fraction, ("1/256", "1/64", "1/16", "1/4", "1", "4", "16")):
        result = [bridge(margins[i:i+24], energy) for i in (0, 24, 48)]
        print(f"E {energy}: forward {sum(len(x) for x, y in result)}, "
              f"bridge {sum(len(y) for x, y in result)}, anchors {[y for x, y in result]}")
    # A matching three-step example. An error slope on the deciding pair
    # changes direction at t=1 and reaches the zero endpoint at t=3.
    trace = [0, 2, 1, 0]
    spent = 2*sum((a-b)**2 for a, b in zip(trace, trace[1:]))
    assert 4**2 == 2*spent*Fraction(2, 3)
    # A matched decision cannot reset the error. Both errors on this
    # two-token example are (-1,1). The second increment is exactly zero.
    exact = [(3, 0), (1, 0)]
    candidate = [(x-1, y+1) for x, y in exact]
    delta = [(x-a, y-b) for (x, y), (a, b) in zip(candidate, exact)]
    assert delta[0] == delta[1]
    assert all(x > y for x, y in exact)
    assert [x > y for x, y in candidate] == [True, False]


def native_controls():
    native = json.loads((NOTES/"epoch27-vulkan-varied.json").read_text())
    # The printed score pairs are rounded, so these are diagnostic estimates.
    mismatches, total = [], 0
    for record in native["records"]:
        serial, replay = record["serial"], record["teacher_forced_given_serial_prefix"]
        total += len(serial)
        bad = [j for j, (a, b) in enumerate(zip(serial, replay, strict=True)) if a != b]
        if not bad:
            continue
        assert bad == [record["first_mismatch"]]
        a, b = record["serial_at_serial_batch"]
        c, d = record["batch_at_serial_batch"]
        assert a > b and d > c
        drift = (a-b) - (c-d)
        t = bad[0]+1
        mismatches.append((record["index"], t, round(drift, 8), drift**2/(2*t)))
    print("native mismatches among", total, "teacher-forced rows", mismatches)
    assert len(mismatches) == 2 and total == 288


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", type=Path, nargs=4, metavar=("V1", "V2", "STATIC", "ORACLE"))
    args = parser.parse_args()
    data = json.loads(FIXTURE.read_text())
    if args.compare:
        assert encode(extract(*args.compare)) == FIXTURE.read_text()
        print("Raw archives matched the checked-in numerical subset.")
    bridges(data)
    native_controls()
    for seed in (1, 2):
        rows = [Decision(i, rank, tuple(u)) for i, rank, *u in data[f"v{seed}_id_rank_features"]]
        signs, cases = evaluate(seed, rows)
        dag, root = finite_cover(rows, cases)
        assert follow(dag, root, signs) == 1
        # A whole cylinder of signs, including every completion of the
        # published test prefix, is accepted by both contracts.
        prefix = signs[:(8 if seed == 1 else 14)]
        assert prefix in cases
        assert all(r.finite_accepts(prefix) for r in rows)
        # A one-sign mutation refutes the whole claimed response. Its first
        # incompatible prefix is enough, later rows need no counterfactual run.
        assert follow(dag, root, (-signs[0],)+signs[1:]) == 0
        for word in cases:
            for tail in (-1, 1):
                full = word + (tail,)*(128-len(word))
                assert all(row.check(full[:len(word)]) == 1 for row in rows)
                direct = [row.literal(full) for row in rows]
                passed = all(w == row.rank and gap > 2*radius
                             for row, (w, gap, radius) in zip(rows, direct))
                assert follow(dag, root, full) == passed
        if seed == 2:
            # From bonsai-engine.md. The last token is not fed back, so
            # exactly the same inputs remain valid for this negative control.
            assert rows[-1].selected == 369 and rows[-1].rank == 0
            altered = Decision(9149, 1, rows[-1].u)
            assert altered.check(signs[:14]) < 0
            assert altered.literal(signs)[0] != altered.rank


if __name__ == "__main__":
    main()
