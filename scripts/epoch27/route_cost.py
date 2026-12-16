"""Routed block accounting and a tiny exact field control. No weights or API needed.

Run python3 -B scripts/epoch27/route_cost.py. See docs/notes/route-cost.md.
Units are billions of scalar parameters in an idealized single projection pass.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product
from math import isclose


@dataclass(frozen=True)
class Bank:
    experts: int
    top: int
    common: float  # counted once per block
    unit: float  # one expert per routed layer, summed over layers

    @classmethod
    def scenario(cls, total, active, experts, top):
        if not 1 <= top < experts or not 0 < active <= total:
            raise ValueError("inconsistent dimensions")
        unit = (total - active) / (experts - top)
        common = active - top * unit
        if common < 0:
            raise ValueError("would require negative shared capacity")
        return cls(experts, top, common, unit)

    def support(self, tokens):
        """Per-layer min, independent uniform mean and max distinct IDs."""
        if tokens < 1:
            raise ValueError("need at least one position")
        e, k = self.experts, self.top
        return k, e * (1 - (1 - k / e) ** tokens), min(e, k * tokens)

    def scans(self, tokens):
        return tuple(self.common + u * self.unit for u in self.support(tokens))


def check_support():
    # All possible traces for each shape, including complete reuse and saturation.
    for e in range(2, 6):
        for k in range(1, e + 1):
            for t in range(1, 4):
                choices = list(combinations(range(e), k))
                counts = [len(set().union(*rows)) for rows in product(choices, repeat=t)]
                low, mean, high = Bank(e, k, 0, 1).support(t)
                assert (min(counts), max(counts)) == (low, high)
                assert isclose(sum(counts) / len(counts), mean)
    try:
        Bank.scenario(2400, 71, 256, 8)
    except ValueError:
        return
    raise AssertionError("inconsistent calibration accepted")


def check_fold():
    """One linear map per expert, one field input, two field outputs, F_5."""
    q = 5
    weights = [(1, 2), (3, 4), (2, 1), (4, 2)]
    routes = [(2, 0), (1, 2)]
    inputs = [1, 3]
    # The index of each record is its immutable (time, rank) position.
    source = [(t, rank, e, inputs[t]) for t, route in enumerate(routes)
              for rank, e in enumerate(route)]
    grouped = sorted(source, key=lambda row: row[2])
    assert Counter(source) == Counter(grouped)
    # A cross-time swap with unchanged expert histogram and correct input at each time.
    swapped = [(t, rank, (1 - e if e < 2 else e), x) for t, rank, e, x in grouped]
    assert Counter(row[2] for row in swapped) == Counter(row[2] for row in source)
    assert Counter(swapped) != Counter(source)

    def dot(a, b):
        return sum(x * y for x, y in zip(a, b, strict=True)) % q

    outputs = [[x * w % q for w in weights[e]] for _, _, e, x in source]
    # Opposite errors on two slots of token 0. A common per-token coin misses both.
    wrong = [y.copy() for y in outputs]
    wrong[0][0] += 1
    wrong[1][0] -= 1
    gates = (2, 4)  # unequal and sum to one in F5
    assert dot(gates, [y[0] for y in outputs[:2]]) != dot(gates, [y[0] for y in wrong[:2]])
    misses = tied_misses = 0
    trials = q ** (len(source) + 2)
    for v in product(range(q), repeat=2):
        projected = [dot(w, v) for w in weights]
        honest = [dot(y, v) for y in outputs]
        false = [dot(y, v) for y in wrong]
        for r in product(range(q), repeat=len(source)):
            # Fold by hidden expert ID but keep the challenge attached to its source.
            def rhs(coins):
                totals = [0] * len(weights)
                for t, rank, e, x in grouped:
                    totals[e] += coins[2 * t + rank] * x
                return dot(totals, projected)

            expected = rhs(r)
            assert dot(r, honest) == expected
            misses += dot(r, false) == expected
            tied = (r[0], r[0], r[2], r[2])
            tied_misses += dot(tied, false) == rhs(tied)
    assert tied_misses == trials
    assert misses * q**2 == trials * (2 * q - 1)
    print(f"F5 opposite errors accepted: token coins {tied_misses}/{trials}, "
          f"slot coins {misses}/{trials}")


def report():
    # Open sibling: three H x I (or transposed) projections per expert.
    # Include its single shared expert, exclude the rest of the model.
    unit = 40 * 3 * 2048 * 512 / 1e9
    banks = {
        "35B sibling, expert matrices only": Bank(256, 8, unit, unit),
        "hypothetical 2.4T backbone A": Bank.scenario(2400, 71, 512, 10),
        "hypothetical 2.4T backbone B": Bank.scenario(2400, 71, 1024, 8),
    }
    print("MODELED scans in billions. No measured trace or proof costs.")
    for label, bank in banks.items():
        print(f"\n{label} E={bank.experts} k={bank.top} common={bank.common:.4f}")
        print("tokens   separate   repeated    iid mean   fixed cap   separate/cap")
        active = bank.scans(1)[0]
        for t in (1, 8, 16, 32, 64, 128, 256):
            low, mean, high = bank.scans(t)
            separate = t * active
            print(f"{t:6} {separate:10.3f} {low:10.3f} {mean:11.3f} "
                  f"{high:11.3f} {separate / high:14.3f}")
    print("\nIf scanning the entire published backbone once per 64 positions,")
    print(f"{64*71/2400:.3f}x as many entries in 64 active passes. "
          f"Charging the extra full N-gram table too gives {64*71/(2400+328):.3f}x.")


if __name__ == "__main__":
    check_support()
    check_fold()
    report()
