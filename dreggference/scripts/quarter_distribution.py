"""Exact Quarter proof size counts under independent uniform draws (17 or 18 bits).

Model one draw sequence with replacement, before any selection for short proofs.
This counts query shapes, without assuming every shape has a Fiat–Shamir preimage.
"""
from collections import Counter
from math import comb, log2


def shape_counts(height, queries):
    """Count ordered draws by (distinct leaves, missing siblings) in a binary tree."""
    if height < 0 or queries < 1:
        raise ValueError("Expected nonnegative height and positive query count")
    # Each occupied parent has one or two occupied children. Choose the
    # doubles, then choose left/right for each single, adding one sibling.
    transitions = {
        k: [(k + doubles, k - doubles, comb(k, doubles) << (k - doubles))
            for doubles in range(min(k, queries - k) + 1)]
        for k in range(1, queries + 1)
    }
    sets = Counter({(1, 0): 1})
    for _ in range(height):
        children = Counter()
        for (k, siblings), count in sets.items():
            for occupied, extra, ways in transitions[k]:
                children[occupied, siblings + extra] += count * ways
        sets = children

    # For each fixed d-leaf set, count surjections onto it. The final
    # draw either repeats a leaf or supplies the only copy of that leaf.
    onto = [1] + [0] * queries
    for _ in range(queries):
        onto = [0] + [d * (onto[d] + onto[d-1]) for d in range(1, queries + 1)]
    return {(d, s): count * onto[d] for (d, s), count in sets.items()}


def proof_bytes(distinct, siblings):
    # See opening_budget.fixture_parts for the wire layout.
    return 21_672 + 16_240 + 59 * 8 * distinct + 48 * siblings


def row_bytes(distinct, siblings):
    # Five row rounds, 456 transmitted projection words, 27 base words per sample.
    return 21_672 + 4_760 + 456 * 40 + 27 * 8 * distinct + 48 * siblings


def quarter_counts(height=17, size=proof_bytes, draws=58):
    counts = Counter()
    for (d, s), count in shape_counts(height, draws).items():
        counts[size(d, s)] += count
    return counts


def percentile(counts, percent):
    """Smallest size at which the cumulative fraction reaches percent / 100."""
    target = percent * sum(counts.values())
    cumulative = 0
    for size, count in sorted(counts.items()):
        cumulative += count
        if 100 * cumulative >= target:
            return size
    raise ValueError("Percentile out of range or empty distribution")


def report(label, counts, draws=58):
    total = sum(counts.values())
    mean = sum(size * n for size, n in counts.items()) / total
    print(f"{label} proof bytes for {draws} independent uniform draws with replacement")
    print(f"Range {min(counts):,} to {max(counts):,} B, mean {mean:,.3f} B")
    for p in (1, 50, 99):
        print(f"p{p:02d}  {percentile(counts, p):,} B")
    for limit in (80_000, 90_000):
        prob = sum(n for size, n in counts.items() if size < limit) / total
        print(f"Pr(size < {limit:,} B) = {prob:.9g}" + (f" (about 2^{log2(prob):.2f})" if 0 < prob < 0.5 else ""))


if __name__ == "__main__":
    report("JSPQ", quarter_counts())
    report("Row values", quarter_counts(18, row_bytes))
    report("Row coefficients", quarter_counts(18, row_bytes, 56), 56)
