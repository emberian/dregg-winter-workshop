"""Conditional dimensions and exact QuarterRowBound arithmetic. No transcript replay."""
from collections import Counter
from fractions import Fraction
from math import log2
from quarter_distribution import shape_counts, percentile

N = 1 << 18


def layout():
    # row_lab::{table_index,shorten} and row_rank::is_uniform_row
    rows = [[((i ^ ((i & 3) << 3)) << 9) | ((j & 1) << 8) | (j >> 1)
             for j in range(512)] for i in range(32)]
    assert sorted(x for row in rows for x in row) == list(range(1 << 14))
    uniform = []
    kept = [*range(72), *range(128, 512)]
    for i, row in enumerate(rows):
        assert [j for j, x in enumerate(row) if not 36 <= x % 256 < 64] == kept
        assert all((x >= 48 * 256) == (row[0] >= 48 * 256) for x in row)
        if row[0] >= 48 * 256:
            uniform.append(i)
    assert len(uniform) == 8
    return uniform, len(kept)


def dimension(width, distinct):
    """K-dimensions assuming the executable rank predicates and nonzero final weight."""
    masks = 24 * 72 + 8 * width
    samples = 32 * distinct
    # Once all samples are fixed, only the projection kernel of evaluation remains.
    projection = 5 * (width - distinct)
    lanes_rounds = 320 + 5 * 10 - 5
    invisible = masks - samples - projection - lanes_rounds
    conditional = masks - invisible - (320 + 5 * 10)
    assert conditional == 5 * (width - 1) + 27 * distinct
    return invisible, conditional


def screen(degree, threshold, draws):
    """Reproduce the conditional envelope in QuarterRowBound.lean, varying D, A and q."""
    assert threshold**2 > N * degree
    m = 3
    while (2*m + 1)**2 * degree * N > (2*m * threshold)**2:
        m += 1
    size = N * (threshold - degree) // (threshold**2 - N * degree)
    exceptions = Fraction(5 * (2*m + 1)**3 * N**2, 3 * degree)
    eps = ((exceptions + 331 * size) / 2**320
           + Fraction(threshold - 1, N)**draws / 512)
    t = 2**64
    advantage = Fraction(1016071, 10**6) * (
        320 * (t + 65) * (t + 64) * eps + Fraction(6380 * t**3, 2**384))
    assert advantage < Fraction(1, 2**128)
    return m, size, -log2(advantage)


def prices(width, draws):
    # Original wire. The deterministic two-element omission saves another 80 B.
    counts = Counter()
    for (distinct, siblings), ways in shape_counts(18, draws).items():
        counts[21672 + 4760 + width * 40 + distinct * 216 + 48 * siblings] += ways
    assert sum(counts.values()) == N**draws
    return percentile(counts, 50), max(counts)


if __name__ == "__main__":
    uniform, width = layout()
    print("uniform physical rows", uniform, "retained", width)
    hidden, joint = dimension(width, 58)
    print("invisible K dimensions", hidden, "joint bytes", joint * 8)
    assert (hidden, joint * 8) == (1165, 30728)
    for d in range(59):
        assert dimension(width, d)[1] * 8 == 18200 + 216 * d
    print("degree threshold draws m list bits median maximum")
    for degree, a, q in [(511, 12000, 58), (511, 11623, 57), (455, 10973, 56)]:
        m, size, bits = screen(degree, a, q)
        print(degree, a, q, m, size, f"{bits:.4f}", *prices(width, q))
