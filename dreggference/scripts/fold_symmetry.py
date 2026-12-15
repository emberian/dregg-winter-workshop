"""Small exact checks for docs/notes/fold-symmetry.md. No cryptographic replay."""
from fractions import Fraction
from itertools import combinations, product


def span(basis):
    space = frozenset({0})
    for v in basis:
        space |= {x ^ v for x in space}
    return space


def toy():
    # Two rows, three columns over F2. Test every observable subspace W.
    # A successful minimum-size W must work at both Boolean row selectors.
    # At a non-Boolean selector over F4 its dimension is dim(U0 intersect U1).
    for d, count in [(1, 7), (2, 7)]:
        spaces = {span(b) for b in combinations(range(1, 64), 2*d)}
        good = 0
        for w in spaces:
            if len(w) < 1 << (2*d):
                continue
            u = [{x for x in range(8) if (x << offset) in w} for offset in (0, 3)]
            if min(map(len, u)) < 1 << d:
                continue
            assert w == {x | y << 3 for x, y in product(*u)}
            if len(u[0] & u[1]) == 1 << d:
                assert u[0] == u[1]
                good += 1
        assert good == count
        print(f"toy dimension {d}: {good} common column spaces")


def costs(bits, height, draws=56):
    rows = 1 << bits
    width = 32 * 456 // rows
    occupied = [n * (1 - Fraction(n - 1, n)**draws)
                for n in (1 << i for i in range(height + 1))]
    auth = 48 * sum(2*a - b for a, b in zip(occupied, occupied[1:]))
    leaves = 8 * (rows - 5) * occupied[-1]
    terminal = 40 * width
    fixed = 21672 + 4760 + 80 * (bits - 5)
    slack = (5376 - rows * draws - 5 * (width - draws)
             - (320 + 10 * bits - 5))
    return [round(x) for x in (auth, leaves, terminal, fixed,
                               auth + leaves + terminal + fixed, slack)]


if __name__ == "__main__":
    toy()
    print("paths leaves terminal fixed total slack")
    for bits, height in [(5, 18), (6, 17)]:
        print(*costs(bits, height))
    assert 48 * (56 - 36) == 960
    assert 8 * 228 + 32 * 63 + 24 * 64 == 5376
    assert 32 * (228 - 63) + 24 * (228 - 64) == 9216
