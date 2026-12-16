"""Exact synthetic observation experiment for a constant-price ladder.

Eight named traders have standing directions (+1 buy, -1 sell). Each of eight
successive windows admits five known traders on a rotating schedule. Every
eligible position trades one lot at price 1, with ample liquidity. A sole LP
starts each settlement period with known backing. Its exact terminal (X,Y)
payment gives its period's net flow. The observer gets all such payments,
e.g. successive LPs pool their receipts. No intra-period signal is assumed.

The secret here is the vector of directions, given the eligibility schedule.
Neither the schedule nor these priors describe measured market behavior.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb, prod


WINDOWS = tuple(tuple((t + i) % 8 for i in range(5)) for t in range(8))
EXAMPLE = (-1, -1, 1, -1, 1, -1, 1, 1)
WORLDS = tuple(product((-1, 1), repeat=8))


def flows(world, sizes=(1,) * 8):
    return tuple(sum(world[i] * sizes[i] for i in group) for group in WINDOWS)


def receipts(world, width):
    # At most 40 lots can move in either direction within a period.
    changes = flows(world)
    nets = (sum(changes[start:start + width])
            for start in range(0, len(changes), width))
    return tuple((40 - net, 40 + net) for net in nets)


def partition(width):
    classes = defaultdict(list)
    for world in WORLDS:
        classes[receipts(world, width)].append(world)
    return classes


def buy_probability(worlds, seat, weight=lambda w: 1):
    return Fraction(sum(weight(w) for w in worlds if w[seat] > 0),
                    sum(weight(w) for w in worlds))


def experiment():
    assert flows(EXAMPLE) == (-1, -1, 1, 1, 1, -1, 1, -1)
    print("period       period net flows               compatible   unique / 256")
    for label, width, count, unique in (
        ("two days", 8, 70, 2),
        ("one day", 4, 18, 8),
        ("half day", 2, 1, 176),
        ("one window", 1, 1, 256),
    ):
        classes = partition(width)
        observation = receipts(EXAMPLE, width)
        candidates = classes[observation]
        singles = sum(len(c) == 1 for c in classes.values())
        assert len(candidates) == count and singles == unique
        if width >= 4:
            assert all(buy_probability(candidates, i) == Fraction(1, 2)
                       for i in range(8))
        net = tuple(y - 40 for x, y in observation)
        print(f"{label:12} {str(net):32} {count:4}         {singles:4}")

    # All seats are eligible exactly five times. One terminal receipt gives
    # only the count of buyers. Exchangeability recovers a marginal of b / n.
    terminal = partition(8)
    for payment, candidates in terminal.items():
        _, y = payment[0]
        buys = ((y - 40) // 5 + 8) // 2
        assert len(candidates) == comb(8, buys)
        assert all(buy_probability(candidates, i) == Fraction(buys, 8)
                   for i in range(8))
    balanced = terminal[receipts(EXAMPLE, 8)]
    # Reveal the four sellers' directions. All remaining seats must buy.
    known = [i for i, direction in enumerate(EXAMPLE) if direction < 0]
    assert [w for w in balanced if all(w[i] < 0 for i in known)] == [EXAMPLE]
    # A prior favoring seat 2 buying by 9:1 survives the balanced receipt.
    assert buy_probability(balanced, 2, lambda w: 9 if w[2] > 0 else 1) == Fraction(9, 10)
    print("Balanced terminal receipt, seat 2 buy probability")
    print("  fair independent signs 1/2, four known sellers 1, biased prior 9/10")

    # Different contract. If the directions are independently redrawn per
    # window, even the full window transcript factors into eight choices.
    counts = [(net + 5) // 2 for net in flows(EXAMPLE)]
    assert prod(comb(5, b) for b in counts) == 10 ** 8
    assert max(Fraction(max(b, 5 - b), 5) for b in counts) == Fraction(3, 5)
    print("Independent signs per window, all eight receipts")
    print("  100000000 compatible histories, best single sign guess 3/5")

    # Larger backing for this control. Distinct known sizes can encode every
    # sign in a single terminal receipt, despite equal exposure and one price.
    sizes = tuple(2 ** i for i in range(8))
    assert len({sum(flows(w, sizes)) for w in WORLDS}) == len(WORLDS)
    print("Powers-of-two lot sizes, one terminal receipt, 256 unique vectors")


if __name__ == "__main__":
    experiment()
