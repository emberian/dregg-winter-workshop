"""Clear finite oracle for a cooperative's paid archive schedule.

One real block per issue. A set bit in a bill pays that provider to store
one block. Both providers together observe the complete bill sequence.
"""
from collections import Counter
from itertools import product


def assignment(ballot, first):
    path = [first]
    for rotate in ballot:
        path.append(path[-1] ^ rotate)
    return tuple(path)


def compatible(bill, path):
    return all(mask & (1 << host) for mask, host in zip(bill, path))


def cost(bill):
    return sum(mask == 3 for mask in bill) + len(bill)


def dispatch(path, extra):
    # Pay both hosts for the last extra issues. The other host has a
    # separate maintenance block. Here we model only the resulting bills.
    return tuple(1 << host if i < len(path) - extra else 3
                 for i, host in enumerate(path))


def check(n):
    ballots = list(product((0, 1), repeat=n - 1))
    paths = {b: [assignment(b, first) for first in (0, 1)] for b in ballots}
    strongest_cover = Counter()
    for bill in product((1, 2, 3), repeat=n):
        possible = {b for b in ballots if any(compatible(bill, p) for p in paths[b])}
        strongest_cover[cost(bill)] = max(strongest_cover[cost(bill)], len(possible))

    for extra in range(n):
        # Equal weight on all ballots and on both initial placements.
        histories = Counter()
        labelled = Counter()
        for b, choices in paths.items():
            for p in choices:
                bill = dispatch(p, extra)
                assert compatible(bill, p) and cost(bill) == n + extra
                histories[bill, b] += 1
                labelled[(bill, p), b] += 1

        def posterior_sizes(observations):
            # Every observed bill includes a singleton first issue, hence
            # each compatible ballot has exactly one initial placement.
            assert set(observations.values()) == {1}
            return set(Counter(obs for obs, _ in observations).values())

        assert strongest_cover[n + extra] == 2 ** extra
        assert posterior_sizes(histories) == {2 ** extra}
        assert posterior_sizes(labelled) == {1}
        if n == 4:
            print(f"paid slots={n+extra} possible ballots per bill={2**extra} "
                  f"bits learned={n-1-extra} with real-block labels={n-1}")


if __name__ == "__main__":
    for length in range(2, 7):
        check(length)
