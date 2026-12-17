"""Finite debugger sketch. Each database is one trusted, single-ticket issuer."""

import sqlite3
from contextlib import closing
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory


MENU = ("AB", "BC", "CD")


def rehearse(edge):
    """Public worlds, with a shared hidden coin. No handle to the live issuer."""
    return tuple(next(x for x in edge if x in color) for color in ("AC", "BD"))


def odds(edges, wanted):
    rows = [rehearse(e) for e in edges]
    ordinary = max(Fraction(sum(x in wanted for x in row), 2) for row in rows)
    preview = Fraction(sum(any(x in wanted for x in world) for world in zip(*rows)), 2)
    return ordinary, preview


def first_witness(wanted):
    for size in range(1, len(MENU) + 1):
        for edges in combinations(MENU, size):
            before, after = odds(edges, wanted)
            if after > before:
                return edges, before, after
    return None


def issue(path, secret):
    with closing(sqlite3.connect(path)) as db, db:
        db.execute("CREATE TABLE ticket (coin INTEGER, choice TEXT, answer TEXT)")
        db.execute("INSERT INTO ticket VALUES (?, NULL, NULL)", (secret,))


def choose(path, edge, lose_reply=False):
    """The issuer owns path and binds the ticket across all client snapshots."""
    if edge not in MENU:
        raise ValueError(edge)
    with closing(sqlite3.connect(path)) as db, db:
        db.execute("BEGIN IMMEDIATE")
        coin, chosen, answer = db.execute("SELECT * FROM ticket").fetchone()
        if chosen is None:
            answer = rehearse(edge)[coin]
            db.execute("UPDATE ticket SET choice = ?, answer = ?", (edge, answer))
        elif chosen != edge:
            return "bound elsewhere"
    # The issuer has committed and closed its connection before releasing anything.
    return "unknown" if lose_reply else answer


def main():
    for x in "ABCD":
        assert first_witness(x) is None
    edges, before, after = first_witness("AD")
    assert edges == ("AB", "CD") and (before, after) == (Fraction(1, 2), 1)
    print(f"Want A or D. Smallest useful preview {edges} changes {before} to {after}.")
    print("Rehearsal by possible world", dict(zip(edges, map(rehearse, edges))))
    cases = 0
    for coin in (0, 1):
        for first, other in (edges, edges[::-1]):
            with TemporaryDirectory() as d:
                ticket = Path(d) / "issuer.db"
                issue(ticket, coin)
                lost = choose(ticket, first, lose_reply=True)
                sibling = choose(ticket, other)
                retry = choose(ticket, first)
                assert lost == "unknown" and sibling == "bound elsewhere"
                assert retry == rehearse(first)[coin]
                print(f"{first} → {lost}, sibling {other} → {sibling}, retry {first} → {retry}")
                cases += 1
    assert cases == 4


if __name__ == "__main__":
    main()
