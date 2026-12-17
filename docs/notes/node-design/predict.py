"""Guess first, then run with 'reveal'. Python 3.10+, workshop checkout."""
import argparse
import runpy
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[3]
QUESTIONS = """Two subscribers A and B compete for one public calendar slot.
The proposal records its winner in the slot and in reply 7. A loses
contact before learning who won. The calendar later clears the slot.
The same worker completed 24 verified projections on an independent lease,
has one durable voucher, disconnected, and saw no settlement reply.

1. Can A infer who won from an immediate exact retry? After clearing?
2. Can the live revision, digest and bytes distinguish the winners?
3. Which additional record lets A answer? What must A trust?
4. If A won, can the worker infer whether another debit is required?
Write down your predictions before running with reveal."""


def calendar(db, winner, pub):
    scope = "calendar"
    empty = b"free"
    pub["initialize"](db, scope, empty)
    start = pub["digest"](empty)

    def reserve(name):
        return pub["publish"](db, scope, 0, start, name, replies_by_id={7: name})

    if reserve(winner) != "won":
        raise AssertionError("no reservation")
    immediate = reserve(b"A")
    if pub["publish"](db, scope, 1, pub["digest"](winner), empty) != "won":
        raise AssertionError("slot did not clear")
    late = reserve(b"A")
    view = pub["read"](db, scope)
    archive = pub["replies"](db, scope, view[1])
    if archive != {7: winner} or view != (2, start, empty):
        raise AssertionError("unexpected publication view")
    return immediate, late, view, archive[7].decode()


def reveal():
    pub = runpy.run_path(str(ROOT / "panzk/research/public_agent/publication.py"))
    model = runpy.run_path(str(ROOT / "scripts/compute-recovery-model"))
    with TemporaryDirectory() as tmp:
        a, b = [calendar(Path(tmp) / name, name.encode(), pub) for name in ("A", "B")]
    if (a[0], b[0]) != ("retry", "conflict") or a[1] != "conflict" or a[1:3] != b[1:3]:
        raise AssertionError("retry semantics changed")
    print("archive[7]  immediate   late        revision  spent_ticks  model_action  quote")
    for immediate, late, head, record in (a, b):
        for spent in (0, 1):
            lease = model["View"](base=0, answered=24, verified=24, authorized=1,
                                  earned=1, saved=False, disconnected=True, spent=spent)
            action, quote = model["decide"](lease, "node")
            if (action, quote) != (("settle", 2), ("recover", 0))[spent]:
                raise AssertionError("lease policy changed")
            print(f"{record:<12}{immediate:<12}{late:<12}{head[0]:<10}{spent:<13}{action:<14}{quote}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", nargs="?", choices=["predict", "reveal"], default="predict")
    if parser.parse_args().mode == "predict":
        print(QUESTIONS)
    else:
        reveal()
