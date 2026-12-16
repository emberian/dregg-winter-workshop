"""Trade shared liquidity for independent decisions over disjoint job sets.

The trusted controller precommits the route of every job, including its
commitment. One irreversible parent debit backs all children. Transmit each
anchor only after install returns and pin it independently at its operator.
Use a dedicated parent and a private, single-authority filesystem throughout.
One canonical, rollback-protected book per operator remains essential. The
path and inode checks detect accidental substitutions, not rollback or forks.
This is accounting. Custody, operator identity, and verification that a
terminal receipt belongs to its named job still live outside this module.
"""

import hashlib
import json
from dataclasses import astuple, dataclass
from pathlib import Path

if __package__:
    from .reserve import Book, _label, _lamports
else:
    from reserve import Book, _label, _lamports


def _digest(domain, *values):
    return hashlib.sha256(
        json.dumps([domain, *values], separators=(",", ":")).encode()
    ).hexdigest()


def _amount(n):
    _lamports(n)
    if not n:
        raise ValueError("empty allowance")
    return n


@dataclass(frozen=True)
class Allowance:
    operator: str
    capacity: int
    jobs: tuple[tuple[str, str], ...]


@dataclass(frozen=True)
class Plan:
    scope: str
    capacity: int
    allowances: tuple[Allowance, ...]

    def __post_init__(self):
        _label(self.scope)
        _amount(self.capacity)
        operators, routes = set(), set()
        if not isinstance(self.allowances, tuple) or not self.allowances:
            raise ValueError("expected fixed allowances")
        for a in self.allowances:
            if _label(a.operator) in operators:
                raise ValueError("duplicate operator")
            operators.add(a.operator)
            _amount(a.capacity)
            if not isinstance(a.jobs, tuple) or not a.jobs:
                raise ValueError("expected fixed jobs")
            for pair in a.jobs:
                if not isinstance(pair, tuple) or len(pair) != 2:
                    raise ValueError("expected job and commitment")
                job, commitment = pair
                if _label(job) in routes:
                    raise ValueError("duplicate job")
                _label(commitment)
                routes.add(job)
        if self.allocated > self.capacity:
            raise ValueError("overallocated")

    @property
    def allocated(self):
        return sum(a.capacity for a in self.allowances)

    def pin(self):
        return _digest("reserve/plan/v1", *astuple(self))

    def quote(self, demand):
        """Concurrent demand, no release. Missing or unexpected jobs fail closed."""
        if set(demand) != {j for a in self.allowances for j, _ in a.jobs}:
            raise ValueError("different obligations")
        short, idle = {}, self.capacity - self.allocated
        for a in self.allowances:
            need = sum(_amount(demand[j]) for j, _ in a.jobs)
            short[a.operator] = max(0, need - a.capacity)
            idle += max(0, a.capacity - need)
        return {
            "pool_shortfall": max(0, sum(demand.values()) - self.capacity),
            "split_shortfall": sum(short.values()),
            "idle": idle,
            "by_operator": short,
        }


def compare(scope, capacity, jobs):
    """Quote two independent operators before and after observing readiness.

    Input rows are (job, commitment, needed, maximum). If either operator
    might need its maximum, a fixed independent allocation must give each
    that much even if the two maxima cannot coincide. A central controller
    that sees readiness before assigning can avoid this cost.

    For every possible history h, operator i can cover demand d(i,h)
    iff its allowance is at least max_h d(i,h). Summing gives the least
    static budget. After h is fixed, summing d(i,h) suffices. The crossed
    quote holds the cash and observed demands fixed and swaps allowances.
    The labels here identify routes, not authenticated signing identities.
    """
    _label(scope)
    _amount(capacity)
    if len(jobs) != 2:
        raise ValueError("expected two jobs")
    for j, c, need, maximum in jobs:
        _label(j)
        _label(c)
        if _amount(need) > _amount(maximum):
            raise ValueError("demand exceeds maximum")
    demand = {j: need for j, _, need, _ in jobs}
    if len(demand) != 2:
        raise ValueError("duplicate job")
    current, robust = sum(demand.values()), sum(row[3] for row in jobs)

    def plan(caps):
        return Plan(
            scope, capacity,
            tuple(Allowance(j, amount, ((j, c),)) for (j, c, _, _), amount in zip(jobs, caps)),
        )

    return {
        "capacity": capacity,
        "before": {"required": robust, "shortfall": max(0, robust - capacity)},
        "after": {"required": current, "shortfall": max(0, current - capacity)},
        "assignment": demand,
        "pin": plan(demand.values()).pin() if current <= capacity else None,
        "crossed": plan(reversed(demand.values())).quote(demand) if current <= capacity else None,
    }


@dataclass(frozen=True)
class Anchor:
    pin: str
    operator: str
    path: str
    device: int
    inode: int

    @classmethod
    def capture(cls, pin, operator, path):
        path = Path(path).resolve(strict=True)
        stat = path.stat()
        return cls(pin, operator, str(path), stat.st_dev, stat.st_ino)


def _scope(pin, operator):
    return _digest("reserve/child/v1", pin, operator)


def install(book, plan, pin, directory):
    """Trusted single installer. Retry with the same parent, pin and directory.

    First hold the aggregate on the parent. Open each private child, then
    retire the held amount under a receipt binding the exact child set.
    Failure before retirement publishes no authority. An interrupted
    installer retries the hold. After retirement it can only reopen all
    original books and replay the same receipt. No reclaim or repartition.
    If the book has other spend rights, its authority must ensure their
    job sets do not overlap these routes.
    """
    if (book.scope, book.capacity, plan.pin()) != (plan.scope, plan.capacity, pin):
        raise ValueError("parent or plan mismatch")
    directory = Path(directory).resolve(strict=True)
    escrow = "reserve/partition/v1"
    try:
        book.reserve(escrow, pin, plan.allocated)
        enroll = True
    except ValueError:
        # Only an exact replay of a completed transfer can issue anchors.
        # Other refusals must never create (or recreate) a child.
        with book._transaction() as db:
            prior = db.execute(
                "SELECT commitment, retired FROM holds WHERE job=?", (escrow,)
            ).fetchone()
        if prior != (pin, _lamports(plan.allocated)):
            raise
        enroll = False
    anchors = {}
    for a in plan.allowances:
        scope = _scope(pin, a.operator)
        path = directory / (scope + ".sqlite")
        opener = Book if enroll else Book.open_existing
        opener(path, scope=scope, capacity=a.capacity)
        anchors[a.operator] = Anchor.capture(pin, a.operator, path)
    receipt = _digest("reserve/transfer/v1", book._uri, pin, [astuple(a) for a in anchors.values()])
    book.release(escrow, pin, receipt, retired=plan.allocated)
    return anchors


class Operator:
    """Controller-side route over one independently retained anchor."""
    def __init__(self, plan, pin, anchor):
        if pin != plan.pin() or anchor.pin != pin:
            raise ValueError("authority mismatch")
        self._anchor = anchor
        self._allowance = next(
            (a for a in plan.allowances if a.operator == anchor.operator), None
        )
        if self._allowance is None:
            raise ValueError("unknown operator")
        self._book()

    def _book(self):
        a = self._anchor
        if Anchor.capture(a.pin, a.operator, a.path) != a:
            raise ValueError("child file changed")
        return Book.open_existing(
            a.path, scope=_scope(a.pin, a.operator), capacity=self._allowance.capacity
        )

    def available(self):
        return self._book().available()

    def reserve(self, job, commitment, amount):
        if (job, commitment) not in self._allowance.jobs:
            raise ValueError("unassigned job or commitment")
        return self._book().reserve(job, commitment, amount)

    def release(self, job, commitment, receipt, *, retired=0):
        """The caller must authenticate the terminal against this exact job."""
        if (job, commitment) not in self._allowance.jobs:
            raise ValueError("unassigned job or commitment")
        return self._book().release(job, commitment, receipt, retired=retired)


def open_operator(plan, pin, anchor):
    """Use an independently retained Anchor. No parent connection is opened."""
    return Operator(plan, pin, anchor)
